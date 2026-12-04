//! Lowering: from a checked body (the AST plus its `TypedBody` tables) to
//! MIR, for one instance. The instance's generic arguments are applied to
//! every type on the way, so the result is monomorphic.
//!
//! Lowering trusts the checker: it runs only on bodies without errors, so
//! every type is known and every name, call and conversion is recorded.
//!
//! The core is `Lowerer::expr_into`, which writes an expression's value to
//! a place. Expressions that name a location (a local, a field, an
//! element, a dereference) can also be lowered to a `Place` with
//! `Lowerer::place`, so they are read, written or borrowed where they
//! are, without a copy. Everything else is evaluated into a temporary.
//!
//! Files, one concern each:
//!
//! - `expr`: the dispatch over expressions, names, literals, blocks, `let`.
//! - `place`: places, field reads, indexing, unwrapping.
//! - `ops`: operators, assignment and casts.
//! - `call`: calls, method calls, builtins and intrinsics.
//! - `construct`: struct, union, enum, array and range values.
//! - `control`: `if`, `match`, loops, jumps, `try` and `catch`.
//! - `pat`: testing a value against a pattern, and binding its parts.
//! - `closure`: closure values and closure bodies.
//! - `comptime`: `comptime` values, `comptime if`, `comptime for`, and
//!   `is`, as the checker decided them for the instance.
//! - `special`: the builtins the checker types itself, such as `@field`.

mod call;
mod closure;
mod comptime;
mod construct;
mod control;
mod expr;
mod ops;
mod pat;
mod place;
mod special;

use std::{collections::HashMap, rc::Rc};

use super::{
    body::{BlockId, Body, Local, LocalKind},
    builder::Builder,
    glue,
    instance::{self, InstanceId, Item},
    operand::Operand,
    place::{Base, Place},
    stmt::Terminator,
};
use crate::{
    db::{Db, ParsedFile},
    resolve::{DefId, DefResolution, LocalId},
    sema::{
        subst::Subst,
        thir::{FrameId, Tables, TypedBody},
        traits,
        ty::{Arg, Prim, TyId, TyKind},
    },
    syntax::{
        ast::{ExprId, ItemKind, PatId},
        span::Span,
    },
};

/// The MIR body of an instance.
pub fn mir_body(db: &mut Db, id: InstanceId) -> Body {
    let instance = db.instances.get(id).clone();
    match instance.item {
        Item::Def(def) => Lowerer::new(db, id, def, FrameId::ROOT).item(def),
        Item::Closure(closure) => Lowerer::new(db, id, closure.owner, closure.frame).closure_body(closure.expr),
        Item::Glue(which, ty) => glue::body(db, id, which, ty),
        Item::Comptime(key) => Lowerer::new(db, id, key.owner, FrameId::ROOT).comptime_body(key.expr),
    }
}

/// A loop that `break` and `continue` can leave or restart.
struct LoopScope {
    /// The loop expression, which `break` and `continue` name through
    /// name resolution's `labels`.
    expr: ExprId,
    break_to: BlockId,
    continue_to: BlockId,
    /// Where `break value` writes, for a `loop` that has a value.
    value: Option<Place>,
}

pub(super) struct Lowerer<'a> {
    db: &'a mut Db,
    b: Builder,
    /// The checked body lowered (see `instance::typed`).
    typed: Rc<TypedBody>,
    /// The body as checked once for every instance; the same as `typed`
    /// unless the body is checked per instance.
    generic: Rc<TypedBody>,
    /// The frame of `typed` being lowered: the body, or an iteration of an
    /// unrolled `comptime for` (see `thir`).
    frame: FrameId,
    res: Rc<DefResolution>,
    parsed: Rc<ParsedFile>,
    /// The instance's arguments for the generic parameters of `owner`.
    subst: Subst,
    /// The arguments of the instance, for the values it computes at
    /// compile time.
    args: Box<[Arg]>,
    /// The definition whose AST and tables are lowered.
    owner: DefId,
    /// Where each source local lives, by the frame that declares it: its
    /// own MIR local, or, inside a closure body, a field of the closure's
    /// captured values.
    locals: HashMap<(FrameId, LocalId), Place>,
    /// The type each argument and source local is declared with, before the
    /// instance's arguments are filled in. Whether a read copies or moves
    /// follows this type, so a body moves a `T` even in an instance where
    /// `T` is `int`: inside a generic body, `T` is move-only unless bounded
    /// by `Copy`, and move checking every instance enforces that.
    declared: HashMap<Local, TyId>,
    loops: Vec<LoopScope>,
}

impl<'a> Lowerer<'a> {
    /// A lowerer for the instance `id`, whose AST is `owner`'s, starting
    /// in `frame`.
    fn new(db: &'a mut Db, id: InstanceId, owner: DefId, frame: FrameId) -> Lowerer<'a> {
        let typed = instance::typed(db, id);
        let generic = instance::generic_typed(db, id);
        let instance = db.instances.get(id).clone();
        let subst = instance::subst(db, &instance);
        let (params, ret) = instance::signature(db, id);
        let res = db.resolve_def(owner);
        let parsed = db.file_ast(db.def(owner).file);
        Lowerer {
            db,
            b: Builder::new(Body::new(id, &params, ret)),
            typed,
            generic,
            frame,
            res,
            parsed,
            subst,
            args: instance.args.clone(),
            owner,
            locals: HashMap::new(),
            declared: HashMap::new(),
            loops: Vec::new(),
        }
        .with_declared_args(id)
    }

    /// The tables of the frame being lowered.
    fn t(&self) -> &Tables {
        self.typed.tables(self.frame)
    }

    /// Records the declared types of the arguments.
    fn with_declared_args(mut self, id: InstanceId) -> Self {
        let params: Vec<TyId> = match self.db.instances.get(id).item {
            Item::Def(def) if self.db.def(def).kind == crate::resolve::DefKind::Fn => {
                self.db.fn_sig(def).params.clone()
            }
            Item::Closure(closure) => {
                let declared = self.t().expr_ty[&closure.expr];
                let TyKind::Closure { params, .. } = self.db.types.kind(declared).clone() else {
                    unreachable!("a closure expression has a closure type")
                };
                let env = self.db.types.intern(TyKind::Ref { mutable: false, to: declared });
                std::iter::once(env).chain(params.iter().copied()).collect()
            }
            _ => Vec::new(),
        };
        for (index, ty) in params.into_iter().enumerate() {
            self.declared.insert(self.b.body.arg(index), ty);
        }
        self
    }

    /// The body of a function or constant.
    fn item(mut self, def: DefId) -> Body {
        let parsed = self.parsed.clone();
        let item = self.db.def(def).item.expect("instances are items");
        match &parsed.ast[item].kind {
            ItemKind::Fn(decl) if decl.body.is_none() => self.supplied_body(def),
            ItemKind::Fn(decl) => {
                let block = decl.body.as_ref().expect("checked above");
                for (index, param) in decl.runtime_params(&parsed.ast).enumerate() {
                    let arg = self.b.body.arg(index);
                    self.bind_param(param.pat, arg);
                }
                self.b.span = block.span;
                self.block_into(&Place::local(Local::RETURN), block);
            }
            ItemKind::Const(decl) => {
                let value = decl.value.expect("a constant with a value");
                self.expr_into(&Place::local(Local::RETURN), value);
            }
            _ => unreachable!("only functions and constants have bodies"),
        }
        self.b.terminate(Terminator::Return);
        self.b.finish()
    }

    /// The body of an expression computed at compile time on its own: it
    /// takes nothing and returns the expression's value.
    fn comptime_body(mut self, expr: ExprId) -> Body {
        self.b.span = self.span_of(expr);
        self.expr_into(&Place::local(Local::RETURN), expr);
        self.b.terminate(Terminator::Return);
        self.b.finish()
    }

    /// The body of a function without one in the source: an intrinsic, or
    /// a trait method the compiler implements for the instance's `Self`. It
    /// performs the operation on its arguments, which is what a call of it
    /// does inline; the body exists so the function can be used as a value.
    fn supplied_body(&mut self, def: DefId) {
        let mut operands = Vec::with_capacity(self.b.body.arg_count);
        for index in 0..self.b.body.arg_count {
            let arg = self.b.body.arg(index);
            let ty = self.b.body.local(arg).ty;
            operands.push(self.read(Place::local(arg), ty));
        }
        let ret = Place::local(Local::RETURN);
        match self.db.fn_sig(def).attrs.intrinsic {
            Some(which) => {
                let identity = crate::sema::items::identity_args(self.db, def);
                let args = self.mono_args(&identity);
                self.intrinsic_into(&ret, which, &args, operands)
            }
            None => self.builtin_method_into(&ret, def, operands),
        }
    }

    /// Binds a parameter's pattern to the argument local `arg`. A plain
    /// name becomes the argument itself; any other pattern is matched
    /// against it.
    fn bind_param(&mut self, pat: PatId, arg: Local) {
        match self.binding_of(pat) {
            Some(local) => {
                self.b.body.locals[arg.index()].mutable = self.res.locals[local.index()].mutable;
                self.b.body.locals[arg.index()].kind = LocalKind::Arg(Some(local));
                self.set_local(local, Place::local(arg));
            }
            None => {
                let ty = self.b.body.local(arg).ty;
                self.bind(pat, Place::local(arg), ty);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// `ty` with the instance's arguments filled in.
    fn mono(&mut self, ty: TyId) -> TyId {
        self.subst.ty(self.db, ty)
    }

    /// An expression's own type, before any coercion.
    fn ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.t().expr_ty[&expr];
        self.mono(ty)
    }

    fn prim(&mut self, prim: Prim) -> TyId {
        self.db.types.prim(prim)
    }

    /// Generic arguments recorded by the checker, filled in.
    fn mono_args(&mut self, args: &[Arg]) -> Box<[Arg]> {
        args.iter().map(|arg| self.subst.arg(self.db, arg)).collect()
    }

    // ---------------------------------------------------------------------
    // Locals

    /// The local a plain binding pattern introduces, if `pat` is one.
    fn binding_of(&self, pat: PatId) -> Option<LocalId> {
        match self.res.pats.get(&pat) {
            Some(crate::resolve::PatRes::Binding(local)) => Some(*local),
            _ => None,
        }
    }

    /// The frame that declares the source local `id`, seen from the frame
    /// being lowered.
    fn local_frame(&self, id: LocalId) -> FrameId {
        self.typed
            .local_frame(self.frame, id)
            .expect("the checker gives every local a type")
    }

    /// The place of a source local, created on first use.
    fn local(&mut self, id: LocalId) -> Place {
        let frame = self.local_frame(id);
        if let Some(place) = self.locals.get(&(frame, id)) {
            return place.clone();
        }
        let declared = self.typed.tables(frame).local_ty[&id];
        let ty = self.mono(declared);
        let mutable = self.res.locals[id.index()].mutable;
        let local = self.b.body.add_local(ty, LocalKind::User(id), mutable);
        // In a body checked per instance, a local outside every unrolled
        // `comptime for` keeps the type the generic check gave it, so it
        // moves and copies as it does in the generic body.
        let declared = match Rc::ptr_eq(&self.typed, &self.generic) {
            true => declared,
            false => self
                .generic
                .tables(FrameId::ROOT)
                .local_ty
                .get(&id)
                .copied()
                .unwrap_or(declared),
        };
        self.declared.insert(local, declared);
        let place = Place::local(local);
        self.locals.insert((frame, id), place.clone());
        place
    }

    /// Records that the source local `id`, declared in the frame being
    /// lowered, lives at `place`.
    fn set_local(&mut self, id: LocalId, place: Place) {
        let frame = self.local_frame(id);
        self.locals.insert((frame, id), place);
    }

    /// Reads `place` of type `ty`: a copy when the type `place` is declared
    /// with is `Copy`, a move otherwise. A temporary has no declared type
    /// and follows `ty`; it is read once, so the choice changes nothing.
    fn read(&mut self, place: Place, ty: TyId) -> Operand {
        let declared = self.declared_ty(&place).unwrap_or(ty);
        match traits::copy(self.db, declared) {
            Some(true) => Operand::Copy(place),
            _ => Operand::Move(place),
        }
    }

    /// The declared type of `place`, when its base is an argument or a
    /// source local.
    fn declared_ty(&mut self, place: &Place) -> Option<TyId> {
        let Base::Local(local) = place.base else { return None };
        let mut ty = *self.declared.get(&local)?;
        for &proj in place.proj.iter() {
            ty = super::types::project(self.db, ty, proj)?;
        }
        Some(ty)
    }

    fn span_of(&self, expr: ExprId) -> Span {
        self.parsed.ast[expr].span
    }
}
