//! Lowering: from a body's typed tree (`thir`) to MIR, for one instance.
//! The instance's generic arguments are applied to every type on the way,
//! so the result is monomorphic.
//!
//! Lowering reads only the tree: every type, callee, field position,
//! conversion and desugaring is already in its nodes. It trusts the
//! checker, and runs only on bodies without errors.
//!
//! The core is `Lowerer::expr_into`, which writes a node's value to a
//! place. Nodes that name a location (a local, a constant, a field, an
//! element, a dereference) can also be lowered to a `Place` with
//! `Lowerer::place`, so they are read, written or borrowed where they
//! are, without a copy. Everything else is evaluated into a temporary.
//!
//! Files, one concern each:
//!
//! - `expr`: the dispatch over nodes, literals, names, blocks, `let`.
//! - `place`: places, indexing, slices, unwrapping, and `?.` chains.
//! - `ops`: operators, comparisons, assignment and casts.
//! - `call`: calls, intrinsics, and functions used as values.
//! - `construct`: struct, union, array and closure values.
//! - `control`: `if`, `match`, loops, jumps, `try` and `catch`.
//! - `pat`: testing a value against a pattern, and binding its parts.
//! - `comptime`: values computed at compile time, and `is`.
//! - `special`: `@tag` and `@tagname`.

mod call;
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
    place::{Base, Place, Proj},
    stmt::Terminator,
};
use crate::{
    db::Db,
    resolve::DefId,
    sema::{
        subst::Subst,
        thir::{BindMode, ClosureIndex, LoopId, TExprId, TLocal, TPatId, TPatKind, Thir},
        traits,
        ty::{Arg, List, Prim, TyId, TyKind},
    },
};

/// The MIR body of an instance.
pub fn mir_body(db: &mut Db, id: InstanceId) -> Body {
    let instance = db.instances.get(id);
    match instance.item {
        Item::Def(def) => match crate::mir::vtable::dispatch_body(db, id, def) {
            Some(body) => body,
            None => Lowerer::new(db, id, def).item(def),
        },
        Item::Closure(closure) => {
            let index = ClosureIndex::new(closure.index as usize);
            Lowerer::new(db, id, closure.owner).closure_body(index)
        }
        Item::Glue(which, ty) => glue::body(db, id, which, ty),
        Item::Comptime(key) => Lowerer::new(db, id, key.owner).comptime_body(),
    }
}

/// Where `break` and `continue` of a loop go.
#[derive(Clone, Copy)]
struct LoopScope {
    break_to: BlockId,
    continue_to: BlockId,
    /// Where the loop's value goes: what `break value` writes, and `void`
    /// for a plain `break` out of a loop whose value is `void`.
    value: Place,
    /// How many `defer`s were pending where the loop starts: `break` and
    /// `continue` run the ones after them.
    defers: usize,
}

pub(super) struct Lowerer<'a> {
    db: &'a mut Db,
    b: Builder,
    /// The tree lowered (see `instance::typed`).
    thir: Rc<Thir>,
    /// The instance's arguments for the generic parameters of `owner`.
    subst: Subst,
    /// The arguments of the instance, for the values it computes at
    /// compile time.
    args: List<Arg>,
    /// The definition whose tree is lowered.
    owner: DefId,
    /// Where each tree local lives: its own MIR local, or, inside a closure
    /// body, a field of the closure's environment.
    locals: HashMap<TLocal, Place>,
    /// The type each argument and source local is declared with, before the
    /// instance's arguments are filled in. Whether a read copies or moves
    /// follows this type, so a body moves a `T` even in an instance where
    /// `T` is `int`: inside a generic body, `T` is move-only unless bounded
    /// by `Copy`, and move checking every instance enforces that.
    declared: HashMap<Local, TyId>,
    loops: HashMap<LoopId, LoopScope>,
    /// The `defer`s reached in the blocks being lowered, outermost first.
    /// Each exit lowers again the ones it leaves, last first, so a deferred
    /// expression is lowered once for every way out of its block.
    defers: Vec<TExprId>,
    /// The present values of the optionals the enclosing `?.` chains test,
    /// innermost last, which `Chained` names.
    chained: Vec<Place>,
}

impl<'a> Lowerer<'a> {
    /// A lowerer for the instance `id`, whose tree is `owner`'s.
    fn new(db: &'a mut Db, id: InstanceId, owner: DefId) -> Lowerer<'a> {
        let thir = instance::typed(db, id);
        let instance = db.instances.get(id);
        let subst = instance::subst(db, &instance);
        let (params, ret) = instance::signature(db, id);
        Lowerer {
            db,
            b: Builder::new(Body::new(id, &params, ret)),
            thir,
            subst,
            args: instance.args,
            owner,
            locals: HashMap::new(),
            declared: HashMap::new(),
            loops: HashMap::new(),
            defers: Vec::new(),
            chained: Vec::new(),
        }
        .with_declared_args(id)
    }

    /// Records the declared types of the arguments.
    fn with_declared_args(mut self, id: InstanceId) -> Self {
        let params: Vec<TyId> = match self.db.instances.get(id).item {
            Item::Def(def) if self.db.def(def).kind == crate::resolve::DefKind::Fn => {
                self.db.fn_sig(def).params.clone()
            }
            Item::Closure(closure) => {
                let declared = self.thir[ClosureIndex::new(closure.index as usize)].ty;
                let TyKind::Closure { params, .. } = self.db.types.kind(declared) else {
                    unreachable!("a closure has a closure type")
                };
                let env = self.db.types.intern(TyKind::Ref { mutable: false, to: declared });
                std::iter::once(env)
                    .chain(self.db.types.list(params).iter().copied())
                    .collect()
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
        let thir = self.thir.clone();
        match thir.body {
            // A function without a body in the source.
            None => self.supplied_body(def),
            Some(body) => {
                for (index, &param) in thir.list(thir.params).iter().enumerate() {
                    let arg = self.b.body.arg(index);
                    self.bind_param(param, arg);
                }
                self.b.span = thir[body].span;
                self.expr_into(&Place::local(Local::RETURN), body);
            }
        }
        self.b.terminate(Terminator::Return);
        self.b.finish()
    }

    /// The body of an expression computed at compile time on its own: it
    /// takes nothing and returns the expression's value.
    fn comptime_body(mut self) -> Body {
        let body = self.thir.body.expect("an expression checked on its own is the body");
        self.b.span = self.thir[body].span;
        self.expr_into(&Place::local(Local::RETURN), body);
        self.b.terminate(Terminator::Return);
        self.b.finish()
    }

    /// The body of closure `index`: it takes a reference to the closure's
    /// environment, then the parameters, and reads each captured local as
    /// a field of the environment, in capture order.
    fn closure_body(mut self, index: ClosureIndex) -> Body {
        let thir = self.thir.clone();
        let closure = thir[index];
        let env = Place::local(self.b.body.arg(0));
        let env = self.project(env, Proj::Deref);
        for (field, &capture) in thir.list(closure.captures).iter().enumerate() {
            // The item of an unrolled `comptime for` is static data, read
            // where it is named.
            if let crate::sema::thir::TExprKind::Local(local) = thir[capture].kind {
                let place = self.project(env, Proj::Field(field as u32));
                self.locals.insert(local, place);
            }
        }
        for (position, &param) in thir.list(closure.params).iter().enumerate() {
            let arg = self.b.body.arg(position + 1);
            self.bind_param(param, arg);
        }
        self.b.span = thir[closure.body].span;
        self.expr_into(&Place::local(Local::RETURN), closure.body);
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
                let identity = self.db.types.intern_list(&identity);
                let args = self.mono_args(identity);
                self.intrinsic_into(&ret, which, args, operands)
            }
            None => self.builtin_method_into(&ret, def, operands),
        }
    }

    /// Binds a parameter's pattern to the argument local `arg`. A plain
    /// name becomes the argument itself; any other pattern is matched
    /// against it.
    fn bind_param(&mut self, pat: TPatId, arg: Local) {
        match self.thir[pat].kind {
            TPatKind::Bind { local, mode: BindMode::Value } => {
                let decl = self.thir[local];
                self.b.body.locals[arg.index()].mutable = decl.mutable;
                self.b.body.locals[arg.index()].kind = LocalKind::Arg(decl.source);
                self.locals.insert(local, Place::local(arg));
            }
            _ => self.bind(pat, Place::local(arg)),
        }
    }

    // ---------------------------------------------------------------------
    // Types

    /// `ty` with the instance's arguments filled in.
    fn mono(&mut self, ty: TyId) -> TyId {
        self.subst.ty(self.db, ty)
    }

    /// The type of a node, with the instance's arguments filled in.
    fn ty(&mut self, node: TExprId) -> TyId {
        let ty = self.thir[node].ty;
        self.mono(ty)
    }

    /// The type of the value a pattern matches, filled in.
    fn pat_ty(&mut self, pat: TPatId) -> TyId {
        let ty = self.thir[pat].ty;
        self.mono(ty)
    }

    fn prim(&mut self, prim: Prim) -> TyId {
        self.db.types.prim(prim)
    }

    /// Generic arguments recorded by the checker, filled in.
    fn mono_args(&mut self, args: List<Arg>) -> List<Arg> {
        let mark = self.db.types.begin();
        for i in 0..args.len() {
            let arg = self.db.types.at(args, i);
            let arg = self.subst.arg(self.db, arg);
            self.db.types.push(arg);
        }
        self.db.types.finish(mark)
    }

    // ---------------------------------------------------------------------
    // Locals

    /// The place of a tree local, created on first use. A source local
    /// moves and copies as its declared type says (see `declared`); one the
    /// checker introduced is a temporary.
    fn local(&mut self, id: TLocal) -> Place {
        if let Some(place) = self.locals.get(&id) {
            return *place;
        }
        let decl = self.thir[id];
        let ty = self.mono(decl.ty);
        let kind = match decl.source {
            Some(source) => LocalKind::User(source),
            None => LocalKind::Temp,
        };
        let local = self.b.body.add_local(ty, kind, decl.mutable);
        if decl.source.is_some() {
            self.declared.insert(local, decl.move_ty);
        }
        let place = Place::local(local);
        self.locals.insert(id, place);
        place
    }

    /// `place` followed by one more projection.
    fn project(&mut self, place: Place, proj: Proj) -> Place {
        self.b.project(place, proj)
    }

    /// Reads `place` of type `ty`: a copy when the type `place` is declared
    /// with is `Copy`, a move otherwise. A temporary has no declared type
    /// and follows `ty`.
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
        for &proj in self.b.body.projs(*place) {
            ty = super::types::project(self.db, ty, proj)?;
        }
        Some(ty)
    }
}
