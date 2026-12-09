//! Lowering: from a body's typed tree (`thir`) to MIR. A body is lowered
//! for one of two purposes (`Lowering`):
//!
//! - an instance, whose generic arguments are applied to every type on the
//!   way, so the result is monomorphic and can run;
//! - a generic function, constant or closure with its own parameters as
//!   the arguments, for the move check only (`mir::moves::check_generic`).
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
//! # What only an instance knows
//!
//! Which body a call runs, which constant a name reads, a value computed
//! at compile time, a value parameter's value, an array's length as a
//! number, a size, and a type's description all depend on the instance's
//! arguments. Lowering asks for each through one of the `Lowerer` methods
//! in the "What only an instance knows" section, and nowhere else. Each
//! answers `None` when it is not known: in a generic body that is
//! expected, and the value is written as `Rvalue::Abstract` (or the
//! constant as `Base::AbstractConst`), which reads or moves what the code
//! reads or moves and nothing more, all the move check needs; in an
//! instance it is a compiler bug, kept with the database as an internal
//! error (`Lowerer::unknown`), so the body never runs.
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

use crate::fx::HashMap;
use std::rc::Rc;

use super::{
    body::{BlockId, Body, Local, LocalKind, Lowering},
    builder::Builder,
    glue,
    instance::{self, ComptimeExpr, Instance, InstanceId, Item},
    operand::Operand,
    place::{Place, Proj},
    resolve::Unresolved,
    stmt::{Rvalue, Terminator},
};
use crate::{
    comptime::statics::StaticId,
    db::Db,
    diagnostics::{Diagnostic, Reported},
    resolve::DefId,
    sema::{
        subst::Subst,
        thir::{BindMode, ClosureIndex, LoopId, TExprId, TLocal, TPatId, TPatKind, Thir},
        traits,
        ty::{Arg, ClosureId, List, Prim, TyId, TyKind},
    },
};

/// The MIR body of an instance.
pub fn mir_body(db: &mut Db, id: InstanceId) -> Body {
    let instance = db.instances.get(id);
    match instance.item {
        Item::Glue(which, ty) => glue::body(db, id, which, ty),
        Item::Def(def) => match crate::mir::vtable::dispatch_body(db, id, def) {
            Some(body) => body,
            None => Lowerer::of_instance(db, id).item(def),
        },
        Item::Closure(closure) => Lowerer::of_instance(db, id).closure_body(ClosureIndex::new(closure.index as usize)),
        Item::Comptime(_) => Lowerer::of_instance(db, id).comptime_body(),
    }
}

/// The body of the generic function or constant `def`, lowered with its
/// own parameters for the move check. `None` for a constant whose type
/// has an error of its own, reported where it is.
pub fn generic_body(db: &mut Db, def: DefId) -> Option<Body> {
    let signature = match db.def(def).kind {
        crate::resolve::DefKind::Fn => {
            let sig = db.fn_sig(def);
            (sig.params.clone().into(), sig.ret)
        }
        _ => (Box::new([]) as Box<[TyId]>, db.const_type(def)?),
    };
    Some(Lowerer::new(db, Lowering::GenericBody(def), signature).item(def))
}

/// The body of closure `closure` of a generic function, lowered with the
/// function's own parameters for the move check.
pub fn generic_closure(db: &mut Db, closure: ClosureId) -> Body {
    let thir = db.typed_body(closure.owner);
    let index = ClosureIndex::new(closure.index as usize);
    let declared = thir[index].ty;
    let TyKind::Closure { params, ret, .. } = db.types.kind(declared) else {
        unreachable!("a closure expression has a closure type")
    };
    let env = db.types.intern(TyKind::Ref { mutable: false, to: declared });
    let params = std::iter::once(env)
        .chain(db.types.list(params).iter().copied())
        .collect();
    Lowerer::new(db, Lowering::GenericClosure(closure), (params, ret)).closure_body(index)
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
    /// The arguments for the generic parameters of `owner`: an instance's,
    /// or none, leaving a generic body's parameters as they are.
    subst: Subst,
    /// The definition whose tree is lowered.
    owner: DefId,
    /// Where each tree local lives: its own MIR local, or, inside a closure
    /// body, a field of the closure's environment.
    locals: HashMap<TLocal, Place>,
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
    /// A lowerer for the instance `id`, which is not glue.
    fn of_instance(db: &'a mut Db, id: InstanceId) -> Lowerer<'a> {
        let signature = instance::signature(db, id);
        Lowerer::new(db, Lowering::Instance(id), signature)
    }

    /// A lowerer for `source`, whose body takes `params` and returns
    /// `ret`. Glue is not lowered from a tree, so `source` is not glue.
    fn new(db: &'a mut Db, source: Lowering, (params, ret): (Box<[TyId]>, TyId)) -> Lowerer<'a> {
        let (thir, subst, owner) = match source {
            Lowering::Instance(id) => {
                let instance = db.instances.get(id);
                let owner = instance.owner().expect("glue is not lowered from a tree");
                (instance::typed(db, id), instance::subst(db, &instance), owner)
            }
            // A generic body reads the tree checked once, with its comptime
            // regions over parameters left deferred, and its parameters
            // stay parameters.
            Lowering::GenericBody(def) => (db.typed_body(def), Subst::new(), def),
            Lowering::GenericClosure(closure) => (db.typed_body(closure.owner), Subst::new(), closure.owner),
        };
        // A body whose parameters or result have an error in their type,
        // reported where it was written, has no layout to run with.
        let broken = params
            .iter()
            .chain(std::iter::once(&ret))
            .find_map(|&ty| Reported::carried(&db.types, ty));
        let mut lowerer = Lowerer {
            db,
            b: Builder::new(Body::new(source, &params, ret)),
            thir,
            subst,
            owner,
            locals: HashMap::default(),
            loops: HashMap::default(),
            defers: Vec::new(),
            chained: Vec::new(),
        };
        if let Some(reported) = broken {
            lowerer.reached_error(reported);
        }
        lowerer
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
    // What only an instance knows

    /// Notes that what only an instance knows is not known here, `what`
    /// naming it. In a generic body that is expected. In an instance it
    /// is a compiler bug: it is kept with the database as an internal
    /// error, at the code being lowered, so the body never runs.
    /// Notes that the tree holds code with an error, which `reported`
    /// says is reported where it is. Lowering is asked only for trees
    /// without errors, so reaching one keeps the body from running.
    fn reached_error(&mut self, reported: Reported) {
        self.b.body.broken = Some(reported);
    }

    fn unknown(&mut self, what: &'static str) {
        if let Lowering::Instance(_) = self.b.body.source {
            let file = self.db.def(self.owner).file;
            let error = Diagnostic::internal(Some((file, self.b.span)), what);
            self.b.body.broken = Some(self.db.internal_error(error));
        }
    }

    /// The answer of `resolve` or `compare`, or `None` after `unknown`
    /// when there is none.
    fn known<T>(&mut self, found: Result<T, Unresolved>) -> Option<T> {
        match found {
            Ok(found) => Some(found),
            Err(Unresolved::Unknown(what)) => {
                self.unknown(what);
                None
            }
            Err(Unresolved::Erroneous(reported)) => {
                self.reached_error(reported);
                None
            }
        }
    }

    /// The instance of `item` with `args`, when they are concrete.
    fn instance(&mut self, item: Item, args: List<Arg>) -> Option<InstanceId> {
        let made = Instance::new(self.db, item, args).map_err(Unresolved::from);
        let instance = self.known(made)?;
        Some(self.db.instances.intern(instance))
    }

    /// Whether `ty` is concrete, so code that depends on what it is can be
    /// written.
    fn concrete(&mut self, ty: TyId) -> bool {
        if let Some(reported) = Reported::carried(&self.db.types, ty) {
            // An error in it is reported where it was made; the body
            // must not run.
            self.reached_error(reported);
            return false;
        }
        let concrete = self.db.types.is_concrete(ty);
        if !concrete {
            self.unknown("a type that code depends on is not concrete");
        }
        concrete
    }

    /// The value of the expression computed at compile time `key`, for
    /// this instance. It was computed when the instance was checked
    /// (`mir::instance::check`), so this only reads the result.
    pub(super) fn computed(&mut self, key: ComptimeExpr) -> Option<StaticId> {
        let Lowering::Instance(id) = self.b.body.source else {
            return None;
        };
        let args = self.db.instances.get(id).holder().args;
        match crate::comptime::evaluate(self.db, Item::Comptime(key), args).as_ref() {
            Ok(value) => {
                let value = value.clone();
                Some(self.db.statics.intern(value))
            }
            Err(_) => {
                self.unknown("a value computed at compile time has none when the body is lowered");
                None
            }
        }
    }

    /// The length `len` of an array type, as a number.
    pub(super) fn length(&mut self, len: crate::sema::ty::PolyId) -> Option<u64> {
        let length = self
            .db
            .types
            .poly(len)
            .as_constant()
            .and_then(|n| u64::try_from(n).ok());
        if length.is_none() {
            self.unknown("an array's length is not a known number");
        }
        length
    }

    /// Writes a value only an instance knows to `dest`, reading or moving
    /// `operands` as the code does.
    pub(super) fn abstract_into(&mut self, dest: &Place, operands: Vec<Operand>) {
        self.b.assign(*dest, Rvalue::Abstract(operands.into()));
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

    /// The place of a tree local, created on first use. One the checker
    /// introduced is a temporary.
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
        self.b.body.locals[local.index()].once = decl.once;
        let place = Place::local(local);
        self.locals.insert(id, place);
        place
    }

    /// `place` followed by one more projection.
    fn project(&mut self, place: Place, proj: Proj) -> Place {
        self.b.project(place, proj)
    }

    /// Reads `place` of type `ty`: a copy when `ty` is `Copy`, a move
    /// otherwise. Each body follows its own types: an instance copies the
    /// `T` its generic body moves when its `T` is `int`, which is sound
    /// because the generic body is checked on its own, where `T` is
    /// move-only unless bounded by `Copy` (`mir::moves::check_generic`).
    /// Code of a `comptime` region exists only per instance and is
    /// checked only there, with the instance's types.
    fn read(&mut self, place: Place, ty: TyId) -> Operand {
        match traits::copy(self.db, ty) {
            Some(true) => Operand::Copy(place),
            _ => Operand::Move(place),
        }
    }
}
