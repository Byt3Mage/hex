//! Body checking: gives every expression, pattern and local in a function,
//! constant body a type, decides what every name, call and
//! operator refers to, and reports type errors. The result is a
//! `TypedBody` (see `thir.rs`).
//!
//! Checking is bidirectional: `expr` is given the type the context
//! expects, when there is one, as a hint, and returns the expression's own
//! type; `check_expr` then converts that type to the expected one, by a
//! coercion or by unification. Unknown types are inference variables;
//! trait requirements that cannot be decided yet wait in `pending` and are
//! decided at the end, after integer and float literals take their default
//! types.
//!
//! The work is split by kind of syntax:
//!
//! - `expr`: dispatch, literals, names, blocks, `let`, fields, indexing.
//! - `construct`: struct, union, enum, array and range literals.
//! - `place`: what can be assigned to or borrowed `&mut`.
//! - `call`: calls, generic instantiation, and `@builtins`.
//! - `method`: method calls and `Type::item` paths.
//! - `ops`: operators, assignment, and casts.
//! - `control`: `if`, `match`, loops, jumps, `try`, and `catch`.
//! - `closure`: closure expressions.
//! - `comptime`: `comptime` expressions, `comptime if`, `comptime for`,
//!   `is`, and comptime arguments.
//! - `special`: the builtins the checker types itself, such as `@field`.
//! - `pat`: patterns.
//! - `require`: trait requirements, decided now or later.
//! - `finish`: the end of a body, where what is left is decided.

mod call;
mod closure;
mod comptime;
mod construct;
mod control;
mod expr;
mod finish;
mod method;
mod ops;
mod pat;
mod place;
mod require;
mod special;

use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

use super::{
    coerce, display,
    errors::SemaErrorKind,
    infer::{Infer, Mismatch, VarKind},
    items,
    lower_ty::Lower,
    poly::Poly,
    subst::Subst,
    thir::{FrameId, Tables, TypedBody},
    ty::{Arg, Prim, TraitRef, TyId, TyKind},
};
use crate::{
    comptime::statics::StaticId,
    db::{Db, ParsedFile},
    diagnostics::Diagnostic,
    mir::instance::{ComptimeExpr, EnvValue, InstanceId, Item},
    resolve::{DefId, DefKind, DefResolution, LocalId},
    source::FileId,
    syntax::{ast::*, span::Span},
};

/// Checks the body of `def`: a function or a constant. A
/// generic body is checked once, against its parameters' bounds; a
/// `comptime if` or `comptime for` in it that depends on them is left for
/// each instance (`typed_instance`).
pub fn typed_body(db: &mut Db, def: DefId) -> Rc<TypedBody> {
    let data = db.def(def).clone();
    let Some(item) = data.item else { return Rc::default() };
    if (data.kind == DefKind::Const) && items::is_assoc_type(db, def) {
        // An associated type is a type, checked with the signatures.
        return Rc::default();
    }
    let checker = Checker::new(db, def, None);
    checker.item(item).map_or_else(Rc::default, Rc::new)
}

/// Checks one expression of the body of `key.owner` on its own, as a value
/// computed at compile time, such as a comptime argument, a `where`
/// predicate, or the expression after `comptime` in a body. Its type is
/// `key.ty` when given, and its own type otherwise. The body's locals have
/// no values at compile time: a name may only use them inside `@typeof`,
/// whose operand is never evaluated, and the items of the `comptime for`
/// loops around it are given by `key.env`. Its types may depend on the
/// owner's generic parameters; it is then computed for each instance.
pub fn typed_comptime(db: &mut Db, key: ComptimeExpr) -> Rc<TypedBody> {
    let checker = Checker::new(db, key.owner, None);
    Rc::new(checker.comptime_expr(key))
}

/// Checks the body of an instance whose body depends on its generic
/// arguments (`TypedBody::per_instance`): the generic parameters are
/// replaced by the instance's arguments everywhere, so every `comptime if`
/// and `comptime for` can be decided, and only the parts that run are
/// checked. A closure has no body of its own here: it is checked with
/// the function that holds it.
pub fn typed_instance(db: &mut Db, id: InstanceId) -> Rc<TypedBody> {
    let instance = db.instances.get(id).clone();
    let subst = crate::mir::instance::subst(db, &instance);
    let inst = InstanceArgs { subst, args: instance.args.clone() };
    match instance.item {
        Item::Def(def) => {
            let Some(item) = db.def(def).item else { return Rc::default() };
            let checker = Checker::new(db, def, Some(inst));
            checker.item(item).map_or_else(Rc::default, Rc::new)
        }
        Item::Comptime(key) => {
            let checker = Checker::new(db, key.owner, Some(inst));
            Rc::new(checker.comptime_expr(key))
        }
        Item::Closure(_) | Item::Glue(..) => Rc::default(),
    }
}

/// The declared type of a constant: its annotation, or else the
/// type of its value. `None` when the value's type depends on the constant
/// itself, as in `const A = B; const B = A;`.
pub fn const_type(db: &mut Db, def: DefId) -> Option<TyId> {
    let data = db.def(def).clone();
    let parsed = db.file_ast(data.file);
    let annotation = match &parsed.ast[data.item.expect("constants are items")].kind {
        ItemKind::Const(decl) => decl.ty,
        _ => unreachable!("const_type is asked only for constants"),
    };
    match annotation {
        // The annotation's own errors are reported with the body.
        Some(ty) => Some(Lower::new(db, def).ty(ty)),
        // Its body being checked further up means the value needs itself.
        None if db.is_active(crate::db::QueryFrame::TypedBody(def)) => None,
        None => Some(db.typed_body(def).value_ty),
    }
}

/// A trait the type `ty` must implement, waiting until inference knows
/// enough to decide.
#[derive(Clone, Debug)]
struct Obligation {
    bound: TraitRef,
    ty: TyId,
    span: Span,
}

/// The instance a per-instance check is for: the substitution that turns
/// the owner's generic parameters into the instance's arguments, and those
/// arguments in instance order (see `mir::instance`).
struct InstanceArgs {
    subst: Subst,
    args: Box<[Arg]>,
}

/// An operator whose callee is decided once its operand types are known:
/// one instruction for primitives, the trait method otherwise.
#[derive(Clone, Debug)]
struct OperatorUse {
    frame: FrameId,
    expr: ExprId,
    trait_def: DefId,
    method: &'static str,
    lhs: TyId,
    args: Box<[Arg]>,
}

/// An integer literal whose range is checked once its type is known.
#[derive(Clone, Copy, Debug)]
struct LiteralUse {
    frame: FrameId,
    expr: ExprId,
    value: u64,
    negative: bool,
}

/// A pattern that must match every value of its type: a `let`, a
/// parameter, or a `for` binding.
#[derive(Clone, Copy, Debug)]
struct IrrefutableUse {
    frame: FrameId,
    pat: PatId,
    ty: TyId,
}

/// A `match`, checked for exhaustiveness at the end.
#[derive(Clone, Debug)]
struct MatchUse {
    frame: FrameId,
    expr: ExprId,
    scrutinee: TyId,
    /// Each arm's pattern, and whether it has a guard. Guarded arms do not
    /// count towards covering a value.
    arms: Vec<(PatId, bool)>,
}

/// The state of checking one body.
pub struct Checker<'db> {
    pub db: &'db mut Db,
    /// The function or constant whose body this is.
    pub owner: DefId,
    file: FileId,
    parsed: Rc<ParsedFile>,
    res: Rc<DefResolution>,
    infer: Infer,
    out: TypedBody,
    /// The frame being checked: the body, or an iteration of an unrolled
    /// `comptime for` (see `thir`).
    frame: FrameId,
    /// For a per-instance check, the instance; `None` when the body is
    /// checked once for every instance.
    inst: Option<InstanceArgs>,
    /// The arguments a value computed at compile time is computed with:
    /// the instance's for a per-instance check, and otherwise the owner's
    /// own parameters, which only values that depend on none of them are
    /// computed with.
    args: Box<[Arg]>,
    pending: Vec<Obligation>,
    operators: Vec<OperatorUse>,
    literals: Vec<LiteralUse>,
    irrefutable: Vec<IrrefutableUse>,
    matches: Vec<MatchUse>,
    /// Locals declared with `var`, which may be assigned and borrowed
    /// `&mut`.
    mutable_locals: HashSet<LocalId>,
    /// The return type of the function or closure being checked.
    ret: TyId,
    /// For each enclosing loop, what `break` gives: the value type of a
    /// `loop`, or `None` for `while` and `for`, which break with nothing.
    breaks: HashMap<ExprId, Option<TyId>>,
    /// The `loop`s that some `break` leaves, and so produce a value.
    broken: HashSet<ExprId>,
    unsafe_depth: u32,
    /// The expression being borrowed by `&` or `&mut`, if any. Indexing
    /// with a range gives a slice, which exists only behind a reference,
    /// so it is allowed only as this expression.
    borrowed: Option<ExprId>,
    /// Whether the body runs only at compile time, so it may hold `type`
    /// values: a function that returns `type`, a constant of type `type`,
    /// or an expression computed on its own (`typed_comptime`).
    comptime: bool,
    /// Whether one expression of the body is checked on its own, to be
    /// computed at compile time (`typed_comptime`): the body's locals have
    /// no values then.
    standalone: bool,
    /// How many `@typeof` operands are being checked around the current
    /// expression. Inside one nothing is evaluated, so the body's locals
    /// may be named even in code computed at compile time.
    unevaluated: u32,
    /// For an expression checked on its own, the items of the `comptime
    /// for` loops around it, by the local each loop binds.
    env_items: HashMap<LocalId, StaticId>,
    /// For an expression checked on its own, where it is written: locals
    /// declared inside it have values at compile time, unlike the rest of
    /// the body's.
    region: Option<Span>,
    /// The type each `@typeof(e)` gives, for the type being lowered.
    typeofs: HashMap<ExprId, TyId>,
}

impl<'db> Checker<'db> {
    fn new(db: &'db mut Db, owner: DefId, inst: Option<InstanceArgs>) -> Checker<'db> {
        let file = db.def(owner).file;
        let parsed = db.file_ast(file);
        let res = db.resolve_def(owner);
        let args = match &inst {
            Some(inst) => inst.args.clone(),
            None => items::identity_args(db, owner).into(),
        };
        Checker {
            db,
            owner,
            file,
            parsed,
            res,
            infer: Infer::new(),
            out: TypedBody::empty(),
            frame: FrameId::ROOT,
            inst,
            args,
            pending: Vec::new(),
            operators: Vec::new(),
            literals: Vec::new(),
            irrefutable: Vec::new(),
            matches: Vec::new(),
            mutable_locals: HashSet::new(),
            ret: TyId::ERROR,
            breaks: HashMap::new(),
            broken: HashSet::new(),
            unsafe_depth: 0,
            borrowed: None,
            comptime: false,
            standalone: false,
            unevaluated: 0,
            env_items: HashMap::new(),
            region: None,
            typeofs: HashMap::new(),
        }
    }

    // ---------------------------------------------------------------------
    // Bodies

    /// Checks the body of the item `item`, the owner's declaration; `None`
    /// for an item without a body to check.
    fn item(mut self, item: ItemId) -> Option<TypedBody> {
        let parsed = self.parsed.clone();
        match &parsed.ast[item].kind {
            ItemKind::Fn(decl) => self.function(decl),
            ItemKind::Const(decl) => self.constant(decl.ty, decl.value),
            _ => return None,
        }
        Some(self.finish())
    }

    /// Checks `key.expr` on its own (see `typed_comptime`).
    fn comptime_expr(mut self, key: ComptimeExpr) -> TypedBody {
        self.comptime = true;
        self.standalone = true;
        self.region = Some(self.span(key.expr));
        for (local, binding) in self.db.envs.get(key.env).to_vec() {
            match binding {
                EnvValue::Item(id) => {
                    let ty = self.db.statics.get(id).ty;
                    self.env_items.insert(local, id);
                    self.t().local_ty.insert(local, ty);
                }
                EnvValue::Type(ty) => {
                    let ty = self.sub(ty);
                    self.t().local_ty.insert(local, ty);
                }
            }
        }
        self.out.value_ty = match key.ty {
            Some(ty) => {
                let ty = self.sub(ty);
                self.check_expr(key.expr, ty);
                ty
            }
            None => self.expr(key.expr, None),
        };
        self.finish()
    }

    fn function(&mut self, decl: &FnDecl) {
        let sig = self.db.fn_sig(self.owner);
        let ret = self.sub(sig.ret);
        self.ret = ret;
        self.comptime = self.is_type(ret);
        self.out.value_ty = ret;
        let parsed = self.parsed.clone();
        for (param, &ty) in decl.runtime_params(&parsed.ast).zip(sig.params.iter()) {
            let ty = self.sub(ty);
            self.pattern(param.pat, ty);
            let frame = self.frame;
            self.irrefutable.push(IrrefutableUse { frame, pat: param.pat, ty });
        }
        if let Some(body) = &decl.body {
            self.block(body, Some(ret));
        }
    }

    fn constant(&mut self, annotation: Option<ExprId>, value: Option<ExprId>) {
        let declared = annotation.map(|ty| self.lower_ty(ty));
        self.comptime = declared.is_some_and(|ty| self.is_type(ty));
        let Some(value) = value else {
            self.out.value_ty = declared.unwrap_or(TyId::ERROR);
            return;
        };
        self.out.value_ty = match declared {
            Some(ty) => {
                self.check_expr(value, ty);
                ty
            }
            None => self.expr(value, None),
        };
    }

    // ---------------------------------------------------------------------
    // Frames, locals and instances

    /// The tables of the frame being checked.
    fn t(&mut self) -> &mut Tables {
        &mut self.out.frames[self.frame.index()].tables
    }

    /// The type of `local`, as the frame being checked sees it. A local is
    /// first met at the pattern that declares it, which gives it a fresh
    /// type in the frame being checked.
    fn local_ty(&mut self, local: LocalId) -> TyId {
        if let Some(ty) = self.out.local_ty(self.frame, local) {
            return ty;
        }
        let ty = self.infer.fresh(&mut self.db.types, VarKind::Any);
        self.t().local_ty.insert(local, ty);
        ty
    }

    /// The item `local` holds when it is bound by an unrolled `comptime
    /// for` around the expression being checked.
    fn item_of(&self, local: LocalId) -> Option<StaticId> {
        self.out
            .item(self.frame, local)
            .or_else(|| self.env_items.get(&local).copied())
    }

    /// `ty`, written in terms of the owner's generic parameters, with the
    /// instance's arguments filled in for a per-instance check.
    fn sub(&mut self, ty: TyId) -> TyId {
        match &self.inst {
            Some(inst) => inst.subst.ty(self.db, ty),
            None => ty,
        }
    }

    /// `value`, a value written in terms of the owner's generic
    /// parameters, with the instance's arguments filled in for a
    /// per-instance check.
    fn sub_value(&mut self, value: Poly) -> Poly {
        match &self.inst {
            Some(inst) => match inst.subst.arg(self.db, &Arg::Value(value)) {
                Arg::Value(value) => value,
                Arg::Ty(_) => unreachable!("a value substitutes to a value"),
            },
            None => value,
        }
    }

    // ---------------------------------------------------------------------
    // Shared helpers

    /// Whether `ty` is `type`, with or without bounds.
    fn is_type(&self, ty: TyId) -> bool {
        matches!(self.db.types.kind(ty), TyKind::Type(_))
    }

    fn ast(&self) -> Rc<ParsedFile> {
        self.parsed.clone()
    }

    fn span(&self, expr: ExprId) -> Span {
        self.parsed.ast[expr].span
    }

    fn pat_span(&self, pat: PatId) -> Span {
        self.parsed.ast[pat].span
    }

    fn error(&mut self, span: Span, kind: SemaErrorKind) {
        self.out.diagnostics.push(Diagnostic::sema(self.file, span, kind));
    }

    /// Reports `kind` at `expr` and gives the error type.
    fn fail(&mut self, expr: ExprId, kind: SemaErrorKind) -> TyId {
        let span = self.span(expr);
        self.error(span, kind);
        TyId::ERROR
    }

    fn text(&self, expr: ExprId) -> String {
        let span = self.span(expr);
        self.db.sources.get(self.file).text[span.range()].to_string()
    }

    fn fresh(&mut self) -> TyId {
        self.infer.fresh(&mut self.db.types, VarKind::Any)
    }

    fn prim(&mut self, prim: Prim) -> TyId {
        self.db.types.prim(prim)
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    /// `ty` with its outermost variable looked through.
    fn shallow(&self, ty: TyId) -> TyId {
        self.infer.shallow(&self.db.types, ty)
    }

    /// The kind of `ty`, with its outermost variable looked through.
    fn kind(&self, ty: TyId) -> TyKind {
        let ty = self.shallow(ty);
        self.db.types.kind(ty).clone()
    }

    fn resolved(&mut self, ty: TyId) -> TyId {
        self.infer.resolve(&mut self.db.types, ty)
    }

    /// `ty` as text for a message, with what inference knows filled in.
    fn show(&mut self, ty: TyId) -> String {
        let ty = self.resolved(ty);
        display::show(self.db, ty)
    }

    /// Whether `ty`, as far as it is known, is or holds the error type, so
    /// that a message about it would repeat an earlier one.
    fn is_error(&mut self, ty: TyId) -> bool {
        let ty = self.resolved(ty);
        self.db.types.contains_error(ty)
    }

    /// A type written in the body, such as a `let` annotation.
    /// Every `@typeof(e)` inside it is given the type of `e` first (see
    /// `special`), and for a per-instance check the instance's arguments
    /// are filled in.
    fn lower_ty(&mut self, expr: ExprId) -> TyId {
        self.type_operands(expr);
        let mut lower = Lower::new(self.db, self.owner);
        lower.typeofs = std::mem::take(&mut self.typeofs);
        let ty = lower.ty(expr);
        self.typeofs = std::mem::take(&mut lower.typeofs);
        self.out.diagnostics.extend(lower.diagnostics);
        self.sub(ty)
    }

    /// A value written in a type position in the body, such as the `4` in
    /// `[0; 4]`, with the instance's arguments filled in for a
    /// per-instance check.
    fn lower_value(&mut self, expr: ExprId) -> Option<Poly> {
        let mut lower = Lower::new(self.db, self.owner);
        let value = lower.value(expr);
        self.out.diagnostics.extend(lower.diagnostics);
        value.map(|value| self.sub_value(value))
    }

    /// A public item of `core`, such as `Range`.
    fn core(&mut self, name: &str) -> DefId {
        self.db
            .core_item(name)
            .expect("core declares every item the checker names")
    }

    /// Records the type of `expr` and gives it back.
    fn record(&mut self, expr: ExprId, ty: TyId) -> TyId {
        self.t().expr_ty.insert(expr, ty);
        ty
    }

    // ---------------------------------------------------------------------
    // Expected types

    /// Checks `expr` against the type its context expects, converting its
    /// value by a coercion where one applies.
    fn check_expr(&mut self, expr: ExprId, expected: TyId) {
        let found = self.expr(expr, Some(expected));
        self.coerce_to(expr, found, expected);
    }

    /// Converts the value of `expr`, of type `found`, to `expected`,
    /// recording the coercion. Reports a mismatch if neither a coercion
    /// nor unification makes them fit.
    fn coerce_to(&mut self, expr: ExprId, found: TyId, expected: TyId) -> bool {
        match coerce::coerce(self.db, &mut self.infer, found, expected) {
            Ok(coerced) => {
                if let Some(coercion) = coerced.coercion {
                    self.t().coerced.insert(expr, (coercion, expected));
                }
                let span = self.span(expr);
                for pending in coerced.pending {
                    self.pending
                        .push(Obligation { bound: pending.bound, ty: pending.ty, span });
                }
                true
            }
            Err(Mismatch) => {
                self.mismatch(self.span(expr), expected, found);
                false
            }
        }
    }

    /// Makes two types equal, reporting a mismatch at `span` if they cannot
    /// be.
    fn unify(&mut self, span: Span, expected: TyId, found: TyId) -> bool {
        match self.infer.unify(&mut self.db.types, expected, found) {
            Ok(()) => true,
            Err(Mismatch) => {
                self.mismatch(span, expected, found);
                false
            }
        }
    }

    fn mismatch(&mut self, span: Span, expected: TyId, found: TyId) {
        if self.is_error(expected) || self.is_error(found) {
            return;
        }
        let expected = self.show(expected);
        let found = self.show(found);
        self.error(span, SemaErrorKind::Mismatch { expected, found });
    }

    /// Whether `expected` fits `found` without changing anything: a trial
    /// unification that is undone either way.
    fn could_unify(&mut self, expected: TyId, found: TyId) -> bool {
        let snapshot = self.infer.snapshot();
        let fits = self.infer.unify(&mut self.db.types, expected, found).is_ok();
        self.infer.rollback(snapshot);
        fits
    }
}
