//! Body checking: gives every expression, pattern and local in a function,
//! constant body a type, decides what every name, call and
//! operator refers to, and reports type errors. The result is the typed
//! tree of the body (see `thir.rs`), which MIR lowering reads instead of
//! the AST.
//!
//! Checking is bidirectional: `expr` is given the type the context
//! expects, when there is one, as a hint, and gives the expression's node,
//! which carries its own type; `check_expr` then converts that node to the
//! expected type, by a coercion node or by unification. Unknown types are
//! inference variables; trait requirements that cannot be decided yet wait
//! in `pending` and are decided at the end, after integer and float
//! literals take their default types, when `finish` resolves every type
//! in the tree.
//!
//! Syntax that means the same as simpler nodes is desugared here, where it
//! is checked: loops become `Loop`, a method call passes its receiver as
//! an argument, and `comptime if` and `comptime for` become the code they
//! select or unroll. Each is documented where it is checked.
//!
//! The work is split by kind of syntax:
//!
//! - `expr`: dispatch, literals, names, blocks, `let`, fields, indexing.
//! - `construct`: struct, union, enum, array and range literals.
//! - `place`: what can be assigned to or borrowed `&mut`, and `a[i]` on
//!   types that implement `Index`.
//! - `call`: calls, generic instantiation, and `@builtins`.
//! - `method`: method calls and `Type::item` paths.
//! - `assoc`: associated constants read through a type, `T::N`.
//! - `ops`: operators, assignment, and casts.
//! - `control`: `if`, `match`, loops, jumps, `try`, and `catch`.
//! - `closure`: closure expressions.
//! - `later`: closures and literals checked after the rest of the body.
//! - `comptime`: `comptime` expressions, `comptime if`, `comptime for`,
//!   `is`, and comptime arguments.
//! - `special`: the builtins the checker types itself, such as `@field`.
//! - `decls`: `@decls` and `@decl`.
//! - `spread`: `...t` among arguments and positional fields, and ranges
//!   of tuples.
//! - `pat`: patterns.
//! - `require`: trait requirements, decided now or later.
//! - `values`: values in types computed from types still being inferred.
//! - `finish`: the end of a body, where what is left is decided.

mod assoc;
mod call;
mod closure;
mod comptime;
mod construct;
mod control;
mod decls;
mod expr;
mod finish;
mod later;
mod method;
mod ops;
mod pat;
mod place;
mod require;
mod special;
mod spread;
mod values;

use crate::fx::{HashMap, HashSet};
use std::rc::Rc;

use super::{
    coerce::{self, Coercion, Pointee},
    display,
    errors::SemaErrorKind,
    infer::{Infer, Mismatch, VarKind},
    items,
    lower_ty::Lower,
    poly::Poly,
    subst::Subst,
    thir::{
        ClosureDecl, ClosureIndex, LoopId, TExpr, TExprId, TExprKind, TLocal, TLocalDecl, TPat, TPatId, TPatKind, Thir,
        ThirListed,
    },
    ty::{Arg, List, Prim, TraitRef, TraitRefId, TyId, TyKind},
};
use crate::{
    comptime::statics::StaticId,
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, Reported},
    mir::instance::{ComptimeExpr, EnvValue, InstanceId, Item, Part},
    resolve::{DefId, DefKind, DefResolution, LocalId},
    source::FileId,
    syntax::{ast::*, span::Span},
};

/// Checks the body of `def`: a function or a constant. A
/// generic body is checked once, against its parameters' bounds; a
/// `comptime if` or `comptime for` in it that depends on them is left for
/// each instance (`typed_instance`).
pub fn typed_body(db: &mut Db, def: DefId) -> Rc<Thir> {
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
pub fn typed_comptime(db: &mut Db, key: ComptimeExpr) -> Rc<Thir> {
    let checker = Checker::new(db, key.owner, None);
    Rc::new(checker.comptime_expr(key))
}

/// Checks the body of an instance whose body depends on its generic
/// arguments (`Thir::per_instance`): the generic parameters are
/// replaced by the instance's arguments everywhere, so every `comptime if`
/// and `comptime for` can be decided, and only the parts that run are
/// checked. A closure has no body of its own here: it is checked with
/// the function that holds it.
pub fn typed_instance(db: &mut Db, id: InstanceId) -> Rc<Thir> {
    let instance = db.instances.get(id);
    let subst = db.instance_subst(&instance);
    let inst = InstanceArgs { subst, args: instance.args };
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
    let found = db.item_kind(
        def,
        |kind| match kind {
            ItemKind::Const(decl) => Some(decl.ty),
            _ => None,
        },
        "a constant's type is asked for of something that is not one",
    );
    let annotation = match found {
        Ok((_, annotation)) => annotation,
        Err(reported) => return Some(db.types.error(reported)),
    };
    match annotation {
        // The annotation's own errors are reported with the body.
        Some(ty) => Some(Lower::new(db, def).ty(ty)),
        // Its body being checked further up means the value needs itself.
        None if db.is_active(crate::db::QueryFrame::TypedBody(def)) => None,
        None => db.typed_body(def).value_ty,
    }
}

/// A trait the type `ty` must implement, waiting until inference knows
/// enough to decide.
#[derive(Clone, Debug)]
struct Obligation {
    bound: TraitRef,
    ty: TyId,
    span: Span,
    /// For the `Self` requirement of a call of a trait method, that
    /// method: on an `any(..)`, the call goes through the vtable, so the
    /// trait need only be listed and the method dynamic (`objects`).
    method: Option<DefId>,
}

/// The instance a per-instance check is for: the substitution that turns
/// the owner's generic parameters into the instance's arguments, and those
/// arguments in instance order (see `mir::instance`).
struct InstanceArgs {
    subst: Subst,
    args: List<Arg>,
}

/// Something decided at the end of the body, once inference knows every
/// type (see `finish`).
#[derive(Clone, Debug)]
enum Decision {
    /// What the operator `node`, a `Unary`, `Binary` or `CompoundAssign`
    /// node, calls: one instruction for primitives, the method `method` of
    /// `trait_def` otherwise.
    Operator {
        node: TExprId,
        op: crate::lang::OpTrait,
        lhs: TyId,
        args: List<Arg>,
    },
    /// Whether two types a `where` fact of `owner`, written as `pred`, says
    /// are one, as `J::Item == I::Item`, are one for a use at `span`.
    Equal {
        span: Span,
        owner: DefId,
        pred: ExprId,
        assoc: TyId,
        to: TyId,
    },
    /// Whether the number literal `node`, `lit`, fits its type.
    Literal { node: TExprId, lit: Lit },
    /// The operation of the cast `node` of `value` from `from` to `to`,
    /// decided while `from` was a number literal's type not yet known. Such
    /// a type becomes a type of the same class, so the cast stays allowed,
    /// but once it is known it may be `to` itself, and the cast is then the
    /// identity.
    Cast {
        node: TExprId,
        value: TExprId,
        from: TyId,
        to: TyId,
    },
    /// Whether the pattern of a `let`, a parameter, a `for` or a `catch`
    /// binding matches every value. `in_let` marks a `let`'s, whose error
    /// can point to `let ... else`.
    Irrefutable { pat: TPatId, in_let: bool },
    /// Whether the `match` `node` covers every value of `scrutinee`. Each
    /// arm is its pattern, and whether it has a guard; guarded arms do not
    /// count towards covering a value.
    Match {
        node: TExprId,
        scrutinee: TyId,
        arms: Vec<(TPatId, bool)>,
    },
}

/// Where `break` and `continue` naming a source loop go: for a loop, its
/// own `Loop` node; inside one unrolled copy of a `comptime for`, the copy
/// is left to go on with the next, and `break` leaves them all.
#[derive(Clone, Copy, Debug)]
struct LoopTarget {
    /// The loop `break` leaves.
    exit: LoopId,
    /// The jump `continue` makes.
    next: Jump,
    /// For a `loop`, the type of its `break` values; `None` for loops that
    /// break with nothing.
    value: Option<TyId>,
}

/// A jump to a loop.
#[derive(Clone, Copy, Debug)]
enum Jump {
    Continue(LoopId),
    Break(LoopId),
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
    out: Thir,
    /// The THIR local each source local in scope is, for names to read.
    /// An unrolled `comptime for` gives each copy of its body locals of its
    /// own, so the map is saved and restored around each.
    scope: HashMap<LocalId, TLocal>,
    /// How many unrolled `comptime for` copies are being checked.
    unrolled: u32,
    /// How many more copies of `comptime for` bodies this body may make
    /// (spec 12.8.10): each loop takes its items' count, so loops inside
    /// loops take theirs once for each copy around them. Once a loop goes
    /// past the limit, the proof of its error, which every later loop
    /// stands for.
    unroll_left: Result<u64, Reported>,
    /// For a per-instance check, the instance; `None` when the body is
    /// checked once for every instance.
    inst: Option<InstanceArgs>,
    /// The arguments a value computed at compile time is computed with:
    /// the instance's for a per-instance check, and otherwise the owner's
    /// own parameters, which only values that depend on none of them are
    /// computed with.
    args: List<Arg>,
    pending: Vec<Obligation>,
    /// Values in types waiting for inference (`values`).
    pending_values: Vec<values::ValueObligation>,
    /// What is decided at the end of the body, in the order it was met.
    decisions: Vec<Decision>,
    /// Whether the bindings of the pattern being checked are declared with
    /// `var`.
    binding_var: bool,
    /// The return type of the function or closure being checked; `None`
    /// outside one, as in a constant's value, which nothing returns from.
    ret: Option<TyId>,
    /// Where `break` and `continue` naming each enclosing source loop go.
    loops: HashMap<ExprId, LoopTarget>,
    /// The `loop`s that some `break` leaves, and so produce a value.
    broken: HashSet<LoopId>,
    next_loop: u32,
    /// Set by a call just before its callee is checked, and taken by the
    /// first expression checked after it, a parenthesis passing it on: the
    /// function that expression names is called, not used as a value, so
    /// its comptime parameters get their arguments (`fn_value`).
    as_callee: bool,
    unsafe_depth: u32,
    /// The expression being borrowed by `&` or `&mut`, if any, and whether
    /// mutably. Indexing with a range gives a slice, which exists only
    /// behind a reference, so it is allowed only as this expression.
    borrowed: Option<(ExprId, bool)>,
    /// The slice node made for the borrowed expression, which is already
    /// the reference the borrow gives.
    sliced: Option<TExprId>,
    /// The tuple of the spread being expanded, while it is checked. A range
    /// of a tuple of generic type there needs no type in the generic
    /// check, as the list it is spread into is checked for each instance.
    spread_operand: Option<ExprId>,
    /// Whether the body runs only at compile time, so it may hold `type`
    /// values: a function with a parameter or result of comptime-only type
    /// (spec 5.6.5), such as one that returns `type`, a constant, or an
    /// expression computed on its own (`typed_comptime`).
    comptime: bool,
    /// The first value `finalize` found unresolved because an opaque term
    /// in it cannot be computed, reported instead of an unknown type.
    value_failure: Option<(
        Rc<crate::sema::poly::OpTerm>,
        crate::sema::poly::Poly,
        crate::sema::poly::Poly,
    )>,
    /// While `finalize` resolves the tree, the proof the error type that
    /// stands for a type left unknown is made from: an error the body has
    /// already, or the one reported where the first unknown type is met.
    unknown_stand_in: Option<Reported>,
    /// Where `finalize` reports a type left unknown: the node, pattern or
    /// body whose types it is resolving.
    finalizing_at: Span,
    /// Whether one expression of the body is checked on its own, to be
    /// computed at compile time (`typed_comptime`): the body's locals have
    /// no values then.
    standalone: bool,
    /// How many `@typeof` operands are being checked around the current
    /// expression. Inside one nothing is evaluated, so the body's locals
    /// may be named even in code computed at compile time.
    unevaluated: u32,
    /// The items of the `comptime for` loops around the expression being
    /// checked, by the local each loop binds: those of the copy being
    /// checked, or, for an expression checked on its own, those of its
    /// environment.
    items: HashMap<LocalId, StaticId>,
    /// For an expression checked on its own, where it is written: locals
    /// declared inside it have values at compile time, unlike the rest of
    /// the body's.
    region: Option<Span>,
    /// The type each `@typeof(e)` gives, for the type being lowered.
    typeofs: HashMap<ExprId, TyId>,
    /// The type each part of the type being lowered computes at compile
    /// time, such as a `comptime for` item `T` or a field's `f.ty`
    /// (`special::type_value`).
    type_values: HashMap<ExprId, TyId>,
    /// Each `a[i]` that calls `Index::index`, and each place through
    /// `Deref::deref`, by its `Deref` node, so a use that needs the place
    /// mutable can make it call `index_mut` or `deref_mut`
    /// (`place::make_mutable`).
    trait_sites: HashMap<TExprId, place::TraitSite>,
    /// The closures and literals waiting to be checked after the rest of
    /// the body (see `later`).
    later: Vec<later::Later>,
    /// Whether the code being checked is in a `defer`, which nothing may
    /// leave; a closure inside one is a body of its own.
    in_defer: bool,
    /// The outer locals the closures being checked capture: inside a
    /// closure's body they are read-only copies (spec 9.14.1).
    captured: Vec<TLocal>,
}

impl<'db> Checker<'db> {
    fn new(db: &'db mut Db, owner: DefId, inst: Option<InstanceArgs>) -> Checker<'db> {
        let file = db.def(owner).file;
        let parsed = db.file_ast(file);
        let res = db.resolve_def(owner);
        let args = match &inst {
            Some(inst) => inst.args,
            None => {
                let args = items::identity_args(db, owner);
                db.types.intern_list(&args)
            }
        };
        Checker {
            db,
            owner,
            file,
            parsed,
            res,
            infer: Infer::new(),
            out: Thir::empty(),
            scope: HashMap::default(),
            unrolled: 0,
            unroll_left: Ok(comptime::UNROLL_LIMIT),
            inst,
            args,
            pending: Vec::new(),
            pending_values: Vec::new(),
            decisions: Vec::new(),
            binding_var: false,
            ret: None,
            loops: HashMap::default(),
            broken: HashSet::default(),
            next_loop: 0,
            unsafe_depth: 0,
            as_callee: false,
            borrowed: None,
            sliced: None,
            spread_operand: None,
            comptime: false,
            value_failure: None,
            unknown_stand_in: None,
            finalizing_at: Span::default(),
            standalone: false,
            unevaluated: 0,
            items: HashMap::default(),
            region: None,
            typeofs: HashMap::default(),
            type_values: HashMap::default(),
            trait_sites: HashMap::default(),
            later: Vec::new(),
            in_defer: false,
            captured: Vec::new(),
        }
    }

    // ---------------------------------------------------------------------
    // Bodies

    /// Checks the body of the item `item`, the owner's declaration; `None`
    /// for an item without a body to check.
    fn item(mut self, item: ItemId) -> Option<Thir> {
        let parsed = self.parsed.clone();
        match &parsed.ast[item].kind {
            ItemKind::Fn(decl) => self.function(decl),
            ItemKind::Const(decl) => {
                if !decl.params.is_empty() {
                    self.const_params(decl);
                }
                self.constant(decl.ty, decl.value)
            }
            _ => return None,
        }
        Some(self.finish())
    }

    /// Checks `key.expr` on its own (see `typed_comptime`).
    fn comptime_expr(mut self, key: ComptimeExpr) -> Thir {
        self.comptime = true;
        self.standalone = true;
        self.region = Some(self.span(key.expr));
        for (local, binding) in self.db.envs.get(key.env).to_vec() {
            match binding {
                EnvValue::Item(id) => {
                    self.items.insert(local, id);
                }
                EnvValue::Type(ty) => {
                    let ty = self.sub(ty);
                    let declared = self.declare(local);
                    self.out[declared].ty = ty;
                }
            }
        }
        let body = match key.ty {
            _ if key.part != Part::Whole => {
                let body = self.select(key.expr, key.part);
                self.out.value_ty = Some(self.ty_of(body));
                body
            }
            Some(ty) => {
                let ty = self.sub(ty);
                self.out.value_ty = Some(ty);
                self.check_expr(key.expr, ty)
            }
            None => {
                let body = self.expr(key.expr, None);
                self.out.value_ty = Some(self.ty_of(body));
                body
            }
        };
        self.out.body = Some(body);
        self.finish()
    }

    fn function(&mut self, decl: &FnDecl) {
        let sig = self.db.fn_sig(self.owner);
        let ret = self.sub(sig.ret);
        self.ret = Some(ret);
        let params: Vec<TyId> = sig.params.iter().map(|&ty| self.sub(ty)).collect();
        self.comptime = std::iter::once(ret)
            .chain(params)
            .any(|ty| crate::sema::items::comptime_only(self.db, ty));
        self.out.value_ty = Some(ret);
        let parsed = self.parsed.clone();
        let at = self.begin::<TPatId>();
        for (param, &ty) in decl.runtime_params(&parsed.ast).zip(sig.params.iter()) {
            let ty = self.sub(ty);
            let pat = self.pattern(param.pat, ty);
            self.decisions.push(Decision::Irrefutable { pat, in_let: false });
            self.push(pat);
        }
        self.out.params = self.finish_list(at);
        if let Some(body) = &decl.body {
            let body = self.block(body, Some(ret));
            self.out.body = Some(body);
        }
    }

    /// The rules for a constant with parameters: it states its type, which
    /// is all generic code sees of a computed one, and only a constant
    /// outside any impl or trait takes parameters.
    fn const_params(&mut self, decl: &ConstDecl) {
        let span = self.db.def(self.owner).name_span;
        if decl.ty.is_none() {
            let _ = self.error(span, SemaErrorKind::ParamConstWithoutType);
        }
        if items::generic_parent(self.db, self.owner).is_some() {
            let _ = self.error(span, SemaErrorKind::ParamConstInMember);
        }
    }

    fn constant(&mut self, annotation: Option<ExprId>, value: Option<ExprId>) {
        let declared = annotation.map(|ty| self.lower_ty(ty));
        // A constant's value is computed at compile time, so it may hold
        // types whatever its own type is, and one written without a type
        // may be a type or a constraint, as `const Num = type(Add, Eq);`.
        self.comptime = true;
        let Some(value) = value else {
            self.out.value_ty = declared;
            // Only a trait may leave a constant's value to its impls.
            let in_trait = items::generic_parent(self.db, self.owner)
                .is_some_and(|parent| self.db.def(parent).kind == DefKind::Trait);
            let span = self.db.def(self.owner).name_span;
            if !in_trait {
                let _ = self.error(span, SemaErrorKind::ConstWithoutValue);
            } else if declared.is_none() {
                let _ = self.error(span, SemaErrorKind::ConstWithoutType);
            }
            return;
        };
        let body = match declared {
            Some(ty) => {
                self.out.value_ty = Some(ty);
                self.check_expr(value, ty)
            }
            None => {
                let body = self.expr(value, None);
                self.out.value_ty = Some(self.ty_of(body));
                body
            }
        };
        self.out.body = Some(body);
    }

    // ---------------------------------------------------------------------
    // Building the tree

    /// A new expression node.
    fn node(&mut self, kind: TExprKind, ty: TyId, span: Span) -> TExprId {
        let id = TExprId::new(self.out.exprs.len());
        self.out.exprs.push(TExpr { kind, ty, span });
        id
    }

    /// A new expression node written as `expr`.
    fn node_at(&mut self, expr: ExprId, kind: TExprKind, ty: TyId) -> TExprId {
        let span = self.span(expr);
        self.node(kind, ty, span)
    }

    /// The node for code with an error at `span`, which `reported` says
    /// is reported.
    fn error_node(&mut self, span: Span, reported: Reported) -> TExprId {
        let ty = self.db.types.error(reported);
        self.node(TExprKind::Error(reported), ty, span)
    }

    /// Reports `kind` at `expr` and gives an error node there.
    fn fail(&mut self, expr: ExprId, kind: SemaErrorKind) -> TExprId {
        let span = self.span(expr);
        let reported = self.error(span, kind);
        self.error_node(span, reported)
    }

    /// Reports `kind` at `expr`.
    fn reject(&mut self, expr: ExprId, kind: SemaErrorKind) -> Reported {
        let span = self.span(expr);
        self.error(span, kind)
    }

    /// The error type, for an error `reported` says is reported.
    fn error_ty(&mut self, reported: Reported) -> TyId {
        self.db.types.error(reported)
    }

    /// Reports an internal error at `span`: a state the checker believes
    /// cannot happen (see `diagnostics`).
    fn internal(&mut self, span: Span, what: &'static str) -> Reported {
        self.db
            .internal_error(Diagnostic::internal(Some((self.file, span)), what))
    }

    /// The proof for the error node the parser left at `expr`: the parser
    /// reports every one (or the lexer, for a token it could not read).
    fn parse_error(&mut self, expr: ExprId) -> Reported {
        let span = self.span(expr);
        self.parse_error_at(span)
    }

    /// The proof for what the parser found wrong at `span`.
    fn parse_error_at(&mut self, span: Span) -> Reported {
        let at = Some((self.file, span));
        let parsed = self.parsed.clone();
        self.db.reported_among(
            &parsed.diagnostics,
            at,
            "the parser left an error node without reporting it",
        )
    }

    /// The proof for the name or path at `expr`, which name resolution
    /// left unresolved or broken off: it reports where.
    fn unresolved(&mut self, expr: ExprId) -> Reported {
        let span = self.span(expr);
        self.unresolved_at(span)
    }

    /// The proof for what name resolution found wrong at `span`.
    fn unresolved_at(&mut self, span: Span) -> Reported {
        let at = Some((self.file, span));
        let res = self.res.clone();
        self.db.reported_among(
            &res.diagnostics,
            at,
            "name resolution left a name unresolved without reporting it",
        )
    }

    /// A new pattern node.
    fn pat_node(&mut self, kind: TPatKind, ty: TyId, span: Span) -> TPatId {
        let id = TPatId::new(self.out.pats.len());
        self.out.pats.push(TPat { kind, ty, span });
        id
    }

    /// The type of a node.
    fn ty_of(&self, node: TExprId) -> TyId {
        self.out[node].ty
    }

    /// The `void` value at `span`.
    fn void_node(&mut self, span: Span) -> TExprId {
        let void = self.prim(Prim::Void);
        self.node(TExprKind::Void, void, span)
    }

    /// A list of `values`.
    fn list<T: ThirListed>(&mut self, values: &[T]) -> List<T> {
        T::arena_mut(&mut self.out.lists).alloc(values)
    }

    /// Where a new list of `T`s starts; `push` adds to it and
    /// `finish_list` ends it.
    fn begin<T: ThirListed>(&self) -> usize {
        T::arena(&self.out.lists).begin()
    }

    fn push<T: ThirListed>(&mut self, value: T) {
        T::arena_mut(&mut self.out.lists).push(value);
    }

    fn finish_list<T: ThirListed>(&mut self, at: usize) -> List<T> {
        T::arena_mut(&mut self.out.lists).finish(at)
    }

    /// A new loop id.
    fn new_loop(&mut self) -> LoopId {
        self.next_loop += 1;
        LoopId(self.next_loop - 1)
    }

    /// A new closure, whose parameters and body are filled in once they
    /// are checked.
    fn new_closure(&mut self, decl: ClosureDecl) -> ClosureIndex {
        let index = ClosureIndex::new(self.out.closures.len());
        self.out.closures.push(decl);
        index
    }

    // ---------------------------------------------------------------------
    // Locals and instances

    /// The THIR local for the source local `local`: the one in scope, or a
    /// new one with a fresh type when it is first met, at the pattern that
    /// declares it.
    fn declare(&mut self, local: LocalId) -> TLocal {
        if let Some(&found) = self.scope.get(&local) {
            return found;
        }
        let ty = self.infer.fresh(&mut self.db.types, VarKind::Any);
        let decl = &self.res.locals[local.index()];
        let (mutable, name) = (decl.mutable, decl.name.name);
        let id = TLocal::new(self.out.locals.len());
        self.out.locals.push(TLocalDecl {
            ty,
            mutable,
            source: Some(local),
            name: Some(name),
            unrolled: self.unrolled > 0,
            once: false,
        });
        self.scope.insert(local, id);
        id
    }

    /// A local of the checker's own, holding a value of type `ty` that is
    /// read where the desugared code needs it. It is immutable unless the
    /// code that declares it says otherwise.
    fn temp(&mut self, ty: TyId) -> TLocal {
        let id = TLocal::new(self.out.locals.len());
        self.out.locals.push(TLocalDecl {
            ty,
            mutable: false,
            source: None,
            name: None,
            unrolled: self.unrolled > 0,
            once: false,
        });
        id
    }

    /// The type of the source local `local`.
    fn local_ty(&mut self, local: LocalId) -> TyId {
        let id = self.declare(local);
        self.out[id].ty
    }

    /// The item `local` holds when it is bound by an unrolled `comptime
    /// for` around the expression being checked.
    fn item_of(&self, local: LocalId) -> Option<StaticId> {
        self.items.get(&local).copied()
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
            Some(inst) => {
                let value = self.db.types.intern_poly(value);
                match inst.subst.arg(self.db, Arg::Value(value)) {
                    Arg::Value(value) => self.db.types.poly(value).clone(),
                    // Kept as it is; the internal error stops the compile.
                    Arg::Ty(_) => {
                        let what = "a value is substituted with a type";
                        let _ = self.db.internal_error(Diagnostic::internal(None, what));
                        self.db.types.poly(value).clone()
                    }
                }
            }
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

    fn error(&mut self, span: Span, kind: SemaErrorKind) -> Reported {
        self.db
            .report(&mut self.out.diagnostics, Diagnostic::sema(self.file, span, kind))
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
        self.db.types.kind(ty)
    }

    /// The kind of `ty` where code needs to know it, such as the operand of
    /// an operator or the value a field is read from. A type still unknown
    /// may be an associated type, such as `T::Output` of a call, waiting on
    /// a requirement that what is known by now decides, so the waiting
    /// requirements are settled first.
    fn known_kind(&mut self, ty: TyId) -> TyKind {
        if matches!(self.kind(ty), TyKind::Var(_, VarKind::Any)) {
            self.settle(false);
        }
        self.kind(ty)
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
        self.erroneous(ty).is_some()
    }

    /// The proof `ty` carries when the error type is in it, with what
    /// inference knows filled in.
    fn erroneous(&mut self, ty: TyId) -> Option<Reported> {
        let ty = self.resolved(ty);
        Reported::carried(&self.db.types, ty)
    }

    /// A type written in the body, such as a `let` annotation.
    /// Every `@typeof(e)` inside it is given the type of `e` first, and
    /// every part that computes a type at compile time its type (see
    /// `special`); for a per-instance check the instance's arguments are
    /// filled in.
    fn lower_ty(&mut self, expr: ExprId) -> TyId {
        self.type_operands(expr);
        let mut lower = Lower::new(self.db, self.owner);
        lower.typeofs = std::mem::take(&mut self.typeofs);
        lower.type_values = std::mem::take(&mut self.type_values);
        let ty = lower.ty(expr);
        self.typeofs = std::mem::take(&mut lower.typeofs);
        self.type_values = std::mem::take(&mut lower.type_values);
        let diagnostics = lower.diagnostics;
        self.take_lowered(diagnostics);
        self.sub(ty)
    }

    /// Adds what a type lowering reported, each kept already, to this
    /// body's diagnostics.
    fn take_lowered(&mut self, diagnostics: Vec<Diagnostic>) {
        for diagnostic in diagnostics {
            if !self.out.diagnostics.contains(&diagnostic) {
                self.out.diagnostics.push(diagnostic);
            }
        }
    }

    /// A trait written in the body, as in a qualified path's
    /// `(S as Trait(args))`, with the instance's arguments filled in for a
    /// per-instance check.
    fn lower_trait(&mut self, expr: ExprId) -> Result<TraitRef, Reported> {
        let mut lower = Lower::new(self.db, self.owner);
        let bound = lower.trait_ref(expr);
        let diagnostics = lower.diagnostics;
        self.take_lowered(diagnostics);
        let bound = bound?;
        Ok(match &self.inst {
            Some(inst) => inst.subst.trait_ref(self.db, bound),
            None => bound,
        })
    }

    /// A value written in a type position in the body, such as the `4` in
    /// `[0; 4]`, with the instance's arguments filled in for a
    /// per-instance check.
    fn lower_value(&mut self, expr: ExprId) -> Result<Poly, Reported> {
        let mut lower = Lower::new(self.db, self.owner);
        let value = lower.value(expr);
        let diagnostics = lower.diagnostics;
        self.take_lowered(diagnostics);
        value.map(|value| self.sub_value(value))
    }

    // ---------------------------------------------------------------------
    // Expected types

    /// Checks `expr` against the type its context expects, converting its
    /// value by a coercion where one applies.
    fn check_expr(&mut self, expr: ExprId, expected: TyId) -> TExprId {
        let node = self.expr(expr, Some(expected));
        self.coerce_to(node, expected)
    }

    /// Converts the value of `node` to `expected`, giving the node that
    /// does: a `Coerce` around it when a coercion applies, and `node`
    /// itself when the types are unified. Reports a mismatch if neither
    /// makes them fit.
    fn coerce_to(&mut self, node: TExprId, expected: TyId) -> TExprId {
        let (found, span) = (self.out[node].ty, self.out[node].span);
        if let (TyKind::Type(bounds), TyKind::Type(_)) = (self.kind(expected), self.kind(found))
            && !bounds.is_empty()
        {
            return self.type_to_constraint(node, bounds);
        }
        match coerce::coerce(self.db, &mut self.infer, found, expected) {
            Ok(coerced) => {
                for pending in coerced.pending {
                    self.pending.push(Obligation {
                        bound: pending.bound,
                        ty: pending.ty,
                        span,
                        method: None,
                    });
                }
                match coerced.coercion {
                    // `&T` to `&T::Target`: the target is `expected`'s pointee.
                    // `coerce` makes a deref only where `expected` is already
                    // a reference, not a variable, and inference never
                    // changes a type that is not a variable.
                    Some(Coercion::Ref { pointee: Pointee::Deref, .. }) => {
                        let TyKind::Ref { mutable, to } = self.kind(expected) else {
                            let span = self.out[node].span;
                            let reported = self.internal(span, "a deref coerces to something other than a reference");
                            return self.error_node(span, reported);
                        };
                        self.deref_call(node, mutable, to)
                    }
                    Some(coercion) => self.node(TExprKind::Coerce { value: node, coercion }, expected, span),
                    None => node,
                }
            }
            Err(Mismatch) => {
                let _ = self.mismatch(span, expected, found);
                node
            }
        }
    }

    /// A type value where `type(bounds)` is expected, as the value of a
    /// type function or of a constant of a constraint type. A type written
    /// directly must satisfy the bounds here, at its definition, in terms
    /// of the parameters' bounds; any other type value is checked once it
    /// is computed (`comptime::type_value`).
    fn type_to_constraint(&mut self, node: TExprId, bounds: List<TraitRefId>) -> TExprId {
        let span = self.out[node].span;
        if let TExprKind::Type(ty) = self.out[node].kind {
            for i in 0..bounds.len() {
                let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
                self.require(bound, ty, span);
            }
        }
        let expected = self.intern(TyKind::Type(bounds));
        self.type_value_as(node, expected)
    }

    /// The type value `node` as a value of the type `type(...)` `expected`:
    /// itself when its type is that already, and a `Bounds` coercion of it
    /// otherwise, so every value has the type of the place it goes to.
    pub(super) fn type_value_as(&mut self, node: TExprId, expected: TyId) -> TExprId {
        if self.resolved(self.out[node].ty) == expected {
            return node;
        }
        let span = self.out[node].span;
        let kind = TExprKind::Coerce { value: node, coercion: Coercion::Bounds };
        self.node(kind, expected, span)
    }

    /// Makes two types equal, reporting a mismatch at `span` if they cannot
    /// be.
    /// `unify`, giving the proof of the mismatch it reports.
    fn conform(&mut self, span: Span, expected: TyId, found: TyId) -> Result<(), Reported> {
        match self.infer.unify(&mut self.db.types, expected, found) {
            Ok(()) => Ok(()),
            Err(Mismatch) => Err(self.mismatch(span, expected, found)),
        }
    }

    fn unify(&mut self, span: Span, expected: TyId, found: TyId) -> bool {
        match self.infer.unify(&mut self.db.types, expected, found) {
            Ok(()) => true,
            Err(Mismatch) => {
                let _ = self.mismatch(span, expected, found);
                false
            }
        }
    }

    fn mismatch(&mut self, span: Span, expected: TyId, found: TyId) -> Reported {
        if let Some(reported) = self.erroneous(expected).or_else(|| self.erroneous(found)) {
            return reported;
        }
        let both_closures = matches!(
            (self.kind(expected), self.kind(found)),
            (TyKind::Closure { .. }, TyKind::Closure { .. })
        );
        let expected = self.show(expected);
        let found = self.show(found);
        // Two closures with one signature are written alike, but each has
        // a type of its own.
        if both_closures {
            return self.error(span, SemaErrorKind::OtherClosure { ty: found });
        }
        self.error(span, SemaErrorKind::Mismatch { expected, found })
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
