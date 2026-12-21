//! The typed tree (THIR): what checking a function, constant or
//! comptime expression produces, and what MIR lowering consumes. It is a
//! small core language over the source syntax, with every decision the
//! checker made written into the node that needs it: each node's type,
//! what each name and call refers to, field positions, conversions, and
//! how references are looked through. Lowering reads nothing else, never
//! the AST, so a node kind is the whole contract between the two stages.
//!
//! Syntax that means the same as core nodes is rewritten by the checker
//! into them (desugared): `while` and `for` become `Loop`, a counted range
//! binds its start once, a method call passes its receiver as an ordinary
//! argument, and a `comptime if` or `comptime for` becomes the code it
//! selects or unrolls. A new piece of syntax with no new meaning therefore
//! touches only the parser and the checker. A genuinely new operation adds
//! a node kind here, and lowering does not compile until it handles it.
//!
//! Nodes live in arenas on `Thir` and refer to each other by id, like the
//! AST. Every type here is fully resolved: no inference variable leaves
//! the checker, and a type that could not be determined is
//! `TyId::ERROR`, with the error reported. Types may still mention the
//! owner's generic parameters; lowering fills in the instance's arguments.
//!
//! Generic arguments of a function are listed in one sequence: those of
//! the impl or trait it belongs to first, then the function's own. For a
//! trait method, the impl is not chosen until MIR knows the concrete
//! types, so the trait method, the `Self` type and the trait's arguments
//! are recorded instead.
//!
//! # How to
//!
//! Add syntax that means the same as existing code (sugar):
//!
//! 1. Parse it (`syntax::parser`).
//! 2. In the checker (`sema::check`), check it and build the nodes it
//!    means, as `for` builds a `Loop` (`check::control`).
//!
//! Nothing after the checker changes.
//!
//! Add a new operation:
//!
//! 1. Add its node kind to `TExprKind` (or `TPatKind`), with its children
//!    in `Thir::for_each_child` (or `for_each_pat_child`).
//! 2. Build it in the checker (`sema::check`).
//! 3. Lower it (`mir::lower`), which does not compile until it does.

use std::ops::{Index, IndexMut};

use super::{
    coerce::Coercion,
    tables::{casts::Cast, intrinsics::Intrinsic, traps::Trap},
    ty::{Arg, GenericId, List, TraitRefId, TyId, Types},
};
use crate::{
    comptime::statics::StaticId,
    diagnostics::{Diagnostic, Reported},
    list::ListArena,
    mir::instance::ComptimeExpr,
    resolve::{DefId, LocalId},
    syntax::{
        ast::{BinOp, Lit, UnOp},
        span::Span,
        symbol::Symbol,
    },
};

/// A checked body.
#[derive(Debug)]
pub struct Thir {
    pub exprs: Vec<TExpr>,
    pub pats: Vec<TPat>,
    pub locals: Vec<TLocalDecl>,
    pub closures: Vec<ClosureDecl>,
    pub lists: ThirLists,
    /// The patterns of a function's runtime parameters, matched against
    /// its arguments in order.
    pub params: List<TPatId>,
    /// The body's value: a function's block, a constant's value, or the
    /// expression checked on its own. `None` for an item with no body to
    /// check, such as an intrinsic.
    pub body: Option<TExprId>,
    /// The type of the body's result: a function's return type, or the
    /// type of a constant's value. `None` for an item with no body to
    /// check, and for a trait's constant written with neither a type nor
    /// a value, which is reported.
    pub value_ty: Option<TyId>,
    /// The proof for a body that could not be checked at all, such as one
    /// whose check needs itself: it has an error that is reported
    /// elsewhere.
    pub errors_elsewhere: Option<Reported>,
    /// Whether the body holds a `comptime if` or `comptime for` that
    /// depends on generic parameters. Such a region is checked only per
    /// instance (`Db::typed_instance`), and every instance lowers from
    /// that checked copy instead of this one.
    pub per_instance: bool,
    pub diagnostics: Vec<Diagnostic>,
}

impl Thir {
    /// Whether the body has an error: one reported while checking it, or
    /// an error node standing for one reported earlier, such as a value
    /// that failed to parse. Such a body cannot be lowered.
    /// The proof an error node of this body holds, standing where a
    /// reported error was met, or the proof it could not be checked. Its own diagnostics are proven through the
    /// database (`Db::body_errors`).
    pub fn error_node(&self) -> Option<Reported> {
        if self.errors_elsewhere.is_some() {
            return self.errors_elsewhere;
        }
        let expr = self.exprs.iter().find_map(|expr| match expr.kind {
            TExprKind::Error(reported) => Some(reported),
            _ => None,
        });
        expr.or_else(|| {
            self.pats.iter().find_map(|pat| match pat.kind {
                TPatKind::Error(reported) => Some(reported),
                _ => None,
            })
        })
    }

    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty() || self.error_node().is_some()
    }

    /// A body with nothing in it and no value: what an item without a body
    /// to check gives.
    pub fn empty() -> Thir {
        Thir {
            exprs: Vec::new(),
            pats: Vec::new(),
            locals: Vec::new(),
            closures: Vec::new(),
            lists: ThirLists::default(),
            params: List::default(),
            body: None,
            value_ty: None,
            errors_elsewhere: None,
            per_instance: false,
            diagnostics: Vec::new(),
        }
    }

    /// A body with nothing in it that stands for one that could not be
    /// checked, for the reason `reported` says is reported.
    pub fn with_error(reported: Reported) -> Thir {
        let mut thir = Thir::empty();
        thir.errors_elsewhere = Some(reported);
        thir
    }

    /// The elements of `list`.
    #[inline]
    pub fn list<T: ThirListed>(&self, list: List<T>) -> &[T] {
        T::arena(&self.lists).get(list)
    }

    /// The local declared for the source local `source` outside every
    /// unrolled `comptime for`, if any.
    pub fn root_local(&self, source: LocalId) -> Option<TLocal> {
        self.locals
            .iter()
            .position(|decl| (decl.source == Some(source)) && !decl.unrolled)
            .map(TLocal::new)
    }
}

impl Thir {
    /// Whether anything in the tree depends on a generic parameter: a
    /// region checked per instance, a type, a callee's or an associated
    /// constant's generic arguments, a value parameter, or a type tested
    /// with `is`. An expression checked on its own that does is computed
    /// per instance.
    pub fn mentions_params(&self, types: &Types) -> bool {
        if self.per_instance {
            return true;
        }
        let arg = |arg: &Arg| match *arg {
            Arg::Ty(ty) => types.mentions_params(ty),
            Arg::Value(value) => types.poly(value).mentions(&|_| true),
        };
        let list = |args: List<Arg>| types.list(args).iter().any(arg);
        let callee = |callee: &Callee| match *callee {
            Callee::Fn { args, .. } | Callee::Intrinsic { args, .. } => list(args),
            Callee::Trait { self_ty, trait_args, args, .. } => {
                types.mentions_params(self_ty) || list(trait_args) || list(args)
            }
            Callee::Primitive | Callee::Dynamic { .. } => false,
        };
        let expr = |expr: &TExpr| {
            types.mentions_params(expr.ty)
                || match &expr.kind {
                    TExprKind::Fn(c)
                    | TExprKind::Call { callee: c, .. }
                    | TExprKind::Unary { callee: c, .. }
                    | TExprKind::Binary { callee: c, .. }
                    | TExprKind::CompoundAssign { callee: c, .. } => callee(c),
                    TExprKind::Type(ty) | TExprKind::Decls { from: crate::reflect::Source::Type(ty), .. } => {
                        types.mentions_params(*ty)
                    }
                    TExprKind::AssocConst(ConstRef::Item { args, .. }) => list(*args),
                    TExprKind::AssocConst(ConstRef::Trait { self_ty, trait_args, .. }) => {
                        types.mentions_params(*self_ty) || list(*trait_args)
                    }
                    TExprKind::ConstParam(_) => true,
                    TExprKind::Is { ty, bounds } => {
                        types.mentions_params(*ty) || types.trait_refs(*bounds).any(|bound| list(bound.args))
                    }
                    _ => false,
                }
        };
        self.exprs.iter().any(expr)
            || self.pats.iter().any(|pat| types.mentions_params(pat.ty))
            || self.locals.iter().any(|local| types.mentions_params(local.ty))
    }
}

/// A node another node holds directly.
#[derive(Clone, Copy, Debug)]
pub enum Child {
    Expr(TExprId),
    Pat(TPatId),
}

impl Thir {
    /// Calls `f` with each node `node` holds directly, in evaluation
    /// order. A closure's parameters and body count as its children.
    pub fn for_each_child(&self, node: TExprId, mut f: impl FnMut(Child)) {
        use TExprKind as K;
        let mut expr = |id: TExprId| f(Child::Expr(id));
        match self[node].kind {
            K::Lit { .. }
            | K::Local(_)
            | K::Fn(_)
            | K::Const(_)
            | K::AssocConst(_)
            | K::ConstParam(_)
            | K::EnumVariant(_)
            | K::Type(_)
            | K::Module(_)
            | K::Decls { .. }
            | K::Static(_)
            | K::Comptime(_)
            | K::Void
            | K::Chained
            | K::Is { .. }
            | K::Continue(_)
            | K::Trap(_)
            | K::Deferred(_)
            | K::Waiting
            | K::Error(_) => {}
            K::Field { base: one, .. }
            | K::Deref(one)
            | K::Present(one)
            | K::Unwrap(one)
            | K::UnionField { base: one, .. }
            | K::IsVariant { value: one, .. }
            | K::Tag(one)
            | K::TagName(one)
            | K::Borrow { place: one, .. }
            | K::Unary { operand: one, .. }
            | K::Cast { value: one, .. }
            | K::Coerce { value: one, .. }
            | K::Repeat(one)
            | K::Try(one) => expr(one),
            K::Index { base: a, index: b, .. }
            | K::OptChain { base: a, then: b, .. }
            | K::OrElse { lhs: a, rhs: b }
            | K::Binary { lhs: a, rhs: b, .. }
            | K::Compare { lhs: a, rhs: b, .. }
            | K::Logic { lhs: a, rhs: b, .. }
            | K::Concat { lhs: a, rhs: b }
            | K::Assign { place: a, value: b }
            | K::CompoundAssign { place: a, value: b, .. } => {
                expr(a);
                expr(b);
            }
            K::Slice { base, start, end, .. } => {
                expr(base);
                start.into_iter().chain(end).for_each(expr);
            }
            K::Call { args, .. } | K::Array(args) => self.list(args).iter().copied().for_each(expr),
            K::CallValue { callee, args } => {
                expr(callee);
                self.list(args).iter().copied().for_each(expr);
            }
            K::Struct { fields } => self.list(fields).iter().for_each(|field| expr(field.value)),
            K::UnionVariant { payload, .. } => payload.into_iter().for_each(expr),
            K::Closure(index) => {
                let closure = &self[index];
                self.list(closure.captures)
                    .iter()
                    .for_each(|&capture| f(Child::Expr(capture)));
                self.list(closure.params).iter().for_each(|&pat| f(Child::Pat(pat)));
                f(Child::Expr(closure.body));
            }
            K::Block { stmts, tail } => {
                for stmt in self.list(stmts) {
                    match *stmt {
                        TStmt::Let { pat, value, otherwise } => {
                            value.into_iter().for_each(|value| f(Child::Expr(value)));
                            otherwise.into_iter().for_each(|otherwise| f(Child::Expr(otherwise)));
                            f(Child::Pat(pat));
                        }
                        TStmt::Expr(value) | TStmt::Defer(value) => f(Child::Expr(value)),
                    }
                }
                tail.into_iter().for_each(|tail| f(Child::Expr(tail)));
            }
            K::If { cond, then, otherwise } => {
                expr(cond);
                expr(then);
                otherwise.into_iter().for_each(expr);
            }
            K::LetCond { pat, value } => {
                f(Child::Expr(value));
                f(Child::Pat(pat));
            }
            K::Match { scrutinee, arms } => {
                f(Child::Expr(scrutinee));
                for arm in self.list(arms) {
                    f(Child::Pat(arm.pat));
                    arm.guard.into_iter().for_each(|guard| f(Child::Expr(guard)));
                    f(Child::Expr(arm.body));
                }
            }
            K::Loop { body, next, .. } => {
                expr(body);
                next.into_iter().for_each(expr);
            }
            K::Break { value, .. } | K::Return(value) => value.into_iter().for_each(expr),
            K::Catch { lhs, binding, handler } => {
                f(Child::Expr(lhs));
                binding.into_iter().for_each(|pat| f(Child::Pat(pat)));
                f(Child::Expr(handler));
            }
        }
    }

    /// Calls `f` with each node the pattern `pat` holds directly.
    pub fn for_each_pat_child(&self, pat: TPatId, mut f: impl FnMut(Child)) {
        match self[pat].kind {
            TPatKind::Wild | TPatKind::Bind { .. } | TPatKind::Null | TPatKind::EnumVariant(_) | TPatKind::Error(_) => {
            }
            TPatKind::Deref(inner) | TPatKind::Present(inner) => f(Child::Pat(inner)),
            TPatKind::Value(value) => f(Child::Expr(value)),
            TPatKind::Range { lo, hi, .. } => {
                f(Child::Expr(lo));
                f(Child::Expr(hi));
            }
            TPatKind::Struct { fields } => self.list(fields).iter().for_each(|field| f(Child::Pat(field.pat))),
            TPatKind::UnionVariant { payload, .. } => payload.into_iter().for_each(|pat| f(Child::Pat(pat))),
            TPatKind::Or(alternatives) => self.list(alternatives).iter().for_each(|&pat| f(Child::Pat(pat))),
        }
    }

    /// Calls `f` with every expression node reachable from the body and the
    /// parameters, parents before their children.
    pub fn walk(&self, mut f: impl FnMut(TExprId)) {
        let mut stack: Vec<Child> = self.body.map(Child::Expr).into_iter().collect();
        stack.extend(self.list(self.params).iter().rev().map(|&pat| Child::Pat(pat)));
        while let Some(child) = stack.pop() {
            let at = stack.len();
            match child {
                Child::Expr(node) => {
                    f(node);
                    self.for_each_child(node, |child| stack.push(child));
                }
                Child::Pat(pat) => self.for_each_pat_child(pat, |child| stack.push(child)),
            }
            stack[at..].reverse();
        }
    }
}

impl Default for Thir {
    fn default() -> Thir {
        Thir::empty()
    }
}

/// Declares an id type for one of `Thir`'s arenas, indexing `Thir` with it.
macro_rules! thir_id {
    ($(#[$doc:meta])* $id:ident, $node:ty, $field:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $id(u32);

        impl $id {
            pub fn new(index: usize) -> $id {
                $id(u32::try_from(index).expect("fewer than 2^32 nodes"))
            }

            pub fn index(self) -> usize {
                self.0 as usize
            }
        }

        impl Index<$id> for Thir {
            type Output = $node;

            fn index(&self, id: $id) -> &$node {
                &self.$field[id.index()]
            }
        }

        impl IndexMut<$id> for Thir {
            fn index_mut(&mut self, id: $id) -> &mut $node {
                &mut self.$field[id.index()]
            }
        }
    };
}

thir_id!(
    /// An expression of a `Thir`.
    TExprId,
    TExpr,
    exprs
);
thir_id!(
    /// A pattern of a `Thir`.
    TPatId,
    TPat,
    pats
);
thir_id!(
    /// A local of a `Thir`: a variable of the source, or one the checker
    /// introduced. Each iteration of an unrolled `comptime for` declares
    /// its own.
    TLocal,
    TLocalDecl,
    locals
);
thir_id!(
    /// A closure expression of a `Thir`.
    ClosureIndex,
    ClosureDecl,
    closures
);

/// A loop of a `Thir`, which `break` and `continue` name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LoopId(pub u32);

/// A type the THIR keeps lists of, with the arena in `ThirLists` that holds
/// them.
pub trait ThirListed: Copy {
    fn arena(lists: &ThirLists) -> &ListArena<Self>;
    fn arena_mut(lists: &mut ThirLists) -> &mut ListArena<Self>;
}

/// Declares `ThirLists`, one `ListArena` per listed type.
macro_rules! thir_lists {
    ($($ty:ty => $field:ident),* $(,)?) => {
        /// The arenas holding every list of a `Thir`, one per type.
        #[derive(Debug, Default)]
        pub struct ThirLists {
            $($field: ListArena<$ty>,)*
        }

        $(
            impl ThirListed for $ty {
                #[inline]
                fn arena(lists: &ThirLists) -> &ListArena<Self> {
                    &lists.$field
                }

                #[inline]
                fn arena_mut(lists: &mut ThirLists) -> &mut ListArena<Self> {
                    &mut lists.$field
                }
            }
        )*
    };
}

thir_lists! {
    TExprId => exprs,
    TPatId => pats,
    TStmt => stmts,
    TArm => arms,
    FieldInit => inits,
    FieldPat => field_pats,
    TLocal => named,
}

/// A local's declaration.
#[derive(Clone, Copy, Debug)]
pub struct TLocalDecl {
    pub ty: TyId,
    pub mutable: bool,
    /// The source variable, or `None` for one the checker introduced for
    /// desugared code, which nothing in the source can name.
    pub source: Option<LocalId>,
    /// The name, for MIR text; the checker's own locals have none.
    pub name: Option<Symbol>,
    /// Whether it is declared inside an unrolled `comptime for`.
    pub unrolled: bool,
    /// Declared by a `let` with no value, so one assignment gives it its
    /// value; move checking refuses a second (spec 9.2).
    pub once: bool,
}

/// A closure expression: its parameters, its body, and what it captures:
/// the reads of outer locals, or of the items of unrolled `comptime for`
/// loops, whose values the closure holds in that order. Inside the body, a
/// captured local is read through the closure's environment.
#[derive(Clone, Copy, Debug)]
pub struct ClosureDecl {
    /// The closure's type, a `TyKind::Closure`.
    pub ty: TyId,
    pub params: List<TPatId>,
    pub body: TExprId,
    pub captures: List<TExprId>,
    pub span: Span,
}

/// An expression with its type and where it is written.
#[derive(Clone, Copy, Debug)]
pub struct TExpr {
    pub kind: TExprKind,
    pub ty: TyId,
    pub span: Span,
}

/// What an expression is. Places, which can be read, assigned or
/// borrowed where they are, are `Local`, `Const`, `Static`, `Field`,
/// `Deref`, `Index`, `Present` and `Chained`; everything else is a value.
#[derive(Clone, Copy, Debug)]
pub enum TExprKind {
    // ---------------------------------------------------------------------
    // Values and names
    /// A literal of the node's type; `negative` for one written after `-`.
    Lit {
        lit: Lit,
        negative: bool,
    },
    Local(TLocal),
    /// A function or trait method used as a value.
    Fn(Callee),
    /// A constant item, read as immutable static data.
    Const(DefId),
    /// An associated constant reached through a type, read as immutable
    /// static data once the constant is chosen.
    AssocConst(ConstRef),
    /// A value generic parameter such as `N` in `fn f<N: int>()`.
    ConstParam(GenericId),
    /// Variant `index` of the node's enum type, as its backing value.
    EnumVariant(u32),
    /// A type written as a value of type `type`, in code that runs at
    /// compile time.
    Type(TyId),
    /// A path naming a module, as a value of type `module`, in code that
    /// runs at compile time (spec 5.6.6).
    Module(DefId),
    /// `@decls(x)`: the declarations `from` lists that `module`, where the
    /// call is written, sees (spec 7.8.10).
    Decls {
        from: crate::reflect::Source,
        module: DefId,
    },
    /// A value computed at compile time, read as static data: the item of
    /// an unrolled `comptime for`.
    Static(StaticId),
    /// `comptime e`: computed at compile time on its own, per instance.
    Comptime(ComptimeExpr),
    /// The void value `{}`.
    Void,

    // ---------------------------------------------------------------------
    // Places
    /// Field `index` of a struct, a tuple or an anonymous struct.
    Field {
        base: TExprId,
        index: u32,
    },
    /// What a reference or raw pointer points at.
    Deref(TExprId),
    /// An element of an array or a slice, after the bounds check.
    Index {
        base: TExprId,
        index: TExprId,
    },
    /// The value inside an optional that is known to be present.
    Present(TExprId),

    // ---------------------------------------------------------------------
    // Reading through optionals and unions
    /// `base!`: the optional's value, or a `null_unwrap` trap.
    Unwrap(TExprId),
    /// Field `index` of a union, read as an optional: the payload when it
    /// is the active variant, and `null` otherwise.
    UnionField {
        base: TExprId,
        index: u32,
    },
    /// `base?.rest`: `null` when the optional `base` is `null`; otherwise
    /// `then`, made optional unless it already is (`flatten`). Inside
    /// `then`, `Chained` is the value in `base`, where it is, or, when
    /// `take` is set, the value taken out of `base` into a local, which is
    /// put back once `then` is done: a method that borrows the value
    /// `&mut` borrows that local, never the optional's payload.
    OptChain {
        base: TExprId,
        then: TExprId,
        flatten: bool,
        take: bool,
    },
    /// The present value of the optional the innermost enclosing
    /// `OptChain` tests, as a place.
    Chained,
    /// `lhs or rhs` on an optional: its value, or `rhs` when it is `null`.
    OrElse {
        lhs: TExprId,
        rhs: TExprId,
    },
    /// Whether the union `value` holds variant `index`, as a `bool`.
    IsVariant {
        value: TExprId,
        index: u32,
    },
    /// The active variant's position in the union `value`, as an `int`.
    Tag(TExprId),
    /// The name of the active variant of the union or plain enum `value`.
    TagName(TExprId),

    // ---------------------------------------------------------------------
    // References and slices
    Borrow {
        place: TExprId,
        mutable: bool,
    },
    /// `&base[start..end]` or `&mut base[...]`: a reference to the
    /// elements from `start` up to before `end`, the start and the length
    /// when missing. Traps unless `start <= end <= len`.
    Slice {
        base: TExprId,
        start: Option<TExprId>,
        end: Option<TExprId>,
        mutable: bool,
    },
    // ---------------------------------------------------------------------
    // Operations
    /// A call of a function, trait method, intrinsic or `any` method.
    Call {
        callee: Callee,
        args: List<TExprId>,
    },
    /// A call of a value of function or closure type.
    CallValue {
        callee: TExprId,
        args: List<TExprId>,
    },
    /// `-x`, `~x` or `not x`: one instruction for primitives, the
    /// operator's trait method otherwise.
    Unary {
        op: UnOp,
        callee: Callee,
        operand: TExprId,
    },
    /// An arithmetic, bitwise or shift operator, chosen like `Unary`.
    Binary {
        op: BinOp,
        callee: Callee,
        lhs: TExprId,
        rhs: TExprId,
    },
    /// `==`, `!=`, `<`, `<=`, `>` or `>=`: directly on scalars, through
    /// `Eq` and `Ord` otherwise.
    Compare {
        op: BinOp,
        lhs: TExprId,
        rhs: TExprId,
    },
    /// `a and b` or `a or b` on `bool`, evaluating `b` only when needed.
    Logic {
        and: bool,
        lhs: TExprId,
        rhs: TExprId,
    },
    /// `a ++ b`: one array of `a`'s elements followed by `b`'s.
    Concat {
        lhs: TExprId,
        rhs: TExprId,
    },
    Cast {
        value: TExprId,
        cast: Cast,
    },
    /// An implicit conversion of `value` to the node's type.
    Coerce {
        value: TExprId,
        coercion: Coercion,
    },
    /// `T is type(...)`: whether `ty` implements every trait in `bounds`,
    /// decided once `ty` is concrete.
    Is {
        ty: TyId,
        bounds: List<TraitRefId>,
    },
    Assign {
        place: TExprId,
        value: TExprId,
    },
    /// `place op= value`, with `place` found once.
    CompoundAssign {
        op: BinOp,
        callee: Callee,
        place: TExprId,
        value: TExprId,
    },

    // ---------------------------------------------------------------------
    // Building values
    /// A struct, a tuple, an anonymous struct or a range: each field's
    /// value by position, in the order they are evaluated.
    Struct {
        fields: List<FieldInit>,
    },
    /// Variant `index` of the node's union type, with its payload.
    UnionVariant {
        index: u32,
        payload: Option<TExprId>,
    },
    Array(List<TExprId>),
    /// `[elem; n]`, with the length in the node's array type.
    Repeat(TExprId),
    Closure(ClosureIndex),

    // ---------------------------------------------------------------------
    // Control
    Block {
        stmts: List<TStmt>,
        tail: Option<TExprId>,
    },
    /// `if cond { then } else { otherwise }`; the condition is a `bool`
    /// or a `LetCond`.
    If {
        cond: TExprId,
        then: TExprId,
        otherwise: Option<TExprId>,
    },
    /// `let pattern = value` as an `if` condition: true when the pattern
    /// matches, which binds its names in the `then` branch.
    LetCond {
        pat: TPatId,
        value: TExprId,
    },
    Match {
        scrutinee: TExprId,
        arms: List<TArm>,
    },
    /// Runs `body`, then `next`, and again, until a `break`. `continue`
    /// goes to `next`. A loop with a value gives what `break` gives.
    Loop {
        id: LoopId,
        body: TExprId,
        next: Option<TExprId>,
    },
    Break {
        id: LoopId,
        value: Option<TExprId>,
    },
    Continue(LoopId),
    Return(Option<TExprId>),
    /// `try value`: `Try::branch(value)` gives a `ControlFlow`; its
    /// `proceed` payload is the result, and its `exit` payload leaves the
    /// function through `FromResidual::from_residual`.
    Try(TExprId),
    /// `lhs catch |binding| handler`: like `try`, but the `exit` payload
    /// goes to `handler` instead of leaving.
    Catch {
        lhs: TExprId,
        binding: Option<TPatId>,
        handler: TExprId,
    },
    /// A trap that always happens.
    Trap(Trap),
    /// A `comptime if` or `comptime for` that depends on generic
    /// parameters, checked per instance (see `Thir::per_instance`), with
    /// the locals around it that it names. Only the move check lowers it,
    /// in a generic body (`mir::moves::check_generic`), as possibly
    /// reading, moving and assigning each of them.
    Deferred(List<TLocal>),
    /// A struct literal whose type is not known yet, put in place once it
    /// is (`check::later`). Finishing the tree replaces any left over as
    /// an internal error, so a finished tree holds none.
    Waiting,
    /// Code with an error, holding the proof that it is reported. Never
    /// lowered.
    Error(Reported),
}

/// A statement of a block.
#[derive(Clone, Copy, Debug)]
pub enum TStmt {
    /// `let pattern = value`; without a value, the locals are assigned
    /// later. `otherwise`, of type `never`, runs when `value` does not
    /// match the pattern, which only a `let ... else` lets happen.
    Let {
        pat: TPatId,
        value: Option<TExprId>,
        otherwise: Option<TExprId>,
    },
    /// An expression evaluated for what it does.
    Expr(TExprId),
    /// `defer e`: `e` runs, for what it does, when the block is left, after
    /// every later `defer` of the block.
    Defer(TExprId),
}

/// An arm of a `match`.
#[derive(Clone, Copy, Debug)]
pub struct TArm {
    pub pat: TPatId,
    pub guard: Option<TExprId>,
    pub body: TExprId,
    pub span: Span,
}

/// A field of a `Struct` node: its position in the type, and its value.
#[derive(Clone, Copy, Debug)]
pub struct FieldInit {
    pub index: u32,
    pub value: TExprId,
}

/// A field of a struct pattern: its position, and its pattern.
#[derive(Clone, Copy, Debug)]
pub struct FieldPat {
    pub index: u32,
    pub pat: TPatId,
}

/// A pattern with the type of the value it matches.
#[derive(Clone, Copy, Debug)]
pub struct TPat {
    pub kind: TPatKind,
    pub ty: TyId,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub enum TPatKind {
    Wild,
    /// Binds the value, or a reference to it, to `local`.
    Bind {
        local: TLocal,
        mode: BindMode,
    },
    /// Looks through a reference: `pat` matches what it points at.
    Deref(TPatId),
    /// Equal to `value`, a literal or a constant: directly for scalars,
    /// through `Eq` otherwise.
    Value(TExprId),
    /// `null`.
    Null,
    /// `lo..hi` or `lo..=hi`.
    Range {
        lo: TExprId,
        hi: TExprId,
        inclusive: bool,
    },
    /// A struct, tuple or anonymous struct, field by field.
    Struct {
        fields: List<FieldPat>,
    },
    /// Variant `index` of a union, with its payload's pattern.
    UnionVariant {
        index: u32,
        payload: Option<TPatId>,
    },
    /// Variant `index` of a plain enum.
    EnumVariant(u32),
    Or(List<TPatId>),
    /// `pat!`: a present optional whose value matches `pat`.
    Present(TPatId),
    /// A pattern with an error, holding the proof that it is reported.
    Error(Reported),
}

/// How a binding takes its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindMode {
    Value,
    Ref,
    RefMut,
}

/// What a call or operator calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function item with its generic arguments.
    Fn { def: DefId, args: List<super::ty::Arg> },
    /// A trait method: the impl is chosen once `self_ty` is concrete.
    /// `args` are the method's own generic arguments.
    Trait {
        method: DefId,
        self_ty: TyId,
        trait_args: List<super::ty::Arg>,
        args: List<super::ty::Arg>,
    },
    /// A function marked `#[intrinsic]`, which the compiler supplies: the
    /// declared function `def`, or, with `None`, an intrinsic the checker
    /// calls itself, which is only ever called, never used as a value.
    Intrinsic {
        which: Intrinsic,
        def: Option<DefId>,
        args: List<super::ty::Arg>,
    },
    /// An operator on primitives, which is one instruction.
    Primitive,
    /// A method of an `any(...)` value, called through its vtable.
    Dynamic { method: DefId },
}

/// A constant that takes generic arguments: one read through a type, such
/// as `T::N` or `S::N`, or a constant with parameters, such as `Bounds(i8)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstRef {
    /// A constant with its generic arguments: an inherent impl's constant
    /// with the impl's arguments, or a constant with parameters with its
    /// own.
    Item { def: DefId, args: List<super::ty::Arg> },
    /// A constant of a trait: the impl that gives its value, or the
    /// trait's default, is chosen once `self_ty` is concrete.
    Trait {
        item: DefId,
        self_ty: TyId,
        trait_args: List<super::ty::Arg>,
    },
}
