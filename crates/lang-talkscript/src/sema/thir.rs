//! The typed tree of one body: every expression and pattern carries its
//! resolved type, names are resolved to definitions and locals, method calls
//! and operators are explicit, and coercions are separate nodes.

use super::{Const, GenericArg, TraitRef, Ty};
use crate::{
    resolve::{DefId, LocalId},
    syntax::{ast::BinOp, span::Span, symbol::Symbol},
};

macro_rules! thir_id {
    ($id:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $id(u32);

        impl $id {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

thir_id!(TExprId);
thir_id!(TPatId);
thir_id!(TStmtId);

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Thir {
    pub exprs: Vec<TExpr>,
    pub pats: Vec<TPat>,
    pub stmts: Vec<TStmt>,
    /// Every local, indexed by `LocalId`: those name resolution found first,
    /// then temporaries the checker introduced.
    pub locals: Vec<TLocal>,
    pub closures: Vec<TClosure>,
    /// The parameter patterns of a function, in order.
    pub params: Vec<TPatId>,
    /// The function body, or the value of a constant or global.
    pub body: Option<TExprId>,
}

impl Thir {
    pub fn expr(&self, id: TExprId) -> &TExpr {
        &self.exprs[id.index()]
    }

    pub fn pat(&self, id: TPatId) -> &TPat {
        &self.pats[id.index()]
    }

    pub fn stmt(&self, id: TStmtId) -> &TStmt {
        &self.stmts[id.index()]
    }

    pub(crate) fn add_expr(&mut self, expr: TExpr) -> TExprId {
        self.exprs.push(expr);
        TExprId((self.exprs.len() - 1) as u32)
    }

    pub(crate) fn add_pat(&mut self, pat: TPat) -> TPatId {
        self.pats.push(pat);
        TPatId((self.pats.len() - 1) as u32)
    }

    pub(crate) fn add_stmt(&mut self, stmt: TStmt) -> TStmtId {
        self.stmts.push(stmt);
        TStmtId((self.stmts.len() - 1) as u32)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct TLocal {
    pub name: Symbol,
    pub mutable: bool,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TClosure {
    pub params: Vec<TPatId>,
    pub ret: Ty,
    pub body: TExprId,
    /// The captured locals of the enclosing body, in order of first use.
    pub captures: Vec<LocalId>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TExpr {
    pub kind: TExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TLit {
    Int(i128),
    /// The bits of an `f64`; an `f32` literal is rounded when lowered.
    Float(u64),
    Bool(bool),
    Char(char),
    Str(Symbol),
    Null,
    /// `{}`, the void value.
    Void,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TUnOp {
    Neg,
    BitNot,
    Not,
}

/// What a call invokes.
#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    /// A free function or a function in an impl. `generics` holds the impl's
    /// parameters and then the function's own `<...>` parameters; `comptime`
    /// holds the values of comptime value parameters by parameter index,
    /// which are left out of the call's runtime arguments.
    Fn {
        def: DefId,
        generics: Vec<GenericArg>,
        comptime: Vec<(u32, GenericArg)>,
    },
    /// A trait method, dispatched on `self_ty` once it is known.
    Trait {
        trait_ref: TraitRef,
        self_ty: Ty,
        method: DefId,
        generics: Vec<GenericArg>,
        comptime: Vec<(u32, GenericArg)>,
    },
    /// A value of function type, or one that implements `Call`.
    Value(TExprId),
}

/// An implicit conversion at a coercion site.
#[derive(Clone, Debug, PartialEq)]
pub enum Coercion {
    NeverToAny,
    /// `T` to `?T`.
    WrapOptional,
    /// `*T` to `&T` or `&mut T`, borrowing the pointee.
    OwnedToRef {
        mutable: bool,
    },
    RefMutToRef,
    StaticToRef,
    /// `Vec(T)` to `&[T]` or `&mut [T]`, borrowing the elements.
    VecToSlice {
        mutable: bool,
    },
    /// A closure with no captures to a function value.
    ClosureToFn,
    /// A pointer to a sized value to the same pointer to `any(bounds)`.
    ToDyn {
        source: Ty,
    },
    /// `any(A, B)` to `any()` behind the same pointer.
    DynToEmpty,
}

/// Which built-in protocol a `for` loop uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ForKind {
    /// `Range(T)` of an integer type or `char`.
    Range,
    RangeInclusive,
    RangeFrom,
    /// `[T; N]` by value.
    Array,
    /// `&[T]`, `&[T; N]`, `&Vec(T)` or `&Pool(T)`, yielding references.
    Slice {
        mutable: bool,
    },
    /// A `Vec(T)` place, yielding references to its elements.
    VecPlace {
        mutable: bool,
    },
    /// A `Pool(T)` place, yielding references to its live slots.
    PoolPlace {
        mutable: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    Alloc,
    Destroy,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingNeg,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TArm {
    pub pat: TPatId,
    pub guard: Option<TExprId>,
    pub body: TExprId,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TExprKind {
    Lit(TLit),
    Local(LocalId),
    Global(DefId),
    /// A `const` item; `generics` instantiate an associated constant's impl.
    Const {
        def: DefId,
        generics: Vec<GenericArg>,
    },
    /// A plain enum value.
    EnumValue(i128),
    /// A function item used as a value.
    FnItem {
        def: DefId,
        generics: Vec<GenericArg>,
    },
    /// A comptime constant evaluated during checking.
    ComptimeValue(Const),
    Call {
        callee: Callee,
        args: Vec<TExprId>,
    },
    Unary {
        op: TUnOp,
        operand: TExprId,
    },
    /// Every binary operator except `or` on optionals. On primitives these
    /// are built-in operations; otherwise they call the operator trait.
    Binary {
        op: BinOp,
        lhs: TExprId,
        rhs: TExprId,
    },
    /// `opt or other`.
    OptionalOr {
        lhs: TExprId,
        rhs: TExprId,
    },
    Cast(TExprId),
    Deref(TExprId),
    Ref {
        mutable: bool,
        place: TExprId,
    },
    /// A struct or tuple field, by declaration index.
    Field {
        base: TExprId,
        index: u32,
    },
    /// Reading a union field, which yields an optional.
    UnionField {
        base: TExprId,
        index: u32,
    },
    /// `base?.rest`: evaluates `base`; when present, binds its value to
    /// `temp`, evaluates `then` and wraps it in an optional.
    OptionalChain {
        base: TExprId,
        temp: LocalId,
        then: TExprId,
    },
    Unwrap(TExprId),
    /// A struct, anonymous struct or tuple: one value per field, in field order.
    Struct(Vec<TExprId>),
    /// A union value: the variant's field index and payload.
    Union {
        index: u32,
        value: TExprId,
    },
    Array(Vec<TExprId>),
    ArrayRepeat {
        elem: TExprId,
        count: Const,
    },
    /// `base ++ rhs` on arrays.
    Concat {
        lhs: TExprId,
        rhs: TExprId,
    },
    Index {
        base: TExprId,
        index: TExprId,
    },
    /// `base[range]`, an unsized place of type `[T]` or `str`.
    Slice {
        base: TExprId,
        range: TExprId,
    },
    Assign {
        place: TExprId,
        value: TExprId,
    },
    CompoundAssign {
        op: BinOp,
        place: TExprId,
        value: TExprId,
    },
    Block {
        stmts: Vec<TStmtId>,
        tail: Option<TExprId>,
        unsafe_: bool,
    },
    If {
        cond: TExprId,
        then: TExprId,
        otherwise: Option<TExprId>,
    },
    IfLet {
        pat: TPatId,
        scrutinee: TExprId,
        then: TExprId,
        otherwise: Option<TExprId>,
    },
    Match {
        scrutinee: TExprId,
        arms: Vec<TArm>,
    },
    Loop {
        body: TExprId,
    },
    While {
        cond: TExprId,
        body: TExprId,
    },
    WhileLet {
        pat: TPatId,
        scrutinee: TExprId,
        body: TExprId,
    },
    For {
        pat: TPatId,
        iter: TExprId,
        kind: ForKind,
        body: TExprId,
    },
    /// `target` is the loop expression.
    Break {
        target: TExprId,
        value: Option<TExprId>,
    },
    Continue {
        target: TExprId,
    },
    Return(Option<TExprId>),
    Closure(u32),
    /// `try expr`: propagates the residual through the enclosing function's
    /// `FromResidual` impl.
    Try(TExprId),
    Catch {
        lhs: TExprId,
        binding: Option<TPatId>,
        handler: TExprId,
    },
    Coerce {
        kind: Coercion,
        expr: TExprId,
    },
    Builtin {
        builtin: Builtin,
        args: Vec<TExprId>,
    },
    /// A loop placeholder used while its body is being checked, replaced
    /// before the body is returned.
    Pending,
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TStmt {
    pub kind: TStmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TStmtKind {
    Let { pat: TPatId, init: Option<TExprId> },
    Expr(TExprId),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TPat {
    pub kind: TPatKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TPatKind {
    Wild,
    /// A binding; `by_ref` is set when it binds a reference to the matched
    /// place, with the reference's mutability.
    Bind {
        local: LocalId,
        by_ref: Option<bool>,
    },
    Lit(TLit),
    /// An integer or `char` range; `hi` is inclusive.
    Range {
        lo: i128,
        hi: i128,
    },
    /// A `const` item, compared by value.
    Const(DefId),
    EnumValue(i128),
    /// A struct or tuple, one pattern per listed field index.
    Struct {
        fields: Vec<(u32, TPatId)>,
    },
    Union {
        index: u32,
        pat: TPatId,
    },
    Or(Vec<TPatId>),
    Present(TPatId),
    /// Matching through a reference: the inner pattern applies to the
    /// referenced value and binds by reference.
    Deref {
        mutable: bool,
        inner: TPatId,
    },
    Error,
}
