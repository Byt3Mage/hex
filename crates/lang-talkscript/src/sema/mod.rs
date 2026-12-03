//! Semantic analysis: lowering type expressions, generic parameters,
//! function signatures, struct, union and enum layouts, traits, impl headers
//! and coherence, and the type checking of bodies into THIR.

#[cfg(test)]
mod body_tests;
mod check;
mod exhaust;
mod infer;
mod items;
mod lower;
mod pat;
mod solve;
#[cfg(test)]
mod tests;
pub mod thir;
pub mod ty;

use thiserror::Error;

pub use check::BodyCheck;
pub(crate) use check::check_body;
pub(crate) use items::{
    adt, check_impl, const_level, declared_type, fn_sig, generics, impl_header, trait_def, trait_impls,
};
pub(crate) use solve::{all_impls, inherent_impls};
pub use ty::{
    Const, ConstVar, FieldTy, FloatTy, GenericArg, InferTy, IntTy, Intrinsic, Poly, Subst, TraitRef, Ty, TyFolder,
    TyInterner, TyKind,
};

use crate::{
    diagnostics::Diagnostic,
    resolve::DefId,
    syntax::{ast::Visibility, span::Span, symbol::Symbol},
};

/// What a generic parameter ranges over.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamKind {
    /// A type with these bounds.
    Type(Vec<TraitRef>),
    /// A constant of this type: an integer type, `bool`, `char` or a plain enum.
    Const(Ty),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericParamDef {
    pub name: Symbol,
    pub span: Span,
    pub kind: ParamKind,
}

/// The parameters in `<...>` of a function or impl, or in `(...)` of a
/// struct, union or trait.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Generics {
    pub owner: DefId,
    pub params: Vec<GenericParamDef>,
    pub diagnostics: Vec<Diagnostic>,
}

/// `ty is type(bounds...)` from a `where` clause or a supertrait list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pred {
    pub ty: Ty,
    pub bounds: Vec<TraitRef>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSig {
    /// The bound name, when the parameter's pattern is a plain name.
    pub name: Option<Symbol>,
    /// Marked `comptime`, or typed `type` or `type(...)`.
    pub comptime: bool,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSig {
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    pub preds: Vec<Pred>,
    /// Declared `#[host]`: the embedder supplies the body.
    pub host: bool,
    pub has_body: bool,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AdtKind {
    Struct,
    Union,
    Enum,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDef {
    /// `None` for a positional field.
    pub name: Option<Symbol>,
    pub ty: Ty,
    pub vis: Visibility,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantDef {
    pub name: Symbol,
    pub value: i128,
    pub span: Span,
}

/// The layout of a named struct, union or enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdtDef {
    pub kind: AdtKind,
    pub fields: Vec<FieldDef>,
    pub variants: Vec<VariantDef>,
    /// The backing integer type of an enum.
    pub backing: Option<IntTy>,
    /// Declared `#[linear]`.
    pub linear: bool,
    pub preds: Vec<Pred>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssocConst {
    pub name: Symbol,
    pub def: DefId,
    pub ty: Option<Ty>,
    pub has_default: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitDef {
    pub supers: Vec<TraitRef>,
    pub preds: Vec<Pred>,
    pub methods: Vec<(Symbol, DefId)>,
    pub consts: Vec<AssocConst>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplHeader {
    pub trait_ref: Option<TraitRef>,
    pub self_ty: Ty,
    pub preds: Vec<Pred>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Diagnostics from checking an impl's members against its trait.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImplCheck {
    pub diagnostics: Vec<Diagnostic>,
}

/// Every impl of one trait across all packages, with overlap diagnostics.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraitImpls {
    pub impls: Vec<DefId>,
    pub diagnostics: Vec<Diagnostic>,
}

/// The declared type of a `const` or global, if it has one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredType {
    pub ty: Option<Ty>,
    pub diagnostics: Vec<Diagnostic>,
}

/// The type of a constant inside a type: an integer of a known or not yet
/// known type, a `bool`, a `char` or a plain enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstTy {
    Int(Option<IntTy>),
    Bool,
    Char,
    Enum(DefId),
}

/// What an expression in a type position evaluates to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
    Type(Ty),
    Const(Const, ConstTy),
    /// A struct or union with parameters, not yet applied.
    Ctor(DefId),
    /// `Vec` or `Pool`, not yet applied.
    IntrinsicCtor(Intrinsic),
    Trait(DefId),
    TraitRef(TraitRef),
    Fn(DefId),
    Error,
}

/// The value of a `const` item, when it is used inside a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstLevel {
    pub level: Level,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SemaErrorKind {
    #[error("expected a type, found {found}")]
    ExpectedType { found: String },
    #[error("expected a trait, found {found}")]
    ExpectedTrait { found: String },
    #[error("`{name}` takes {expected} argument(s), but {found} were given")]
    WrongArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("`{name}` needs arguments: it takes {expected} parameter(s)")]
    MissingArgs { name: String, expected: usize },
    #[error("evaluating {what} requires the comptime interpreter")]
    NeedsInterpreter { what: String },
    #[error("{what} cannot appear in a type")]
    NotTypeLevel { what: String },
    #[error("`{name}` is not known at compile time")]
    RuntimeValue { name: String },
    #[error("`{name}` depends on itself")]
    ConstCycle { name: String },
    #[error("expected a constant of type `{expected}`, found {found}")]
    ConstMismatch { expected: String, found: String },
    #[error("`{op}` in a type needs operands known at compile time")]
    SymbolicOperation { op: &'static str },
    #[error("value {value} does not fit in `{ty}`")]
    ConstOverflow { value: String, ty: String },
    #[error("division by zero in a constant")]
    ConstDivByZero,
    #[error("shift by {amount} is out of range for a {bits}-bit integer")]
    ConstShift { amount: String, bits: u32 },
    #[error("array length cannot be negative")]
    NegativeLength,
    #[error("`{ty}` cannot be the type of a const parameter; use an integer, `bool`, `char` or a plain enum")]
    BadConstParamType { ty: String },
    #[error("cannot infer which enum `.{name}` belongs to")]
    UninferredEnumLit { name: String },
    #[error("`{name}` is not a variant of `{ty}`")]
    NoSuchVariant { name: String, ty: String },
    #[error("enum backing type must be an integer type, found `{ty}`")]
    EnumBacking { ty: String },
    #[error("`{name}` is declared more than once")]
    DuplicateMember { name: String },
    #[error("unknown attribute `{name}`")]
    UnknownAttribute { name: String },
    #[error("`#[{name}]` is not allowed on {item}")]
    MisplacedAttribute { name: String, item: &'static str },
    #[error("a function without a body must be in a trait or declared `#[host]`")]
    MissingBody,
    #[error("a `#[host]` function has no body; the embedder supplies it")]
    HostWithBody,
    #[error("a `const` outside a trait needs a value")]
    ConstWithoutValue,
    #[error("expected a `where` predicate of the form `T is type(...)`")]
    ExpectedPredicate,
    #[error("`Self` cannot appear in the type an impl is for")]
    SelfInImplHead,
    #[error("an impl must be for a type constructor applied to distinct parameters, found `{ty}`")]
    ImplHeadShape { ty: String },
    #[error("parameter `{name}` of this impl does not appear in the trait or the type")]
    UnconstrainedImplParam { name: String },
    #[error("inherent impls must be for a struct, union or enum declared in this package, found `{ty}`")]
    InherentImplForeign { ty: String },
    #[error("an impl of `{trait_name}` for `{ty}` must be in the package of the trait or of the type")]
    OrphanImpl { trait_name: String, ty: String },
    #[error("`{name}` is computed from a type's structure and cannot be implemented")]
    ComputedTrait { name: String },
    #[error("conflicting impls of `{trait_name}` for `{ty}`")]
    OverlappingImpl { trait_name: String, ty: String },
    #[error("missing `{name}` from the impl of `{trait_name}`")]
    MissingTraitItem { name: String, trait_name: String },
    #[error("`{name}` is not a member of trait `{trait_name}`")]
    NotATraitMember { name: String, trait_name: String },
    #[error("`{name}` does not match the trait: expected `{expected}`, found `{found}`")]
    SignatureMismatch {
        name: String,
        expected: String,
        found: String,
    },
    #[error("`{name}` has {found} generic parameter(s), but the trait declares {expected}")]
    GenericCountMismatch {
        name: String,
        expected: usize,
        found: usize,
    },

    // Bodies
    #[error("expected `{expected}`, found `{found}`")]
    TypeMismatch { expected: String, found: String },
    #[error("type annotations needed: cannot infer {what}")]
    CannotInfer { what: String },
    #[error("{what} cannot be used as a value")]
    NotAValue { what: String },
    #[error("no field `{name}` on `{ty}`")]
    UnknownField { name: String, ty: String },
    #[error("field `{name}` is private")]
    PrivateField { name: String },
    #[error("missing fields: {names}")]
    MissingFields { names: String },
    #[error("a union literal names exactly one field, found {found}")]
    UnionFieldCount { found: usize },
    #[error("a union pattern names exactly one field and has no `..`")]
    UnionPattern,
    #[error("a struct with named fields cannot take positional values here")]
    PositionalInNamed,
    #[error("`{ty}` is not a struct, union or tuple")]
    NotAStruct { ty: String },
    #[error("`{ty}` cannot be called")]
    NotCallable { ty: String },
    #[error("expected {expected} argument(s), found {found}")]
    ArgCount { expected: usize, found: usize },
    #[error("no method `{name}` on `{ty}`")]
    NoMethod { name: String, ty: String },
    #[error("no item `{name}` in `{ty}`")]
    NoMember { name: String, ty: String },
    #[error("more than one `{name}` applies here")]
    AmbiguousMethod { name: String },
    #[error("`{ty}` does not implement `{trait_name}`")]
    Unsatisfied { ty: String, trait_name: String },
    #[error("`{op}` cannot be applied to `{ty}`")]
    BadOperand { op: &'static str, ty: String },
    #[error("the left side of `or` must have a known type, `bool` or an optional")]
    OrNeedsType,
    #[error("this is not a place that can be assigned or referenced")]
    NotAPlace,
    #[error("cannot assign through {what}")]
    ImmutablePlace { what: String },
    #[error("cannot reference {what}: only heap storage and static data can be referenced")]
    NotReferenceable { what: String },
    #[error("cannot cast `{from}` to `{to}`")]
    InvalidCast { from: String, to: String },
    #[error("cannot dereference `{ty}`")]
    DerefNonPointer { ty: String },
    #[error("a raw pointer can only be dereferenced inside `unsafe`")]
    RawDerefOutsideUnsafe,
    #[error("`{ty}` cannot be indexed")]
    NotIndexable { ty: String },
    #[error("`{ty}` cannot be iterated by `for`")]
    NotIterable { ty: String },
    #[error("`break` with a value is only allowed in `loop`")]
    BreakWithValue,
    #[error("`return` outside a function")]
    ReturnOutsideFn,
    #[error("`if` without `else` must have type `void`, found `{ty}`")]
    IfWithoutElse { ty: String },
    #[error("literal {value} does not fit in `{ty}`")]
    LiteralOutOfRange { value: String, ty: String },
    #[error("negative literal for unsigned type `{ty}`")]
    NegativeUnsigned { ty: String },
    #[error("this is not a valid pattern")]
    NotAPattern,
    #[error("this range pattern matches nothing")]
    EmptyRangePattern,
    #[error("non-exhaustive match: `{missing}` is not covered")]
    NonExhaustive { missing: String },
    #[error("refutable pattern: `{missing}` is not covered")]
    RefutablePattern { missing: String },
    #[error("unknown builtin `@{name}`")]
    UnknownBuiltin { name: String },
    #[error("`@{name}` takes {expected} argument(s), found {found}")]
    BuiltinArgs {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("{what} is part of the intrinsic API proposal awaiting review")]
    IntrinsicPendingReview { what: String },
    #[error("trait `{trait_name}` cannot be used in `any(...)`")]
    NotObjectSafe { trait_name: String },
    #[error("the linear type `{ty}` can only become a trait object whose traits include `Destroy`")]
    LinearToDyn { ty: String },
    #[error("a mutable global can only hold `&static` references, but `{ty}` holds others")]
    GlobalHoldsReference { ty: String },
}

impl Diagnostic {
    pub fn sema(file: crate::source::FileId, span: Span, kind: SemaErrorKind) -> Self {
        Self {
            file: Some(file),
            span,
            kind: crate::diagnostics::DiagnosticKind::Sema(kind),
        }
    }
}
