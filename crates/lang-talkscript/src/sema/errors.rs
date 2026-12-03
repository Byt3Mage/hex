//! Every error semantic analysis reports, with its message. Names and types
//! inside messages are already rendered as text, so a message reads the
//! same wherever it is printed.
//!
//! # How to add a type error
//!
//! Add a variant here with its `#[error(...)]` message, then report it with
//! `Diagnostic::sema(file, span, kind)` where the problem is found.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SemaErrorKind {
    // Types written in signatures.
    #[error("`{what}` is not a type")]
    NotAType { what: String },
    #[error("`{what}` is not a trait")]
    NotATrait { what: String },
    #[error("`{name}` takes {expected} argument(s) but {found} were given")]
    WrongArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("`{what}` is not a value")]
    NotAValue { what: String },
    #[error("this length or argument overflows a 64-bit integer")]
    ValueOverflow,
    #[error("no associated type `{name}` on `{on}`")]
    UnknownAssoc { name: String, on: String },
    #[error("{what} needs compile-time evaluation, which is not supported yet")]
    NeedsComptime { what: &'static str },

    // Generic parameters and predicates.
    #[error("a value parameter must be an integer, `bool`, `char` or a plain enum")]
    BadValueParam,
    #[error("a `where` predicate must have the form `T is type(...)` for a generic parameter `T`")]
    BadPredicate,

    // Attributes and bodies.
    #[error("unknown attribute `{name}` on {what}")]
    UnknownAttribute { name: String, what: &'static str },
    #[error("`#[{name}]` takes {expected}")]
    AttributeArgs { name: String, expected: &'static str },
    #[error("unknown intrinsic `{name}`")]
    UnknownIntrinsic { name: String },
    #[error("intrinsics can only be declared in `core`")]
    IntrinsicOutsideCore,
    #[error("a function without a body must be in a trait, or declared `#[host]` or `#[intrinsic]`")]
    MissingBody,
    #[error("a `#[host]` or `#[intrinsic]` function cannot have a body")]
    UnexpectedBody,

    // Declarations.
    #[error("`{name}` is declared more than once")]
    DuplicateField { name: String },
    #[error("enum variant value {value} is used more than once")]
    DuplicateVariantValue { value: i64 },
    #[error("an enum's backing type must be an integer type")]
    BadEnumBacking,
    #[error("the type of an impl must be a type constructor applied to distinct parameters of the impl")]
    ImplHeadNotSimple,
    #[error("`Self` cannot be used in the header of an impl")]
    SelfInImplHeader,
    // Impls.
    #[error("an impl must be in the package that declares its trait or its type")]
    OrphanImpl,
    #[error("`{ty}` already implements `{trait_name}`")]
    ConflictingImpl { trait_name: String, ty: String },
    #[error("`Copy` cannot be implemented: a type is `Copy` when it is not `Move`")]
    CopyImpl,
    #[error("this impl is missing `{name}`")]
    MissingMember { name: String },
    #[error("`{name}` is not a member of trait `{trait_name}`")]
    NotATraitMember { name: String, trait_name: String },
    #[error("`{name}` must have the trait's signature `{expected}`, but has `{found}`")]
    MethodMismatch {
        name: String,
        expected: String,
        found: String,
    },
    #[error("the generic parameters of `{name}` must match the trait's")]
    MethodGenericsMismatch { name: String },
}
