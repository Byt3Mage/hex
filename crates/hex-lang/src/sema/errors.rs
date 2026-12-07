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
    #[error("`{what}` has no value for these arguments: `{computed}` {reason}")]
    ValueFailed {
        what: String,
        computed: String,
        reason: &'static str,
    },

    // Generic parameters and predicates.
    #[error("a value parameter must be an integer, `bool`, `char` or a plain enum")]
    BadValueParam,
    #[error("`where {predicate}` does not hold{values}")]
    WhereFailed { predicate: String, values: String },
    #[error("`{instance}` is used here; the errors in it are reported where they are")]
    InstantiatedHere { instance: String },
    #[error(
        "`{name}` uses itself with a larger type each time, so its instances never end; its types nest past {limit} levels here"
    )]
    EndlessInstances { name: String, limit: usize },

    // Attributes and bodies.
    #[error("unknown attribute `{name}` on {what}")]
    UnknownAttribute { name: String, what: &'static str },
    #[error("`#[{name}]` takes {expected}")]
    AttributeArgs { name: String, expected: &'static str },
    #[error("unknown intrinsic `{name}`")]
    UnknownIntrinsic { name: String },
    #[error("unknown special builtin `{name}`")]
    UnknownSpecial { name: String },
    #[error("intrinsics can only be declared in `core`")]
    IntrinsicOutsideCore,
    #[error("`{name}` contains itself by value, so it has no size; put the inner one behind a reference")]
    ContainsItself { name: String },
    #[error("builtins can only be declared in `core`")]
    BuiltinOutsideCore,
    #[error("a function without a body must be in a trait, or declared `#[native]`, `#[syscall]` or `#[intrinsic]`")]
    MissingBody,
    #[error("a `#[native]`, `#[syscall]` or `#[intrinsic]` function cannot have a body")]
    UnexpectedBody,
    #[error("a `#[native]` or `#[syscall]` function must be a free function without generic or comptime parameters")]
    ForeignNotFree,
    #[error("`#[native]` and `#[syscall]` functions are declared only in `core` and in libraries' packages")]
    ForeignOutsideLibrary,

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

    // Bodies: types.
    #[error("expected `{expected}`, found `{found}`")]
    Mismatch { expected: String, found: String },
    #[error("cannot infer a type here; add a type annotation")]
    TypeAnnotationsNeeded,
    /// A bare name in `.{ ... }`, left to the literal's type because it
    /// may be a union variant, that turned out to be a tuple element.
    #[error("cannot find `{name}` in this scope")]
    UnknownName { name: String },
    #[error("`{what}` is a type, which cannot be used as a value here")]
    TypeAsValue { what: String },
    #[error(
        "`{what}` gives a type, which exists only at compile time; use it in a type, a constant or a function that returns `type`"
    )]
    TypeAtRunTime { what: String },
    #[error("`{what}` is known only at run time, but this is computed at compile time")]
    RunTimeInComptime { what: String },
    #[error("`{ty}` has no size, so it cannot be held by value; put it behind a reference, as `&{ty}`")]
    Unsized { ty: String },
    #[error("`{ty}` holds `{part}` by value, which has no size; put it behind a reference")]
    HoldsUnsized { ty: String, part: String },
    #[error("`{ty}` has no size; `@sizeof` and `@alignof` take a type that can be held by value")]
    NoSize { ty: String },
    #[error("`bitcast` cannot turn `{from}` into `{to}`: they do not have the same scalars at the same offsets")]
    BitcastLayouts { from: String, to: String },
    #[error("an array cannot have {value} elements; its length must not be negative")]
    NegativeLength { value: i64 },
    #[error("integer literal `{value}` does not fit in `{ty}`")]
    LiteralOutOfRange { value: String, ty: String },
    #[error("this constant has no value; only a trait's constant may leave it to the impls")]
    ConstWithoutValue,
    #[error("the type of `{name}` depends on itself")]
    CyclicConstant { name: String },
    #[error("a constant with parameters needs a type, written `: T` before `=`")]
    ParamConstWithoutType,
    #[error("only a constant outside any impl or trait can take parameters")]
    ParamConstInMember,
    #[error("`{name}` takes {expected} argument(s); write them as `{name}(...)`")]
    ParamConstWithoutArgs { name: String, expected: usize },

    // Bodies: names, fields, and calls.
    #[error("`{name}` is private")]
    Private { name: String },
    #[error("no field `{name}` on `{ty}`")]
    NoField { name: String, ty: String },
    #[error("no associated item `{name}` on `{on}`")]
    NoAssocItem { name: String, on: String },
    #[error("no variant `{name}` in `{ty}`")]
    NoVariant { name: String, ty: String },
    #[error("no method `{name}` on `{ty}`")]
    NoMethod { name: String, ty: String },
    #[error("`{name}` on `{ty}` could be more than one method; call it through its trait or type")]
    AmbiguousMethod { name: String, ty: String },
    #[error("`{name}` on `{ty}` could be the constant of more than one trait; name one as `({ty} as Trait)::{name}`")]
    AmbiguousConst { name: String, ty: String },
    #[error("`{on}::{name}` could be the associated type of more than one impl; name one as `({on} as Trait)::{name}`")]
    AmbiguousAssoc { name: String, on: String },
    #[error("`{ty}` cannot be called")]
    NotCallable { ty: String },
    #[error("this call takes {expected} argument(s) but {found} were given")]
    WrongCallArgs { expected: usize, found: usize },
    #[error("`{name}` takes {expected} generic argument(s) but {found} were given")]
    WrongGenericCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("unknown builtin `@{name}`")]
    UnknownBuiltin { name: String },
    #[error("`{ty}` does not implement `{bound}`")]
    Unsatisfied { ty: String, bound: String },
    #[error("`{ty}` does not implement `{bound}`, which `{trait_name}` requires")]
    MissingSuperImpl {
        ty: String,
        bound: String,
        trait_name: String,
    },
    #[error("`{ty}` does not implement `{bound}`: {why}")]
    ObjectIncomplete { ty: String, bound: String, why: String },
    #[error("`{method}` cannot be called on a trait object: {reason}")]
    NotDynamic { method: String, reason: &'static str },

    // Bodies: literals of structs, unions, and arrays.
    #[error("missing field(s) {names}")]
    MissingFields { names: String },
    #[error("a union literal or pattern names exactly one field")]
    UnionNeedsOneField,
    #[error("named and positional fields cannot be mixed")]
    MixedFields,
    #[error("this needs {expected} positional field(s) but {found} were given")]
    WrongFieldCount { expected: usize, found: usize },

    // Bodies: operators, places, and casts.
    #[error("`{op}` cannot be applied to `{lhs}` and `{rhs}`")]
    NoBinaryOperator { op: String, lhs: String, rhs: String },
    #[error("`{op}` cannot be applied to `{ty}`")]
    NoUnaryOperator { op: String, ty: String },
    #[error("`{ty}` cannot be indexed by `{index}`")]
    NotIndexable { ty: String, index: String },
    #[error("a slice exists only behind a reference; write `&` or `&mut` in front")]
    SliceNotBorrowed,
    #[error("cannot assign to or borrow this expression as a place")]
    NotAPlace,
    #[error("a union field cannot be assigned or borrowed; assign a whole variant instead")]
    PayloadNotAPlace,
    #[error("cannot {what} an immutable place; declare it with `var`")]
    Immutable { what: &'static str },
    #[error("cannot cast `{from}` as `{to}`")]
    BadCast { from: String, to: String },
    #[error("{what} needs an `unsafe` block")]
    NeedsUnsafe { what: &'static str },

    // Bodies: control flow and patterns.
    #[error("only `loop` can break with a value")]
    BreakWithValue,
    #[error("`{what}` cannot leave a `defer`")]
    LeavesDefer { what: &'static str },
    #[error("`#[resource]` types are declared only in libraries' packages")]
    ResourceOutsideLibrary,
    #[error("the resource `{name}` cannot take parameters")]
    ResourceGeneric { name: String },
    #[error("the resource `{name}` cannot have fields: its state is its library's")]
    ResourceFields { name: String },
    #[error("`{name}` is a resource, which only its library makes")]
    ResourceLiteral { name: String },
    #[error("`{ty}` cannot be iterated by `for`")]
    NotIterable { ty: String },

    // Bodies: compile-time code.
    #[error("`is` can only be used in code that runs at compile time, such as `comptime if` or `where`")]
    IsAtRunTime,
    #[error("`{what}` is not a constraint; `is` tests a type against `type(...)`")]
    NotAConstraint { what: String },
    #[error("`comptime if` takes a `bool` condition, not `let`")]
    ComptimeIfLet,
    #[error(
        "this `comptime if` depends on generic parameters, so its type must come from context; add a type annotation"
    )]
    ComptimeIfNeedsType,
    #[error("a `comptime for` binds each item to one immutable name or `_`")]
    ComptimeForPattern,
    #[error("`comptime for` iterates arrays, slices and integer ranges, not `{ty}`")]
    ComptimeNotIterable { ty: String },
    #[error(
        "this field name depends on generic parameters, so it is not known here; use it inside a `comptime for` or `comptime if` that depends on them"
    )]
    GenericFieldName,
    #[error("`@typeof` can only be used inside a body")]
    TypeOfOutsideBody,
    #[error("`@{name}` takes {expected}")]
    SpecialArgs { name: &'static str, expected: &'static str },
    #[error("`@{name}` needs {expected}, not `{ty}`")]
    NoTag {
        name: &'static str,
        expected: &'static str,
        ty: String,
    },
    #[error("`match` does not cover `{missing}`")]
    NonExhaustive { missing: String },
    #[error("this pattern does not match `{missing}`; use `if let` or `match`")]
    RefutablePattern { missing: String },
    #[error(
        "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference"
    )]
    MovePayloadThroughRef,
    #[error("the start of a counted range is used twice, so its type must be `Copy`")]
    CountedRangeNotCopy,
}
