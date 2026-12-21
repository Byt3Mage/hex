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
    #[error("`{what}` is a local, whose value is not known at compile time")]
    LocalInType { what: String },
    #[error(
        "`where P: K` states the type of an associated type of a parameter, as `I::Item`; a parameter's own type is written where it is declared"
    )]
    FactNotAssoc,
    #[error("this length or argument overflows a 64-bit integer")]
    ValueOverflow,
    #[error("no associated type `{name}` on `{on}`")]
    UnknownAssoc { name: String, on: String },
    #[error("`{what}` has no value here: `{computed}` {reason}")]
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
        "`{name}` uses itself with ever larger types from here: its types nest more than {limit} levels deeper than at this use, past hex's limit"
    )]
    EndlessInstances { name: String, limit: usize },
    #[error(
        "`{name}` uses itself with ever larger arguments from here: it is nested in itself more than {limit} times, past hex's limit"
    )]
    EndlessInstanceChain { name: String, limit: usize },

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
    #[error("a function without a body must be in a trait, or declared `#[native]`, `#[syscall]`, or `#[intrinsic]`")]
    MissingBody,
    #[error("a `#[native]`, `#[syscall]`, or `#[intrinsic]` function cannot have a body")]
    UnexpectedBody,
    #[error("a `#[native]` or `#[syscall]` function must be a free function without generic or comptime parameters")]
    ForeignNotFree,
    #[error("`#[native]` and `#[syscall]` functions are declared only in `core` and in libraries' packages")]
    ForeignOutsideLibrary,

    // Declarations.
    /// A name given twice where one namespace holds both (spec 4.0.1): a
    /// field, a variant or a generic parameter, or a field of a literal.
    #[error("`{name}` is declared more than once")]
    Duplicate { name: String },
    #[error("enum variant value {value} is used more than once")]
    DuplicateVariantValue { value: i128 },
    #[error("an enum's backing type must be an integer type")]
    BadEnumBacking,
    #[error("the type of an impl must be a type constructor applied to distinct parameters of the impl")]
    ImplHeadNotSimple,
    #[error("the impl parameter `{name}` must appear in the impl's type or be a whole argument of its trait")]
    ImplParamUnplaced { name: String },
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
    /// `Mismatch` with the kind of type expected described in words.
    #[error("expected {expected}, found `{found}`")]
    MismatchKind { expected: &'static str, found: String },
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
    #[error(
        "`{what}` is a type computed from generic parameters, known only for each instance; write it inside a `comptime if`, `comptime for` or `comptime match` over them"
    )]
    GenericComputedType { what: String },
    #[error(
        "a value of `{ty}` exists only at compile time, so run-time code cannot hold one; read the parts it needs inside `comptime` code"
    )]
    ComptimeOnlyAtRunTime { ty: String },
    #[error("`{what}` is known only at run time, but this is computed at compile time")]
    RunTimeInComptime { what: String },
    #[error("`{ty}` has no size, so it cannot be held by value; put it behind a reference, as `&{ty}`")]
    Unsized { ty: String },
    #[error("`{ty}` holds `{part}` by value, which has no size; put it behind a reference")]
    HoldsUnsized { ty: String, part: String },
    #[error("`{ty}` has no size; `@sizeof`, `@alignof` and `@layout` take a type that can be held by value")]
    NoSize { ty: String },
    /// Past `layout::MAX_SIZE`, which is 2^63 - 1.
    #[error("a value of `{ty}` takes more than 2^63 - 1 bytes, past hex's limit")]
    TooLarge { ty: String },
    #[error("`bitcast` cannot turn `{from}` into `{to}`: they do not have the same scalars at the same offsets")]
    BitcastLayouts { from: String, to: String },
    #[error("an array cannot have {value} elements; its length must be a non-negative `int`")]
    NegativeLength { value: i128 },
    #[error("{kind} literal `{value}` does not fit in `{ty}`")]
    LiteralOutOfRange {
        kind: &'static str,
        value: String,
        ty: String,
    },
    #[error("this constant has no value; only a trait's constant may leave it to the impls")]
    ConstWithoutValue,
    #[error("this constant has neither a type nor a value, so nothing gives it a type")]
    ConstWithoutType,
    #[error("`{value}` is not a value of `{ty}`")]
    NotAValueOf { value: String, ty: String },
    #[error("{what} depends on itself")]
    DependsOnItself { what: String },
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
    #[error(
        "this `comptime for` would make {count} more copies of its body, past the limit of {limit} copies in one body"
    )]
    UnrollLimit { count: u128, limit: u64 },
    #[error("no method `{name}` on `{ty}`")]
    NoMethod { name: String, ty: String },
    #[error("`{name}` takes its first parameter at compile time, so it cannot be called as a method")]
    ComptimeReceiver { name: String },
    #[error(
        "`{name}` has comptime parameters, whose arguments only a call can supply, so it cannot be used as a value"
    )]
    ComptimeFnValue { name: String },
    #[error(
        "`{trait_name}` for `{ty}` could convert `{ty}` into itself, which every type already does through the built-in `From`; implement it for each source type instead"
    )]
    FromItself { trait_name: String, ty: String },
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
    #[error(
        "no variable `{name}` for the shorthand field `{name}`; only a `void` field may be written without a value"
    )]
    ShorthandWithoutVariable { name: String },
    #[error(
        "expected another closure: each closure has a type of its own, even with one signature `{ty}`; use `fn(...)` for closures without captures, or `&any(fn(...))`"
    )]
    OtherClosure { ty: String },
    #[error("cannot {what} a constant: its value is immutable static data")]
    StaticImmutable { what: &'static str },
    #[error("cannot {what} a value a closure captures: it is an immutable copy; capture a `&mut` to change the local")]
    CapturedImmutable { what: &'static str },
    #[error("a range pattern's bounds are literals or constants")]
    RangeBoundNotConstant,
    #[error("a union pattern matches one variant and takes no `..`")]
    UnionPatternRest,
    #[error("cannot {what} an immutable place; declare it with `var`")]
    Immutable { what: &'static str },
    #[error("cannot {what} a place reached through a shared reference `&`; it needs a `&mut`")]
    ThroughShared { what: &'static str },
    #[error("cannot cast `{from}` as `{to}`")]
    BadCast { from: String, to: String },
    #[error("{what} needs an `unsafe` block")]
    NeedsUnsafe { what: &'static str },

    // Bodies: control flow and patterns.
    #[error("only `loop` can break with a value")]
    BreakWithValue,
    #[error("`{what}` cannot leave a `defer`")]
    LeavesDefer { what: &'static str },
    #[error("`{what}` is used outside a function, so there is no function for it to leave")]
    LeavesNoFunction { what: &'static str },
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
    #[error("a `comptime match` binds what it matches to immutable names")]
    ComptimeMatchVar,
    #[error("`comptime for` iterates arrays, slices and integer ranges, not `{ty}`")]
    ComptimeNotIterable { ty: String },
    #[error("the `Field` `{name}` belongs to `{owner}`, not `{ty}`")]
    FieldOfOtherType { name: String, owner: String, ty: String },
    #[error(
        "this `Field` was changed after it was taken from a description of `{ty}`, so it no longer names a field there; make one with `Field::def` to name a field by name"
    )]
    ChangedField { name: String, ty: String },
    #[error("this `Field` gives `{name}` the type `{given}`, but that field is `{found}`")]
    FieldTypeMismatch { name: String, given: String, found: String },
    #[error("`@construct` needs every field of a struct once, but `{missing}` is not listed")]
    ConstructMissing { missing: String },
    #[error("`@construct` lists {fields} fields but is given {values} values")]
    ConstructValues { fields: usize, values: usize },
    #[error("`@construct` takes its values as a tuple, not `{found}`")]
    ConstructNotTuple { found: String },
    #[error("`{ty}` does not implement `Attribute`, so its values cannot be user attributes")]
    AttrNotAttribute { ty: String },
    #[error("a user attribute cannot hold a `&mut`, and a `{ty}` does")]
    AttrMutable { ty: String },
    #[error(
        "this attribute names generic parameters; only one on a struct or union, or on its fields, may, and it is computed for each instance"
    )]
    AttrGeneric,
    #[error("`...` spreads a tuple only into a call's arguments or a literal's positional fields")]
    SpreadHere,
    #[error("`...` spreads a tuple, not `{found}`")]
    SpreadNotTuple { found: String },
    #[error("an element of a spread cannot be a comptime argument; write the argument itself")]
    SpreadToComptime,
    #[error(
        "`{what}` has a type computed from generic parameters, known only for each instance; spread it, or write it inside a `comptime if`, `comptime for` or `comptime match` over them"
    )]
    TupleSliceGeneric { what: String },
    #[error("`{start}..{end}` is not a range of this tuple's {len} elements")]
    TupleSliceBounds { start: i128, end: i128, len: usize },
    #[error("`@decls` lists the declarations of a module, a named type or a constraint with one trait, not `{what}`")]
    DeclsOf { what: String },
    #[error("the `Decl` `{name}` was listed from `{from}`, not `{of}`")]
    DeclOfOther { name: String, from: String, of: String },
    #[error(
        "this `Decl` was changed after it was listed from `{from}`, so it no longer names its item; find the `Decl` named `{name}` in `@decls` instead"
    )]
    ChangedDecl { name: String, from: String },
    /// `@error(msg)`: the message as the program wrote it.
    #[error("{message}")]
    UserError { message: String },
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
    #[error("this pattern does not match `{missing}`; use {instead}")]
    RefutablePattern { missing: String, instead: &'static str },
    #[error(
        "the `else` of a `let ... else` must leave, by `return`, `break`, `continue`, or a trap, but its type is `{found}`"
    )]
    LetElseFallsThrough { found: String },
    #[error(
        "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference"
    )]
    MovePayloadThroughRef,
    #[error("the start of a counted range is used twice, so its type must be `Copy`")]
    CountedRangeNotCopy,
}
