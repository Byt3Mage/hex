//! The errors about types, with their messages.

use thiserror::Error;

use super::traits::Unmet;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TypeErrorKind {
    // Names and expressions as types and values.
    #[error("`{what}` is not a type")]
    NotAType { what: String },
    #[error("`{what}` is not a value known at compile time")]
    NotAValue { what: String },
    #[error("`{what}` cannot be computed, since something that it needs has an error")]
    NeedsFailed { what: String },
    #[error("the code that computes a type sees no origins, so nothing can be said of them here")]
    ComputedOutlives,
    #[error("`{what}` has to run at compile time, which is not supported yet")]
    NotYet { what: String },
    #[error("{name} depends on itself")]
    Cycle { name: String },
    #[error("`{ty}` has no associated type `{name}`")]
    NoAssocType { ty: String, name: String },
    #[error("`{name}` is in several traits that `{ty}` implements; name one as `(T as Trait)::{name}`")]
    AmbiguousAssoc { ty: String, name: String },
    #[error("`{ty}` cannot be looked at for `{name}` here, since the header of an impl decides which impls there are")]
    AssocInHeader { ty: String, name: String },

    #[error("`{ty}` and `{other}` have the same type id; rename one of them")]
    SameId { ty: String, other: String },

    // Arguments.
    #[error("`{name}` takes {expected} arguments, and {found} are given")]
    ArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("`{name}` takes {expected} origins, and {found} are given; write all of them or none")]
    OriginCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("an origin is expected here")]
    WantedOrigin,
    #[error("no origin is expected here")]
    UnwantedOrigin,
    #[error(
        "a parameter cannot have the type `{ty}`: an argument is a type, an integer, a `bool`, a `char`, or a value of an all-void union"
    )]
    ParamOfType { ty: String },
    #[error("`{ty}` {bound}, which the parameter `{param}` of `{owner}` asks for")]
    BoundNotMet {
        ty: String,
        bound: Unmet,
        param: String,
        owner: String,
    },
    #[error("`{ty}` {bound}, so it has none of its associated types")]
    NotImplemented { ty: String, bound: Unmet },
    #[error("the `where` of `{owner}` does not hold: {fact}")]
    FactNotMet { owner: String, fact: String },
    #[error(
        "`{what}` tells the code nothing that it may rely on, so it is no part of a `where`; check it in a body, by \
         a `comptime if` with an `@error`"
    )]
    NotAFact { what: String },

    // Pattern types.
    #[error("`is` with values after it makes a type of an integer type or `char`, and `{ty}` is neither")]
    PatternBase { ty: String },
    #[error("no value is in this range")]
    EmptySet,
    #[error("the tag of a union, and a packed struct, is of a plain integer type, and not of `{ty}`")]
    PatternBacking { ty: String },

    // Values in types.
    #[error("`{value}` is not a value of `{ty}`")]
    NotAValueOf { value: String, ty: String },
    #[error("`{lhs} {op} {rhs}` has no result")]
    ValueFailed { op: &'static str, lhs: String, rhs: String },
    #[error("a vector has a power of two of lanes, from 1 to 64, and not {lanes}")]
    SimdLanes { lanes: i128 },
    #[error("`{ty}` cannot be the lane of a vector")]
    NotALane { ty: String },

    // Shapes of types.
    #[error("`{ty}` has no fixed size, so it can only be behind a reference or a raw pointer")]
    Unsized { ty: String },
    #[error("`{ty}` holds `{part}` by value, which has no fixed size")]
    HoldsUnsized { ty: String, part: String },
    #[error("`{ty}` needs the size of `{part}`, which may have none; ask for one with `type(Sized)`")]
    MayHoldUnsized { ty: String, part: String },
    #[error("`{ty}` has no field `{name}`")]
    NoField { name: String, ty: String },
    #[error("the field `{name}` is not visible everywhere this declaration is")]
    HiddenField { name: String },
    #[error("there is already a field or variant named `{name}`")]
    DuplicateField { name: String },
    #[error("`{name}` has the value {value}, which `{other}` has already")]
    DuplicateVariantValue { name: String, other: String, value: i128 },
    #[error("the type before the name must be an unsigned integer type, and `{ty}` is not one")]
    BackingNotUnsigned { ty: String },
    #[error("the tag of a union is an integer, and `{ty}` is not an integer type")]
    TagNotInteger { ty: String },
    #[error("`{ty}` is private, so its variant `{name}` cannot be used here")]
    PrivateVariant { ty: String, name: String },
    #[error(
        "a field of a packed struct is an integer, a `bool`, a declared all-void union, or a packed struct, and `{ty}` is none"
    )]
    PackedField { ty: String },
    #[error("`{ty}` has a `drop`, which borrows its value, and a field of a packed struct cannot be borrowed")]
    PackedDrop { ty: String },
    #[error("the fields take {found} bits, and `{ty}` has {expected}")]
    PackedWidth { ty: String, expected: u32, found: u32 },
    #[error("`repr` is for a struct that is not packed, and for a union with no payloads")]
    ReprHere,
    #[error("`repr` takes `C` and `align(N)`, each at most once")]
    ReprArgument,
    #[error("an alignment is a power of two, and `{align}` is not one")]
    AlignNotAPower { align: String },
    #[error("`{ty}` is aligned to {natural} bytes by what it holds, which `align({align})` cannot lower")]
    AlignTooSmall { ty: String, align: u64, natural: u64 },
    #[error("`{name}` holds itself by value, so it has no finite size: {path}")]
    InfiniteSize { name: String, path: String },
    #[error("`some(...)` is only allowed in the result of a function that has a body")]
    OpaqueHere,

    #[error("`core` has no `{name}`")]
    NotInCore { name: String },

    // The boundary to other languages.
    #[error("`*own {ty}` cannot be dropped, since only foreign code knows what a `{ty}` is")]
    OwnedForeign { ty: String },
    #[error("`{abi}` is not a calling convention: there is only `C`")]
    UnknownAbi { abi: String },
    #[error("`{ty}` cannot cross to foreign code")]
    NotFfiSafe { ty: String },
    #[error("a function of an `extern` block has no parameters known at compile time but origins")]
    GenericForeign,

    // Origins.
    #[error("this needs an origin, as in `&'a T`")]
    OriginNeeded,
    #[error("`{name}` gives `{ty}`, where a reference names no origin: its code has to write one, as in `&'a T`")]
    NoOriginGiven { ty: String, name: String },
    #[error("this gives `{ty}`, where a reference names no origin: its code has to write one, as in `&'a T`")]
    NoOriginComputed { ty: String },
    #[error("the origin of the result must be written: {carriers} parameters have one it could be from")]
    OriginNotElided { carriers: usize },
    #[error("the type of this parameter depends on its own origin")]
    OriginCycle,
    #[error("`{name}` names no origin, since that parameter borrows from nothing")]
    NoOriginIn { name: String },
    #[error("`{name}` is not a reference, so it borrows from no field")]
    NotAReference { name: String },
    #[error("`{name}` is not named after a parameter, so it has no fields")]
    OriginPath { name: String },

    // Field lists.
    #[error("a field list is only for a reference to a declared struct, and this is a `{ty}`")]
    FieldListOf { ty: String },
    #[error("a method of a trait, or of an impl of one, takes no field lists")]
    FieldListInTrait,

    // Bounds and constraints.
    #[error("`{what}` is not a trait")]
    NotATrait { what: String },
    #[error("`{what}` is not a constraint such as `type(Copy)`")]
    NotAConstraint { what: String },
    #[error("a function type stands for a call trait here, whose calls are safe, so it takes no `unsafe` or `extern`")]
    QualifiedCallTrait,
    #[error("`{name}` is fixed as `{first}` and as `{second}`")]
    FixedTwice {
        name: String,
        first: String,
        second: String,
    },
    #[error("an argument goes before the constants a trait reference fixes")]
    PositionalAfterFixed,
    #[error("`{trait_name}` has no constant `{name}`")]
    NoConstInTrait { name: String, trait_name: String },
    #[error("only an associated type gets a bound in a `where`; give `{what}` its bound where it is declared")]
    FactSubject { what: String },

    // Constants and statics.
    #[error("`{ty}` {bound}, which `{name}` is declared with")]
    ValueBound { ty: String, bound: Unmet, name: String },
    #[error("`{ty}` cannot be told to implement `{bound}`")]
    BoundUnknown { ty: String, bound: String },
    #[error("a value of the type `{ty}` takes more bytes than an `isize` can count")]
    TooLarge { ty: String },
    #[error("a static is there while the program runs, and a value of the type `{ty}` exists only at compile time")]
    StaticComptime { ty: String },
    #[error(
        "`config` goes on a constant whose type is written and is an integer, a float, `bool`, `char`, `&str`, or a union without values"
    )]
    NotSettable,
    #[error("a static is shared by every thread, and `{ty}` is not `Sync`")]
    StaticNotSync { ty: String },

    // Impls.
    #[error("an impl is for a type constructor applied to different parameters of the impl, and `{ty}` is not that")]
    ImplHead { ty: String },
    #[error("an impl holds for every origin, so its header cannot name `'static` or a place")]
    ImplOrigin,
    #[error(
        "nothing gives `{name}` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with"
    )]
    UnusedImplParam { name: String },
    #[error(
        "`{user}` depends on this package, so this impl must be in the package that declares `{trait_name}`, the type, or a type given to the trait that holds every parameter of the impl"
    )]
    Orphan { trait_name: String, user: String },
    #[error("only the package that declares a type implements `{trait_name}` for it")]
    NotTheOwner { trait_name: String },
    #[error("functions can only be added to a type in the package that declares it")]
    InherentOrphan,
    #[error("only the compiler implements `{trait_name}`")]
    CompilerOnly { trait_name: String },
    #[error("the compiler already implements `{trait_name}` for `{ty}`")]
    CompilerImpl { trait_name: String, ty: String },
    #[error("this conflicts with another impl of `{trait_name}` for `{ty}`")]
    Overlap { trait_name: String, ty: String },
    #[error("`{trait_name}` is an unsafe trait, so this must be an `unsafe impl`")]
    NeedsUnsafe { trait_name: String },
    #[error("this impl promises nothing, so it takes no `unsafe`")]
    NoUnsafe,
    #[error("another impl for this type already has `{name}`")]
    InherentDuplicate { name: String },
    #[error("`{trait_name}` also requires `{names}`")]
    MissingItems { trait_name: String, names: String },
    #[error("`{trait_name}` has no {what} `{name}`")]
    NotInTrait {
        trait_name: String,
        what: &'static str,
        name: String,
    },
    #[error("`{ty}` must also implement `{needed}`, which `{trait_name}` requires")]
    MissingSuper {
        ty: String,
        needed: String,
        trait_name: String,
    },
    #[error("`{name}` differs from the one in `{trait_name}`: {how}")]
    MethodDiffers {
        name: String,
        trait_name: String,
        how: String,
    },
    #[error(
        "`{ty}` cannot be `Bits`: every pattern of its bytes must be a value, for all the arguments the impl allows, with no padding and no `Drop`"
    )]
    NotBits { ty: String },
    #[error("`{ty}` cannot be `Copy`: {why}")]
    NotCopy { ty: String, why: String },
    #[error("`Drop` cannot be implemented here: {why}")]
    BadDrop { why: String },
}
