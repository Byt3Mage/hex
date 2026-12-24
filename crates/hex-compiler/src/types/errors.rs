//! The errors about types, with their messages.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TypeErrorKind {
    // Names and expressions as types and values.
    #[error("`{what}` is not a type")]
    NotAType { what: String },
    #[error("`{what}` is not a value known at compile time")]
    NotAValue { what: String },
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
    #[error("`{ty}` does not implement `{bound}`, which the parameter `{param}` of `{owner}` asks for")]
    BoundNotMet {
        ty: String,
        bound: String,
        param: String,
        owner: String,
    },
    #[error("the `where` of `{owner}` does not hold: {fact}")]
    FactNotMet { owner: String, fact: String },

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
    #[error("a view of some fields can only be behind a reference")]
    ViewByValue,
    #[error("a view shows fields of a struct, and `{ty}` is not one")]
    ViewOfNoStruct { ty: String },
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
    #[error("a packed struct is `Copy`, so it cannot be `linear`")]
    PackedLinear,
    #[error("`{name}` holds itself by value, so it has no finite size: {path}")]
    InfiniteSize { name: String, path: String },
    #[error("`some(...)` is only allowed in the result of a function that has a body")]
    OpaqueHere,

    // Origins.
    #[error("this needs an origin, as in `&'a T`")]
    OriginNeeded,
    #[error("the origin of the result must be written: {carriers} parameters have one it could be from")]
    OriginNotElided { carriers: usize },
    #[error("the type of this parameter depends on its own origin")]
    OriginCycle,
    #[error("`{name}` borrows from nothing, so it names no origin")]
    NoOriginIn { name: String },
    #[error("`{name}` is not a reference, so `*{name}` is not a place")]
    NotAReference { name: String },

    // Bounds and constraints.
    #[error("`{what}` is not a trait")]
    NotATrait { what: String },
    #[error("`{what}` is not a constraint such as `type(Copy)`")]
    NotAConstraint { what: String },
    #[error("`?Discard` and origins are only allowed in the bound of a declaration")]
    DeclaredBoundOnly,
    #[error("an argument goes before the constants a trait reference fixes")]
    PositionalAfterFixed,
    #[error("`{trait_name}` has no constant `{name}`")]
    NoConstInTrait { name: String, trait_name: String },
    #[error("only an associated type gets a bound in a `where`; give `{what}` its bound where it is declared")]
    FactSubject { what: String },

    // Constants and statics.
    #[error("`{ty}` does not implement `{bound}`, which `{name}` is declared with")]
    ValueBound { ty: String, bound: String, name: String },
    #[error("a static is shared by every thread, and `{ty}` is not `Sync`")]
    StaticNotSync { ty: String },
    #[error("a constant cannot have the linear type `{ty}`")]
    LinearConst { ty: String },

    // Kinds of type.
    #[error("`{name}` holds `{ty}`, which cannot be discarded; implement `Drop` for `{name}` or declare it `linear`")]
    NotDiscarded { name: String, ty: String },

    // Impls.
    #[error("an impl is for a type constructor applied to different parameters of the impl, and `{ty}` is not that")]
    ImplHead { ty: String },
    #[error("an impl holds for every origin, so its header cannot name `'static` or a place")]
    ImplOrigin,
    #[error("the `where` of an impl cannot mention origins")]
    ImplWhereOrigin,
    #[error("nothing gives `{name}` a value: it must be a parameter of the type, or a whole argument of the trait")]
    UnusedImplParam { name: String },
    #[error("this impl must be in the package that declares `{trait_name}` or the type")]
    Orphan { trait_name: String },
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
    #[error("`{trait_name}` has no `derive` block, so it is implemented by an `impl`")]
    NoDerive { trait_name: String },
    #[error("a trait with parameters cannot be derived, since `#[derive]` gives no arguments")]
    DeriveOfParams,
    #[error("an unsafe trait cannot be derived: an impl of it is a promise, written `unsafe impl`")]
    DeriveOfUnsafe,
    #[error("`{ty}` cannot be `Copy`: {why}")]
    NotCopy { ty: String, why: String },
    #[error("`Drop` cannot be implemented here: {why}")]
    BadDrop { why: String },
}
