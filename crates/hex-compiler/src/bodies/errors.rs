//! The errors and warnings in bodies, with their messages.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BodyErrorKind {
    // Types.
    #[error("expected `{expected}`, and this is `{found}`")]
    Mismatch { expected: String, found: String },
    #[error(
        "expected `{expected}`, and this is `{found}`, the type that its literal gave `{name}`; declare it as `{name}: {ty} = .{{ … }}`"
    )]
    LiteralType {
        name: String,
        ty: String,
        expected: String,
        found: String,
    },
    #[error("this does not become a `{to}`: its variant `{name}` holds a `{found}`, and not a `{expected}`")]
    WidenPayload {
        name: String,
        to: String,
        expected: String,
        found: String,
    },
    #[error("cannot infer a type here; write it")]
    CannotInfer,
    #[error("the type of this must be known here; write it where the value is declared")]
    TypeNeeded,
    #[error("`{ty}` does not implement `{bound}`")]
    NotImplemented { ty: String, bound: String },
    #[error("which impl of `{bound}` for `{ty}` is meant cannot be told; write the types")]
    AmbiguousImpl { ty: String, bound: String },
    #[error("`{what}` is not supported yet")]
    NotYet { what: String },
    #[error("`{what}` cannot be computed, since something that it needs has an error")]
    NeedsFailed { what: String },
    #[error("`core` has no `{name}`, which this needs")]
    MissingCore { name: String },
    #[error("cannot read the file `{path}`, whose path is relative to this source file")]
    NoFile { path: String },
    #[error("`{ty}` has no fixed size, so it cannot be a value; borrow it")]
    UnsizedValue { ty: String },
    #[error("a value of `{part}` is held here, and it may have no fixed size; ask for one with `type(Sized)`")]
    MaybeUnsized { part: String },
    #[error("`{owner}` needs the size of its `{param}`, and `{ty}` has none")]
    ArgUnsized { owner: String, param: String, ty: String },
    #[error("{what}")]
    Misplaced { what: String },
    #[error("the sizes `{left}` and `{right}` are not equal")]
    ValuesDiffer { left: String, right: String },

    // Names and literals.
    #[error("`{name}` is not a value")]
    NotAValue { name: String },
    #[error(
        "`{name}` is not a type, so `!` makes no result type here; to take the value of an optional or a result, write `x catch @panic(\"why\")`"
    )]
    NotAResult { name: String },
    #[error(
        "this attribute depends on a parameter; only those of a struct or a union, and of its fields, are computed for each set of arguments"
    )]
    AttributeDepends,
    #[error(
        "an attribute is static data that nothing drops or changes, and a `{ty}` may have a `Drop` impl or an `UnsafeCell` in it"
    )]
    AttributeStatic { ty: String },
    #[error("`[{elem}; {len}]` is a type; an array of `{len}` copies is `[{elem} ** {len}]`")]
    ArrayTypeValue { elem: String, len: String },
    #[error(
        "`[x ** N]` copies `x`, and `{ty}` does not implement `Copy`{}",
        if *has_default { "; where the type of the array is expected, `.{ ... }` gives each element its default" } else { "" }
    )]
    RepeatCopies { ty: String, has_default: bool },
    #[error(
        "an index is an integer, or a range that is written in the brackets, and this is `{found}`{}",
        if *is_range { "; `.slice(r)` takes a range `r` that is a value" } else { "" }
    )]
    NotAnIndex { found: String, is_range: bool },
    #[error("`{value}` does not fit `{ty}`")]
    LiteralRange { value: String, ty: String },
    #[error("`{ty}` has no variant `{name}`")]
    NoVariant { ty: String, name: String },
    #[error("`.{name}` needs a union as the expected type")]
    VariantNeedsType { name: String },
    #[error("`{ty}` cannot be written as a literal with fields")]
    NotAStruct { ty: String },
    #[error("`{ty}` has no field `{name}`")]
    NoField { ty: String, name: String },
    #[error("the field `{name}` of `{ty}` is private")]
    PrivateField { ty: String, name: String },
    #[error("`...` takes fields of the type that is expected, and nothing here says which type that is")]
    RestNeedsType,
    #[error("this has no name, and other fields of the literal have one")]
    FieldUnnamed,
    #[error("the field `{name}` is given twice")]
    FieldTwice { name: String },
    #[error("missing in this `{ty}`: `{names}`")]
    MissingFields { ty: String, names: String },
    #[error("`{ty}` has {expected} elements, and {found} are given")]
    TupleLength { ty: String, expected: usize, found: usize },
    #[error("a union literal names exactly one variant")]
    OneVariant,
    #[error("`{ty}` is private, so its variant `{name}` cannot be used here")]
    PrivateVariant { ty: String, name: String },
    #[error("the variant `{name}` holds a `{ty}`, so it is written `.{{ {name}: value }}`")]
    PayloadNeeded { name: String, ty: String },
    #[error("a vector of {expected} lanes, and {found} values are given")]
    LaneCount { expected: String, found: usize },
    #[error("`...` needs a tuple, and this is `{ty}`")]
    SpreadNeedsTuple { ty: String },
    #[error("`...` gives the fields that a literal of a struct with named fields leaves out, and this is `{ty}`")]
    RestNeedsStruct { ty: String },
    #[error("`...` with a value comes last in the literal, once")]
    RestNotLast,
    #[error("`{ty}` has {expected} elements, and {found} are given")]
    ArrayLength { ty: String, expected: String, found: usize },

    // Operators.
    /// An error of a comparison with `.name`, for a value that `@tag` could look at.
    #[error("{error}; `@tag(x) {op} .{name}` compares only the variant")]
    ComparedVariant {
        error: Box<BodyErrorKind>,
        op: &'static str,
        name: String,
    },
    #[error("there is no `{op}` for `{lhs}` and `{rhs}`")]
    NoOperator { op: &'static str, lhs: String, rhs: String },
    #[error("the amount of `<<|` has an unsigned type, and this is `{ty}`")]
    SignedAmount { ty: String },
    #[error("there is no `{op}` for `{ty}`")]
    NoUnary { op: &'static str, ty: String },
    #[error("`{from}` cannot be converted to `{to}` with `as`")]
    BadCast { from: String, to: String },
    #[error(
        "`as` cannot convert `{from}` to `{to}`, since they are not both known here; `core::num::cast` converts any two integers"
    )]
    GenericCast { from: String, to: String },
    #[error(
        "`+=` and its like store what the operator gives: here `{op}` gives a `{result}`, and the place holds a `{ty}`"
    )]
    CompoundResult {
        op: &'static str,
        ty: String,
        result: String,
    },
    #[error("this needs a `?T` or a `T!E`, and is `{ty}`")]
    NotAnOutcome { ty: String },
    #[error("`?.` needs a `?T`, and this is `{ty}`")]
    NotOptional { ty: String },
    #[error("`{ty}` cannot be dereferenced")]
    NotAPointer { ty: String },
    #[error("`{ty}` cannot be indexed")]
    NotIndexable { ty: String },
    #[error("the bounds must be numbers from 0 to {len}, in order")]
    TupleBounds { len: usize },
    #[error(
        "`{name}` has its value only when the code runs, and this is computed before; one declared by `comptime \
         {name} := ...` is known then"
    )]
    RunTimeName { name: String },
    #[error(
        "`{name}` has its value only when the code runs, and this is computed before; a parameter written \
         `comptime {name}` is known then"
    )]
    RunTimeParam { name: String },
    #[error("a `comptime if` has one condition, a `bool`, and binds nothing; `comptime match` takes a value apart")]
    ComptimeCondition,
    #[error(
        "this gives a `{found}` here, and may give another type for other arguments, so its type must be known from \
         around it; write the type where the value goes"
    )]
    VaryingType { found: String },
    #[error(
        "this may give another type for other arguments, so its type must be known from around it; put it in a local \
         that has a type"
    )]
    VaryingOperand,
    #[error("a name in a `comptime match` stands for a value computed at compile time, so it cannot be `mut`")]
    ComptimeMut,
    #[error("a `comptime for` gives each item one name, which is not `mut`, or `_`")]
    ComptimeForName,
    #[error("a `comptime for` goes through an array, a slice, or a range of integers, and this is `{ty}`")]
    NoItems { ty: String },
    #[error(
        "with this, one body has more than {most} copies of what a `comptime for` or a `comptime` pattern writes out"
    )]
    TooManyCopies { most: usize },
    #[error("a value of the type `{ty}` exists only at compile time{hint}")]
    OnlyComptime { ty: String, hint: &'static str },
    #[error(
        "this type depends on the parameters of the declaration it is in, so it has to be a call of a function, or a \
         name that `comptime` declares, as in `comptime U := ...;`"
    )]
    TypeDepends,
    #[error("no origin is known at compile time, so nothing can ask for one")]
    OriginAsked,
    #[error("{text}")]
    Written { text: String },
    #[error(
        "this message depends on a parameter of the declaration it is in, and the call is reached for every one; \
         put it in a `comptime if`"
    )]
    ErrorDepends,
    #[error(
        "`{what}` depends on the parameters of the declaration it is in, so here it has to be a call of a function, \
         or a name that `comptime` declares, as in `comptime n := {what};`"
    )]
    ValueDepends { what: String },
    #[error("`{param}` needs `Reflect` among its bounds, since this depends on what `{param}` is")]
    NeedsReflect { param: String },
    #[error("`{ty}` does not tell what it hides; that needs `Reflect` among its traits, as in `any(Reflect)`")]
    ObjectHides { ty: String },
    #[error("types are compared only in code that runs at compile time")]
    TypeAtRunTime,
    #[error("a counted range needs a start; write `..n`")]
    CountWithoutStart,

    // Places.
    #[error("this is not a place, so it cannot be assigned")]
    NotAPlace,
    #[error(
        "this does not say whether the variant changes: write `= .{{ {name}: value }}` for the whole union to change it, or match `&mut {place}` to write the payload of the active one"
    )]
    AssignVariant { name: String, place: String },
    #[error("`{name}` is not declared `mut`")]
    NotMutable { name: String },
    #[error("this is behind a `&`, so it cannot be changed")]
    BehindShared,
    #[error("`{ty}` does not implement `{needs}`, so what it gives cannot be changed")]
    OnlyShared { ty: String, needs: &'static str },
    #[error("{what} cannot be changed")]
    Constant { what: &'static str },
    #[error("{what} is not a place of its own, so it cannot be borrowed")]
    PartBorrow { what: &'static str },

    // Calls.
    #[error("this takes {expected} arguments, and {found} are given")]
    ArgCount { expected: usize, found: usize },
    #[error("`{name}` takes {expected} explicit arguments, and {found} are given")]
    InferredCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error("`{name}` takes {expected} arguments, and {found} are given")]
    TypeArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    #[error(
        "the type of this depends on an argument of `{name}` that has its value only when the code runs, and it has to \
         be known before; one that `comptime` declares is"
    )]
    LaterArgType { name: String },
    #[error("a type is needed here, and `{what}` is a value of `{ty}`")]
    NoTypeValue { what: String, ty: String },
    #[error("`{ty}` cannot be called")]
    NotCallable { ty: String },
    #[error("this takes at least {least} arguments, and {found} are given")]
    TooFewArgs { least: usize, found: usize },
    #[error("a variadic function takes numbers, `bool`, and pointers that C has for its `...`, and this is `{ty}`")]
    VariadicArg { ty: String },
    #[error("an element of a tuple is known only at run time, so it cannot be a comptime argument")]
    SpreadComptime,
    #[error("`{ty}` has no method `{name}`{hint}")]
    NoMethod { ty: String, name: String, hint: String },
    #[error("`{name}` takes no first argument at run time, so it is not called with `.`")]
    NoReceiver { name: String },
    #[error("`{name}` is private")]
    PrivateMethod { name: String },
    #[error("several traits give `{ty}` a method `{name}`: `{traits}`")]
    AmbiguousMethod { ty: String, name: String, traits: String },
    #[error("`{ty}` has no associated item `{name}`")]
    NoAssocItem { ty: String, name: String },
    #[error("`{name}` cannot be called on a trait object: {why}")]
    NotDynamic { name: String, why: &'static str },
    #[error("`@{name}` needs a union with a tag, and this is `{ty}`{hint}")]
    NoTag {
        name: String,
        ty: String,
        hint: &'static str,
    },
    #[error("this names no field: it takes a `Field`, a `&str`, or the tag of a union, and is `{ty}`")]
    NoFieldName { ty: String },
    #[error("the `Field` `{name}` belongs to `{owner}`, and not to `{ty}`")]
    FieldOwner { name: String, owner: String, ty: String },
    #[error("this `Field` was changed after it was taken from a description of `{owner}`")]
    FieldChanged { owner: String },
    #[error(
        "`@decls` lists what a module, a declared type, or a `type(...)` of one trait declares, and this is {what}"
    )]
    NoDecls { what: String },
    #[error("the `Decl` `{name}` was not listed from `{of}`")]
    DeclOwner { name: String, of: String },
    #[error("this `Decl` was changed after it was listed from `{of}`")]
    DeclChanged { of: String },
    #[error("`{name}` takes arguments, so it is no value without them")]
    NeedsArgs { name: String },
    #[error("this `Field` gives `{name}` the type `{given}`, and that field is a `{ty}`")]
    FieldType { name: String, given: String, ty: String },
    #[error(
        "a field of a packed struct is not a place of its own, so nothing refers to it; match the struct itself, as `*p`"
    )]
    PackedByRef,
    #[error(
        "`bitcast` is between types of one size, and `{from}` has {} bytes and `{to}` has {}", sizes.0, sizes.1
    )]
    BitcastSize {
        from: String,
        to: String,
        sizes: (u64, u64),
    },
    #[error(
        "the size of `{ty}` is not known here, so nothing tells that `bitcast` keeps every byte; a `comptime if` on it \
         fills in what it depends on"
    )]
    BitcastOpen { ty: String },
    #[error("the `{name}` of `{ty}` is not `{wanted}`, which is asked for here")]
    FixedValue { ty: String, name: String, wanted: String },
    #[error("nothing tells here whether the `{name}` of `{ty}` is `{wanted}`, which is asked for")]
    FixedUnknown { ty: String, name: String, wanted: String },
    #[error("a field of a packed struct starts at a bit, so it has no offset in bytes")]
    PackedOffset,
    #[error("this needs a tuple of the values, and is `{ty}`")]
    ValuesNeedTuple { ty: String },
    #[error("{fields} fields are named, and {values} values are given")]
    ConstructCount { fields: usize, values: usize },
    #[error("`@destruct` takes a struct, a tuple, or a union that is not raw or open, and this is `{ty}`")]
    NoParts { ty: String },
    #[error("only the compiler calls `drop`; `discard(x)` drops a value early")]
    DropCall,
    #[error("a function with comptime parameters can only be called")]
    ComptimeFnValue,
    #[error("a builtin can only be called")]
    BuiltinValue,
    #[error("a variadic function can only be called")]
    VariadicValue,
    #[error("each thread has its own `{name}`, which only `{name}.with(|v| ...)` reaches")]
    ThreadLocal { name: String },
    #[error("only a closure with no captures is a function value")]
    CapturesInFn,

    #[error("a naked function is an `extern \"C\"` function with no parameters known at compile time")]
    NakedSignature,
    #[error("the body of a naked function is one `unsafe` block with one assembly block in it, which binds nothing")]
    NakedBody,

    // Unsafe code.
    #[error("{what} needs an `unsafe` block")]
    NeedsUnsafe { what: &'static str },
    #[error(
        "`{name}` is for processors with {features}, which this function is not marked with: ask `std::cpu::has`, and call it in an `unsafe` block"
    )]
    NeedsFeatures { name: String, features: String },

    // Control flow.
    #[error("`break` with a value is only allowed in a `loop`")]
    BreakValue,
    #[error("the block after `else` must leave: with `return`, `break`, `continue`, or a trap")]
    ElseFinishes,
    #[error("`return` outside of a function")]
    ReturnOutside,
    #[error("`try` outside of a function")]
    TryOutside,
    #[error("`{what}` cannot leave a deferred statement")]
    LeavesDefer { what: &'static str },
    #[error("`try` on a `{ty}` returns its failure, so the function returns a `{needs}`, and this one returns `{ret}`")]
    TryReturn {
        ty: String,
        ret: String,
        needs: &'static str,
    },
    #[error("a `{ty}` holds no error, so there is nothing to bind")]
    NothingToBind { ty: String },
    #[error(
        "`errdefer` runs when a function returns a failure, so it needs one that returns a `?T` or a `T!E`, and this one returns `{ty}`"
    )]
    ErrdeferNeedsFailure { ty: String },
    #[error("`for` needs an iterator, and this is `{ty}`{hint}")]
    NotIterable { ty: String, hint: String },
    #[error(
        "a register holds a number, a `bool`, a `char`, a union that is only a tag, or a thin pointer, and this is `{ty}`"
    )]
    RegisterValue { ty: String },
    #[error("this register of `{isa}` holds {holds} bytes, and a `{ty}` has {bytes}")]
    RegisterSize {
        isa: &'static str,
        holds: u64,
        ty: String,
        bytes: u64,
    },
    #[error("`{name}` is bound already{}", if name == other { String::new() } else { format!(", as `{other}`") })]
    BoundTwice { name: String, other: String },
    #[error("`{name}` cannot be bound: {why}")]
    NotBound { name: String, why: String },
    #[error("a block in a function cannot use `{name}`: the compiler reaches the locals of a function through it")]
    FrameRegister { name: String },
    #[error("`{name}` is a register, so a label has another name")]
    LabelIsRegister { name: String },
    #[error("the label `{name}` is in this block already")]
    LabelTwice { name: String },
    #[error("a block uses the local `{name}` only through a register; bind it before the block, as in `r: {name}`")]
    LocalInAsm { name: String },
    #[error("a naked function has `{name}` where C passes it, in a register that the block names itself")]
    ParamInNaked { name: String },
    #[error("`{name}` is no register of `{isa}`, and nothing in this scope")]
    UnknownInAsm { name: String, isa: &'static str },
    #[error("`{name}` has no symbol, which a function with a body and without parameters known at compile time has")]
    NoSymbol { name: String },
    #[error("this would read what is at `{name}`; write `[rip + {name}]` for that, and `lea` for its address")]
    BareSymbol { name: String },
    #[error("a register goes here, and this is `{what}`")]
    NeedsRegister { what: String },
    #[error(
        "a number goes here, and `{what}` has a register or a symbol in it, which only an address in `[...]` may add to"
    )]
    NotANumber { what: String },
    #[error("a number in an instruction is an integer, and this is `{ty}`")]
    Immediate { ty: String },
    #[error("`{isa}` has no address of this form")]
    NoSuchAddress { isa: &'static str },
    #[error("an instruction of `{isa}` says itself how much it reads or writes, so an address has no type")]
    NoWidth { isa: &'static str },
    #[error("`{inst}` changes {changed}, which this block does not bind; add `{add}`")]
    HiddenChange { inst: String, changed: String, add: String },
    #[error("a naked function ends with an instruction that leaves it, such as a return or a jump")]
    NakedEnd,

    // Patterns.
    #[error("this pattern cannot match a `{ty}`")]
    PatternType { ty: String },
    #[error("this pattern cannot match a `{ty}`, but it can match its slice, as in `x[..]`")]
    PatternNeedsSlice { ty: String },
    #[error("`{name}` is a type, and this matches a value of the type `{ty}`; a new name must be another one")]
    PatternIsType { name: String, ty: String },
    #[error(
        "`{name}` takes arguments, so its name alone is no type to match; match any type `t`, and compare it in a \
         guard, as in `t if t == {name}(...)`"
    )]
    PatternTypeArgs { name: String },
    #[error(
        "`{name}` is a parameter, whose value no pattern can be written for; match any value `x`, and compare it in a \
         guard, as in `x if x == {name}`"
    )]
    PatternParam { name: String },
    #[error("the pattern does not match every value: `{missing}` is missing")]
    Refutable { missing: String },
    #[error("the `match` does not cover `{missing}`")]
    NotExhaustive { missing: String },
    #[error("missing in this pattern: `{names}`; write `..` to leave fields out")]
    PatternFields { names: String },
    #[error("a pattern for a union names exactly one variant")]
    PatternVariant,
    #[error(
        "`{name}` is the name of something known at compile time, so this would compare with it; write `{name}: {name}` \
         to compare, or `{name}: x` to bind"
    )]
    ShorthandConstant { name: String },
    #[error("a `comptime` pattern needs a `bool` or a union, and this is `{ty}`{hint}")]
    ComptimePatternType { ty: String, hint: &'static str },
    #[error("a `comptime` pattern is for a `match` at run time; a `comptime match` knows which arm it takes")]
    ComptimePatternHere,
    #[error("matching through a reference binds a reference, so `mut` has nothing to apply to")]
    MutBehindRef,
    #[error("the array has {expected} elements, and the pattern lists {found}")]
    PatternLength { expected: String, found: usize },
    #[error("the value of `{name}` cannot be written as a pattern")]
    ConstantPattern { name: String },
    #[error("the range is empty")]
    EmptyRange,

    // Pattern types.
    #[error("`{op}` gives a `{base}`, which is no `{ty}` by itself; assign what `num::narrow` gives")]
    PatternCompound { op: &'static str, ty: String, base: String },
    #[error("`as` does not look at the value, so it makes no `{ty}`; `num::narrow` gives a `?({ty})`")]
    PatternCast { ty: String },
    #[error("`{value}` is not known to be one of `{ty}`, which depends on a parameter")]
    LiteralUnknown { value: String, ty: String },
    #[error("`{name}` changes a `{base}` behind a `&mut`, and this is a `{ty}`, which not every `{base}` is")]
    PatternMethod { name: String, ty: String, base: String },
    #[error(
        "a local of code that runs is not known where a set is written; a constant with a parameter takes it, as in \
         `Below(n)` for `const Below(N: usize): type = usize is 0..N;`"
    )]
    PatternLocal,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BodyWarningKind {
    #[error("this always matches, so the body always runs{hint}")]
    AlwaysMatches { hint: String },
    #[error("the arms before this one match everything that it does, so it never runs")]
    NeverRuns,
    #[error("this throws away a `{ty}`, which must be used; `_ := ...;` says that it is meant")]
    ThrownAway { ty: String },
}
