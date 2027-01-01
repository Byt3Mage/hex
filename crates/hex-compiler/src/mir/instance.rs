//! What runs: a body with the arguments for its parameters known at compile
//! time, and which body each call of it runs. The interpreter and the back ends
//! read instances, and never the body of a declaration alone.
//!
//! Every type in an instance is known: nothing in it names a parameter, an
//! associated type, or a `some(...)`, and its origins are erased.
//!
//! # What a call runs
//!
//! `resolve` finds it (`Target`). A method of a trait is that of the impl for
//! its type, or the trait's own when the impl leaves it out. A trait that the
//! compiler implements has its methods written in MIR (`glue`), as is what the
//! program never writes, such as the drop of a type. The few operations that
//! neither can say are `Intrinsic`s, which each back end does itself.
//!
//! # How to add an intrinsic
//!
//! Declare it in `core` with `#[intrinsic(name)]` and no body, add a row to
//! `intrinsics!`, and do what it does in the interpreter (`eval::intrinsics`)
//! and in each back end.

use std::rc::Rc;

use hex_syntax::{fx::HashMap, index::Idx, list::List};

use super::{
    Body, CallSlot, Callee, Compare, Const, ConstKind, Lowered, Operand, Owner, Stmt, Tables, glue, lanes::Lanes,
    verify,
};
use crate::{
    bodies::tree::{FnRef, Later},
    db::Db,
    describe::What,
    made::Known,
    resolve::{DefId, DefKind},
    types::{
        Site, TypeErrorKind,
        closures::{self, CallKind},
        impls,
        items::{self, ParamKind},
        kinds,
        layout::NoLayout,
        subst::Subst,
        traits::{self, Answer, Source},
        ty::{Arg, ClosureId, Fold, Origin, TyId, TyKind, Types, ValueId, fold_calls, fold_kind},
        value::Call,
    },
};

/// The name of something that runs. Two uses of one function with the same
/// arguments run one instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Code {
    /// A function, or what computes the value of a constant or a static, with
    /// arguments in the order of `Db::member_args`.
    Fn(FnRef),
    Closure {
        id: ClosureId,
        args: List<Arg>,
    },
    /// What this one of `Lowered::computed` gives, in the function `of`.
    Computed {
        of: FnRef,
        index: u32,
    },
    Glue(Glue),
}

/// A function that the compiler writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Glue {
    /// `fn(p: *mut T)`, which drops the value there and all in it. Whoever
    /// drops an `any(...)` finds that of the type in it from its vtable.
    Drop(TyId),
    /// `fn(a: &T, b: &T): bool`, which compares part by part (spec 6.5.3).
    Compare {
        how: Compare,
        ty: TyId,
    },
    /// A method of a trait that the compiler implements for the type.
    Method(FnRef),
    /// Calls a value of the type `ty`, its first parameter, in the way of
    /// `kind`, with the others, whose types are `params`.
    Call {
        ty: TyId,
        kind: CallKind,
        params: List<TyId>,
    },
    /// The closure type, which captures nothing, as a function without it.
    Function(TyId),
    /// `@tag`, `@tagname`, and `@destruct` of a type.
    Tag(TyId),
    TagName(TyId),
    Destruct(TyId),
}

impl Glue {
    /// The type that it is for. `None` for a method, which has arguments.
    pub fn ty(self) -> Option<TyId> {
        match self {
            Glue::Drop(ty)
            | Glue::Compare { ty, .. }
            | Glue::Call { ty, .. }
            | Glue::Function(ty)
            | Glue::Tag(ty)
            | Glue::TagName(ty)
            | Glue::Destruct(ty) => Some(ty),
            Glue::Method(_) => None,
        }
    }
}

/// What a call runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Code(Code),
    Intrinsic(Intrinsic, FnRef),
    /// A function of an `extern` block.
    Foreign(DefId),
    /// This method of the type that the first argument, an `any(...)`, hides.
    Dynamic(FnRef),
    /// The function that the first argument points at, or with `by_ref`, that
    /// what it refers to points at.
    Pointer {
        by_ref: bool,
    },
    /// What is found as it runs, from the first arguments.
    Later(Later),
    /// A builtin of `core` that nothing here knows.
    Unknown(DefId),
}

macro_rules! intrinsics {
    ($($(#[$meta:meta])* $name:ident = $($text:literal)|+,)*) => {
        /// An operation that each back end does itself, named by the
        /// `#[intrinsic(name)]` of the function of `core` that stands for it.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Intrinsic {
            $($(#[$meta])* $name,)*
            /// Of vectors, and masks
            Lanes(Lanes),
        }

        impl Intrinsic {
            fn named(name: &str) -> Option<Intrinsic> {
                Some(match name {
                    $($($text)|+ => Intrinsic::$name,)*
                    _ => return Lanes::named(name).map(Intrinsic::Lanes),
                })
            }
        }
    };
}

intrinsics! {
    // Types.
    SizeOf = "sizeof",
    AlignOf = "alignof",
    TypeName = "typename",
    TypeId = "typeid",

    // Types that are made, which only code that runs at compile time does.
    IntType = "int_type",
    StructType = "struct_type",
    UnionType = "union_type",
    TupleType = "tuple_type",
    OptionalOf = "optional_of",
    ResultOf = "result_of",
    OwnOf = "own_of",
    RawOf = "raw_of",
    RawMutOf = "raw_mut_of",
    ArrayOf = "array_of",

    // Values.
    /// Ends its argument without its `drop`.
    Leak = "leak",
    Bitcast = "bitcast",
    /// Whether two references have one address, and one length if any.
    Same = "same",
    Expect = "expect",
    Unreachable = "unreachable",
    Assume = "assume",
    /// Adds a text to a note of the compiler, and shows it. Neither does anything
    /// at run time.
    NoteText = "note_text",
    NoteEnd = "note_end",
    /// The number of the one that the program is for (`target`).
    TargetArch = "target_arch",
    TargetOs = "target_os",
    /// A bit for each feature that every processor has that the program is for
    TargetFeatures = "target_features",
    /// Whether the code runs at compile time
    IsComptime = "is_comptime",

    // Shaders (`spirv`).
    /// The shader that the entry points make, which only code that runs at compile time makes
    ShaderCode = "shader_code",
    /// Ends a shader with a message and the numbers in it
    ShaderReport = "shader_report",
    /// Ends a thread of a shader, and says nothing
    ShaderLeave = "shader_leave",
    /// Whether the shader has the checks of the language
    ShaderHasChecks = "shader_has_checks",
    /// One number of those that the threads have which run together
    ShaderWave = "shader_wave",
    /// A function of the GPU for floats
    ShaderMath = "shader_math",
    /// A pointer to a variable of a shader
    ShaderVariable = "shader_variable",
    /// A pointer to an address in memory of the GPU
    ShaderAddress = "shader_address",

    // Traps, each with its code (spec 12.1).
    Panic = "panic",
    OutOfBounds = "out_of_bounds",
    CharBoundary = "char_boundary",
    OutOfMemory = "out_of_memory",
    Overflow = "overflow",

    // Memory.
    Len = "len",
    Read = "read",
    ReadUnaligned = "read_unaligned",
    ReadVolatile = "read_volatile",
    Write = "write",
    WriteUnaligned = "write_unaligned",
    WriteVolatile = "write_volatile",
    /// The two ranges may overlap.
    Copy = "copy",
    CopyApart = "copy_nonoverlapping",
    CompareBytes = "compare_bytes",
    Offset = "offset",
    WrappingOffset = "wrapping_offset",
    /// A pointer to the first element, and how many there are.
    Slice = "slice" | "slice_mut",
    Dangling = "dangling",
    /// A pointer to an address, or none for 0.
    PtrFromAddr = "ptr_from_addr",
    Prefetch = "prefetch",
    /// The heap: `(size, align)`, `(block, size, align)`, and
    /// `(block, size, align, new_size)`.
    HeapAlloc = "heap_alloc",
    HeapFree = "heap_free",
    HeapResize = "heap_resize",
    MakeStatic = "make_static",

    // Atomics. The order comes last.
    Fence = "fence",
    AtomicLoad = "atomic_load",
    AtomicStore = "atomic_store",
    AtomicSwap = "atomic_swap",
    /// The value before, and whether it was replaced.
    AtomicCompareExchange = "atomic_compare_exchange",
    AtomicAdd = "atomic_add",
    AtomicSub = "atomic_sub",
    AtomicAnd = "atomic_and",
    AtomicOr = "atomic_or",
    AtomicXor = "atomic_xor",

    // Integers.
    /// `as` from one integer type to another.
    Cast = "cast",
    /// Whether a number is a value of a pattern type, and it as one.
    IsIn = "is_in",
    NarrowUnchecked = "narrow_unchecked",
    CountOnes = "count_ones",
    LeadingZeros = "leading_zeros",
    TrailingZeros = "trailing_zeros",
    SwapBytes = "swap_bytes",
    ReverseBits = "reverse_bits",
    RotateLeft = "rotate_left",
    RotateRight = "rotate_right",
    /// The wrapped result, and whether it overflowed.
    OverflowingAdd = "overflowing_add",
    OverflowingSub = "overflowing_sub",
    OverflowingMul = "overflowing_mul",
    /// The low and the high half of the product.
    WideningMul = "widening_mul",
    UncheckedAdd = "unchecked_add",
    UncheckedSub = "unchecked_sub",
    UncheckedMul = "unchecked_mul",
    UncheckedNeg = "unchecked_neg",
    UncheckedDiv = "unchecked_div",
    UncheckedRem = "unchecked_rem",
    UncheckedShl = "unchecked_shl",
    UncheckedShr = "unchecked_shr",

    // Floats.
    Sqrt = "sqrt",
    Floor = "floor",
    Ceil = "ceil",
    Round = "round",
    Trunc = "trunc",
    Abs = "abs",
    CopySign = "copysign",
    MulAdd = "mul_add",

    // Macros (`core::macros`), which only code that runs at compile time has.
    QuoteScope = "quote_scope",
    QuoteText = "quote_text",
    QuotePut = "quote_put",
    NewTokens = "new_tokens",
    LiteralTokens = "literal_tokens",
    JoinTokens = "join_tokens",
    HasTokens = "has_tokens",
    NextToken = "next_token",
    TokenText = "token_text",
    TokensSource = "tokens_source",
    TokensPart = "tokens_part",
    ReadTokens = "read_tokens",
    GivenItem = "given_item",
    NameTokens = "name_tokens",
    DocTokens = "doc_tokens",
    TextTokens = "text_tokens",
    ShownTokens = "shown_tokens",
    FailAt = "fail_at",
    FailInText = "fail_in_text",
    FailAtCall = "fail_at_call",
}

impl Intrinsic {
    /// Whether it is a method of numbers, which vectors have for each lane
    pub fn has_lanes(self) -> bool {
        use Intrinsic::*;
        matches!(
            self,
            Abs | Sqrt
                | Floor
                | Ceil
                | Round
                | Trunc
                | CopySign
                | MulAdd
                | CountOnes
                | LeadingZeros
                | TrailingZeros
                | SwapBytes
                | ReverseBits
                | RotateLeft
                | RotateRight
        )
    }
}

/// One body to run.
pub struct Instance {
    pub code: Code,
    source: Written,
    /// Those of the body, with the arguments in place of the parameters.
    pub tables: Tables,
    /// What each of `tables.calls` runs.
    targets: Vec<Target>,
}

enum Written {
    /// The body of a declaration, which all its instances share.
    Declared {
        lowered: Rc<Lowered>,
        which: Which,
    },
    Glue(Box<Body>),
}

#[derive(Clone, Copy)]
enum Which {
    Whole,
    Closure(usize),
    Computed(usize),
}

impl Instance {
    pub fn body(&self) -> &Body {
        match self.source {
            Written::Glue(ref body) => body,
            Written::Declared { ref lowered, which } => match which {
                Which::Whole => lowered.body.as_ref().expect("an instance has a body"),
                Which::Closure(index) => &lowered.closures[index],
                Which::Computed(index) => &lowered.computed[index],
            },
        }
    }

    pub fn target(&self, slot: CallSlot) -> Target {
        self.targets[slot.index()]
    }

    /// What all of its calls run.
    pub fn targets(&self) -> &[Target] {
        &self.targets
    }
}

/// The instances made so far, and what is known of the types in them.
#[derive(Default)]
pub(crate) struct Instances {
    done: HashMap<Code, Option<Rc<Instance>>>,
    /// Whether dropping each type does anything.
    drops: HashMap<TyId, bool>,
    revealed: HashMap<TyId, TyId>,
    held: HashMap<TyId, Rc<[TyId]>>,
}

impl Db {
    /// What `code` runs. `None` when its declaration has an error, which is
    /// reported there, or no body.
    pub fn instance(&mut self, code: Code) -> Option<Rc<Instance>> {
        if let Some(done) = self.instances.done.get(&code) {
            return done.clone();
        }
        let before = self.late_count();
        let made = make(self, code).map(Rc::new);
        self.instances.done.insert(code, made.clone());
        // The arguments may have made a type that is none, which is reported.
        if cfg!(debug_assertions)
            && !self.late_error_since(before)
            && let Some(instance) = &made
        {
            let wrong = verify::verify(self, None, instance.body(), &instance.tables);
            let text = || self.show_mir(instance.body(), &instance.tables);
            assert!(
                wrong.is_empty(),
                "{}: {}\n{}",
                self.show_code(code),
                wrong.join("\n"),
                text()
            );
        }
        made
    }

    /// The indexes that `of`, a shuffle of `core::vector`, is given
    pub fn shuffled(&mut self, of: FnRef) -> Option<Vec<u32>> {
        let mut values = self.types.list(of.args).iter().filter_map(|&arg| match arg {
            Arg::Value(value) => self.types.value(value).as_data(),
            _ => None,
        });
        let data = self.data(values.next()?);
        let word = self.target().word_bytes() as usize;
        let all = 0..(data.bytes().len() / word);
        all.map(|index| data.number(index * word, word).map(|from| from as u32))
            .collect()
    }

    /// `code` as messages name it.
    pub fn show_code(&self, code: Code) -> String {
        match code {
            Code::Fn(FnRef { def, .. }) if let Some(call) = self.made_for(def) => format!("`{}`", self.show_call(call)),
            Code::Fn(of) if let Some(ty) = self.block_for(of) => format!("a `comptime` block of `{}`", self.show(ty)),
            Code::Fn(FnRef { def, .. }) if self.env_of(def) != def => {
                // One that a `comptime` declaration names has a name of its own.
                let [own, around] = [def, self.env_of(def)].map(|def| self.def(def).name.map(|name| name.name));
                match own.filter(|_| own != around) {
                    Some(name) => format!("`{}` in `{}`", self.text(name), self.path(def)),
                    None => format!("a value computed in `{}`", self.path(def)),
                }
            }
            Code::Fn(FnRef { def, args }) | Code::Glue(Glue::Method(FnRef { def, args })) => {
                format!("`{}`", self.show_member(def, args))
            }
            Code::Closure { id, .. } => format!("a closure in `{}`", self.path(self.closures[id.0 as usize].def)),
            Code::Computed { of, .. } => format!("a value computed in `{}`", self.path(of.def)),
            Code::Glue(Glue::Drop(ty)) => format!("the drop of a `{}`", self.show(ty)),
            Code::Glue(Glue::Compare { ty, .. }) => format!("a comparison of two `{}`", self.show(ty)),
            Code::Glue(Glue::Call { ty, .. } | Glue::Function(ty)) => format!("a call of a `{}`", self.show(ty)),
            Code::Glue(Glue::Tag(ty) | Glue::TagName(ty)) => format!("the tag of a `{}`", self.show(ty)),
            Code::Glue(Glue::Destruct(ty)) => format!("`@destruct` of a `{}`", self.show(ty)),
        }
    }

    /// Whether dropping a value of the type `ty`, which is of an instance, does
    /// anything.
    pub fn drops(&mut self, ty: TyId) -> bool {
        let mut known = std::mem::take(&mut self.instances.drops);
        let answer = kinds::needs_drop(self, None, ty, &mut known);
        self.instances.drops = known;
        answer
    }

    /// The types that a value of `ty`, which is of an instance, holds in itself.
    pub fn held(&mut self, ty: TyId) -> Rc<[TyId]> {
        if let Some(held) = self.instances.held.get(&ty) {
            return held.clone();
        }
        let held = kinds::held_by_value(self, None, ty);
        let held: Rc<[TyId]> = held.into_iter().map(|ty| known(self, ty)).collect();
        self.instances.held.insert(ty, held.clone());
        held
    }
}

fn make(db: &mut Db, code: Code) -> Option<Instance> {
    let (lowered, which, def, args) = match code {
        Code::Fn(of) => {
            let FnRef { def, args } = db.solid(of);
            (db.mir(def), Which::Whole, def, args)
        }
        Code::Closure { id, args } => {
            let def = db.closures[id.0 as usize].def;
            let lowered = db.mir(def);
            let owner = Owner::Closure(id);
            let found = lowered.closures.iter().position(|body| body.owner == owner);
            (lowered, Which::Closure(found.unwrap_or(usize::MAX)), def, args)
        }
        Code::Computed { of, index } => {
            let FnRef { def, args } = db.solid(of);
            (db.mir(def), Which::Computed(index as usize), def, args)
        }
        Code::Glue(glue) => {
            let body = glue::write(db, glue);
            let tables = body.tables.clone();
            return Some(finish(db, code, Written::Glue(Box::new(body)), tables));
        }
    };
    let has_body = match which {
        Which::Whole => lowered.body.is_some(),
        Which::Closure(index) => index < lowered.closures.len(),
        Which::Computed(index) => index < lowered.computed.len(),
    };
    if !has_body || !lowered.diagnostics.is_empty() {
        return None;
    }
    let source = Written::Declared { lowered, which };
    let subst = db.member_subst(def, args);
    let instance = Instance {
        code,
        source,
        tables: Tables::default(),
        targets: Vec::new(),
    };
    let around = db.making.replace(def);
    // Code that runs at compile time carries the origins of types.
    let is_comptime = matches!(which, Which::Computed(_)) || (db.def(def).kind != DefKind::Fn) || {
        let has_given = db.types.list(args).iter().any(|&arg| db.types.has_given(arg));
        has_given || db.runs_at_comptime(def)
    };
    let filling = Filling { def, args, is_comptime };
    let tables = filled(db, filling, &subst, &instance.body().tables);
    db.making = around;
    // The checker finds it where the types come together (`types::sized`).
    debug_assert!(
        instance
            .body()
            .locals
            .iter()
            .all(|local| !kinds::is_unsized(db, tables.tys[local.ty.index()])),
        "{} has a local without a size",
        db.show_code(code)
    );
    Some(finish(db, code, instance.source, tables))
}

/// The body whose tables are filled: one in `def`, which has the arguments `args`.
#[derive(Clone, Copy)]
struct Filling {
    def: DefId,
    args: List<Arg>,
    is_comptime: bool,
}

/// `tables` with the arguments of `subst` in place of the parameters.
fn filled(db: &mut Db, of: Filling, subst: &Subst, tables: &Tables) -> Tables {
    let is_comptime = of.is_comptime;
    let put = |db: &mut Db, arg: Arg| {
        let arg = subst.arg(db, None, arg);
        match is_comptime && db.types.has_closures(arg) {
            true => InClosures { db, of }.fold_arg(arg),
            false => arg,
        }
    };
    let ty = |db: &mut Db, ty: TyId| match put(db, Arg::Ty(ty)) {
        Arg::Ty(ty) => known(db, ty),
        _ => unreachable!("a type stays one"),
    };
    // Code that asks what a type is does not see what is behind a `some(...)` (spec
    // 8.7.6).
    let asked = |db: &mut Db, ty: TyId| {
        let ty = subst.ty(db, None, ty);
        db.types.as_value(ty)
    };
    let of = |db: &mut Db, of: FnRef| {
        let args = db.types.list(of.args).to_vec();
        let args: Vec<Arg> = args
            .into_iter()
            .map(|arg| {
                let arg = put(db, arg);
                match is_comptime {
                    true => carried_arg(db, arg),
                    false => known_arg(db, arg),
                }
            })
            .collect();
        FnRef { def: of.def, args: db.types.list_of(&args) }
    };
    let tys = tables.tys.iter().map(|&own| ty(db, own)).collect();
    let calls = tables
        .calls
        .iter()
        .map(|&callee| match callee {
            Callee::Fn(own) => Callee::Fn(of(db, own)),
            Callee::Value { ty: own, kind } => Callee::Value { ty: ty(db, own), kind },
            Callee::Compare { how, ty: own } => Callee::Compare { how, ty: ty(db, own) },
            Callee::Later(what) => Callee::Later(match what {
                Later::Apply { of: own, places } => Later::Apply { of: of(db, own), places },
                Later::Satisfies { bounds } => Later::Satisfies { bounds: asked(db, bounds) },
                Later::TypeInfo { .. } => what,
            }),
        })
        .collect();
    let consts = tables
        .consts
        .iter()
        .map(|&Const { kind, ty: own }| {
            let kind = match kind {
                ConstKind::Value(value) => {
                    let value = subst.arg(db, None, Arg::Value(value));
                    let Arg::Value(value) = value else { return Const { kind, ty: ty(db, own) } };
                    let known = db.types.value(value);
                    match (known.as_constant(), known.as_data()) {
                        (Some(number), _) => ConstKind::Int(number),
                        (_, Some(data)) => ConstKind::Item { of: db.constant_of(data), by_ref: false },
                        _ => kind,
                    }
                }
                ConstKind::Item { of: own, by_ref } => {
                    let own = of(db, own);
                    ConstKind::Item { of: fixed_constant(db, own).unwrap_or(own), by_ref }
                }
                ConstKind::Fn(own) => ConstKind::Fn(of(db, own)),
                ConstKind::TypeId(own) => ConstKind::TypeId(ty(db, own)),
                ConstKind::Type(own) => ConstKind::Type(asked(db, own)),
                ConstKind::TypeInfo { ty: own, from } => {
                    let own = asked(db, own);
                    ConstKind::Item {
                        of: db.described(What::Type(own), from),
                        by_ref: false,
                    }
                }
                ConstKind::Offset { ty: own, part } => {
                    let own = ty(db, own);
                    let offset = match db.layout(own) {
                        Ok(layout) => layout.offset_of(part),
                        Err(NoLayout::TooLarge(own)) => {
                            let ty = db.show(own);
                            db.late_error(None, TypeErrorKind::TooLarge { ty });
                            0
                        }
                        // One with no layout has an error where it is declared.
                        Err(_) => 0,
                    };
                    ConstKind::Int(offset.into())
                }
                ConstKind::Satisfies { ty: own, bounds } => {
                    let (own, bounds) = (asked(db, own), asked(db, bounds));
                    let TyKind::Type(bounds) = db.types.kind(bounds) else { unreachable!("it is a `type(...)`") };
                    let unmet = traits::unsatisfied(db, None, bounds, own);
                    if let Some(traits::Unmet { bound, is_known: false }) = &unmet {
                        let (ty, bound) = (db.show(own), bound.clone());
                        db.late_error(None, TypeErrorKind::BoundUnknown { ty, bound });
                    }
                    ConstKind::Int(i128::from(unmet.is_none()))
                }
                ConstKind::Closure(own) => ConstKind::Closure(ty(db, own)),
                ConstKind::Void
                | ConstKind::Int(_)
                | ConstKind::Float(_)
                | ConstKind::Str(_)
                | ConstKind::CStr(_)
                | ConstKind::Computed { .. } => kind,
            };
            Const { kind, ty: ty(db, own) }
        })
        .collect();
    Tables { tys, calls, consts }
}

/// Finds what each call runs.
fn finish(db: &mut Db, code: Code, source: Written, tables: Tables) -> Instance {
    let mut instance = Instance { code, source, tables, targets: Vec::new() };
    let body = instance.body();
    // The types of the arguments, which only a call says.
    let mut given: Vec<List<Operand>> = vec![List::EMPTY; instance.tables.calls.len()];
    for &stmt in &body.stmts {
        if let Stmt::Call { callee, args, .. } = stmt {
            given[callee.index()] = args;
        }
    }
    let mut targets = Vec::with_capacity(given.len());
    for (&callee, args) in instance.tables.calls.iter().zip(given) {
        targets.push(match callee {
            Callee::Fn(of) => resolve(db, of),
            Callee::Compare { how, ty } => Target::Code(Code::Glue(Glue::Compare { how, ty })),
            Callee::Later(what) => Target::Later(what),
            Callee::Value { ty, kind } => {
                let args = &body[args];
                let params: Vec<TyId> = args
                    .iter()
                    .skip(1)
                    .map(|&arg| operand_ty(body, &instance.tables, arg))
                    .collect();
                let params = db.types.list_of(&params);
                of_value(db, ty, kind, params)
            }
        });
    }
    instance.targets = targets;
    instance
}

pub fn operand_ty(body: &Body, tables: &Tables, operand: Operand) -> TyId {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => tables[body[place].ty],
        Operand::Const(slot) => tables[slot].ty,
    }
}

// -------------------------------------------------------------------------
// Types

/// `ty`, which has no parameters, with its origins erased, the type that stands
/// behind each `some(...)`, and what each call in it gives.
///
/// The type of a closure in compile-time code tells what that carries (`types::given`), so
/// it keeps that.
pub fn known(db: &mut Db, ty: TyId) -> TyId {
    let of = Arg::Ty(ty);
    let ty = match db.types.has_given(of) && db.types.has_closures(of) {
        true => db.types.as_value(ty),
        false => db.types.erase(ty),
    };
    revealed(db, ty)
}

/// `ty` with the type that stands behind each `some(...)`, and what each call in it gives.
fn revealed(db: &mut Db, ty: TyId) -> TyId {
    if !db.types.has_opaques(Arg::Ty(ty)) && !db.types.has_calls(Arg::Ty(ty)) {
        return ty;
    }
    if let Some(&known) = db.instances.revealed.get(&ty) {
        return known;
    }
    let found = Reveal { db }.fold_ty(ty);
    db.instances.revealed.insert(ty, found);
    found
}

/// `arg`, an argument that compile-time code gives, with the origins that it carries.
fn carried_arg(db: &mut Db, arg: Arg) -> Arg {
    match arg {
        Arg::Ty(ty) => {
            let ty = db.types.as_value(ty);
            Arg::Ty(revealed(db, ty))
        }
        Arg::Origin(_) => db.types.arg_as_value(arg),
        Arg::Value(_) => known_arg(db, arg),
    }
}

pub fn known_arg(db: &mut Db, arg: Arg) -> Arg {
    match arg {
        Arg::Ty(ty) => Arg::Ty(known(db, ty)),
        Arg::Value(value) if db.types.has_calls(arg) => Arg::Value(Reveal { db }.fold_value(value)),
        _ => db.types.erase_arg(arg),
    }
}

/// The constant for `of`, one of a trait, when it is that of a trait object, whose type
/// fixes its value (spec 8.3.3).
fn fixed_constant(db: &mut Db, of: FnRef) -> Option<FnRef> {
    if let Some(&known) = db.made.fixed.get(&of) {
        return Some(known);
    }
    let parent = db
        .def(of.def)
        .parent
        .filter(|&parent| db.def(parent).kind == DefKind::Trait)?;
    let args = db.types.list(of.args).to_vec();
    let (&Arg::Ty(own), rest) = args.split_first()? else { return None };
    if !matches!(db.types.kind(own), TyKind::Any { .. }) {
        return None;
    }
    let count = db.param_shapes(parent).len().min(rest.len());
    let trait_args = db.types.list_of(&rest[..count]);
    let value = traits::known_value(db, None, own, trait_args, of.def)?;
    let value = db.types.value(value).as_constant()?;
    let items::ConstKind::Value { ty, .. } = db.const_item(of.def).kind else { return None };
    let ty = db.member_subst(of.def, of.args).ty(db, None, ty);
    let span = db.def_span(of.def);
    let known = db.make_known(of.def, span, ty, Known::Number(value));
    db.made.fixed.insert(of, known);
    Some(known)
}

/// Gives each closure in a body the origin arguments that the function around it has, which the
/// types in a body lack.
struct InClosures<'a> {
    db: &'a mut Db,
    of: Filling,
}

impl Fold for InClosures<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_closures(Arg::Ty(ty)) {
            return ty;
        }
        let kind = match self.db.types.kind(ty) {
            TyKind::Closure { id, args } if self.db.closures[id.0 as usize].def == self.of.def => {
                let mut args = self.db.types.list(args).to_vec();
                for (arg, &own) in args.iter_mut().zip(self.db.types.list(self.of.args)) {
                    if *arg == Arg::Origin(self.db.types.erased) {
                        *arg = own;
                    }
                }
                TyKind::Closure { id, args: self.db.types.list_of(&args) }
            }
            kind => fold_kind(self, kind),
        };
        self.db.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}

struct Reveal<'a> {
    db: &'a mut Db,
}

impl Fold for Reveal<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_opaques(Arg::Ty(ty)) && !self.db.types.has_calls(Arg::Ty(ty)) {
            return ty;
        }
        let kind = self.db.types.kind(ty);
        match fold_kind(self, kind) {
            TyKind::Opaque { def, index, args } => {
                // That of a trait's method is chosen by the impl.
                let of = match resolve(self.db, FnRef { def, args }) {
                    Target::Code(Code::Fn(of)) => of,
                    _ => FnRef { def, args },
                };
                let of = self.db.solid(of);
                let chosen = self.db.body(of.def).opaques.get(index as usize).copied();
                let Some(chosen) = chosen else { return ty };
                let chosen = self.db.member_subst(of.def, of.args).ty(self.db, None, chosen);
                known(self.db, chosen)
            }
            // What it stands for was hidden so far.
            TyKind::Assoc { of, trait_args, item, args } => {
                match traits::project(self.db, None, of, trait_args, item, args) {
                    Some(found) => known(self.db, found),
                    None => self.db.types.intern(TyKind::Assoc { of, trait_args, item, args }),
                }
            }
            TyKind::Call { def, args } => {
                let ty = self.db.called_ty(Site::from(None), Call { def, args });
                known(self.db, ty)
            }
            kind => self.db.types.intern(kind),
        }
    }

    fn fold_value(&mut self, value: ValueId) -> ValueId {
        let value = fold_calls(self, value);
        self.db.with_calls_run(None, value)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}

// -------------------------------------------------------------------------
// Calls

/// What a call of `of` runs. The arguments of `of` have no parameters.
pub fn resolve(db: &mut Db, of: FnRef) -> Target {
    let FnRef { def, args } = of;
    let Some(parent) = db.def(def).parent else { return Target::Unknown(def) };
    let kind = db.def(parent).kind;
    match kind {
        DefKind::Trait => of_trait(db, parent, of),
        DefKind::Foreign => Target::Foreign(def),
        _ if (db.def(def).package == Db::CORE) && (db.def(def).kind == DefKind::Fn) && !db.has_default(def) => {
            let name = db.name_of(def);
            let own = || match db.types.list(args) {
                &[Arg::Ty(ty)] => Some(ty),
                _ => None,
            };
            match (name.as_str(), own()) {
                ("tag", Some(ty)) => Target::Code(Code::Glue(Glue::Tag(ty))),
                ("tagname", Some(ty)) => Target::Code(Code::Glue(Glue::TagName(ty))),
                ("destruct", Some(ty)) => Target::Code(Code::Glue(Glue::Destruct(ty))),
                _ => match intrinsic(db, def) {
                    Some(intrinsic) => Target::Intrinsic(intrinsic, of),
                    None => Target::Unknown(def),
                },
            }
        }
        _ => Target::Code(Code::Fn(of)),
    }
}

/// The operation that the function `def` of `core` stands for, if it does.
fn intrinsic(db: &mut Db, def: DefId) -> Option<Intrinsic> {
    let name = db.attr_name(def, "intrinsic")?;
    Intrinsic::named(db.text(name))
}

/// The method or constant `of` of the trait `parent`, for the type that is the
/// first of its arguments.
fn of_trait(db: &mut Db, parent: DefId, of: FnRef) -> Target {
    let args = db.types.list(of.args).to_vec();
    let Some((&Arg::Ty(ty), rest)) = args.split_first() else { return Target::Unknown(of.def) };
    let count = db.param_shapes(parent).len().min(rest.len());
    let (trait_args, own) = rest.split_at(count);
    // A pattern type has the methods of the type that it is on (spec 5.10.13).
    if let TyKind::Pattern { base, .. } = db.types.kind(ty) {
        let mut args = args.clone();
        args[0] = Arg::Ty(base);
        let args = db.types.list_of(&args);
        return of_trait(db, parent, FnRef { args, ..of });
    }
    let trait_args = db.types.list_of(trait_args);
    let Answer::Yes(found) = traits::solve(db, None, parent, trait_args, ty) else {
        return Target::Unknown(of.def);
    };
    match found.source {
        Source::Bound => Target::Dynamic(of),
        Source::Builtin | Source::Implied { .. } => {
            // Only the methods without a body are the compiler's to write.
            match intrinsic(db, of.def) {
                Some(intrinsic) => Target::Intrinsic(intrinsic, of),
                None if db.has_default(of.def) => Target::Code(Code::Fn(of)),
                None => glue::method(db, of),
            }
        }
        Source::Impl { def, args: impl_args } => {
            let member = db.def(of.def);
            let (name, kind) = (member.name.map(|name| name.name), member.kind);
            let Some(given) = name.and_then(|name| db.member(def, name, kind)) else {
                return Target::Code(Code::Fn(of));
            };
            // Answers have no origins, and code that runs at compile time carries them.
            let carries = db.types.has_given(Arg::Ty(ty)) || args.iter().any(|&arg| db.types.has_given(arg));
            let impl_args = match carries.then(|| impls::matched(db, None, def, ty, trait_args)) {
                Some(Some((Some(found), _))) => found,
                _ => impl_args,
            };
            // The impl may name other origins than the trait does.
            let mut own = own.iter().copied().filter(|arg| !matches!(arg, Arg::Origin(_)));
            let mut args = db.types.list(impl_args).to_vec();
            for shape in db.param_shapes(given).iter() {
                args.extend(match shape {
                    ParamKind::Origin { .. } => Some(Arg::Origin(db.types.erased)),
                    _ => own.next(),
                });
            }
            let args: Vec<Arg> = args
                .into_iter()
                .map(|arg| match db.types.has_given(arg) {
                    true => carried_arg(db, arg),
                    false => known_arg(db, arg),
                })
                .collect();
            let args = db.types.list_of(&args);
            resolve(db, FnRef { def: given, args })
        }
    }
}

/// What calling a value of the type `ty` in the way of `kind` runs, with
/// arguments of the types `params` after the value.
fn of_value(db: &mut Db, ty: TyId, kind: CallKind, params: List<TyId>) -> Target {
    match db.types.kind(ty) {
        TyKind::Fn { .. } => Target::Pointer { by_ref: kind != CallKind::CallOnce },
        TyKind::Closure { id, args } if closure_kind(db, id).is_same(kind) => Target::Code(Code::Closure { id, args }),
        TyKind::Closure { .. } | TyKind::FnDef { .. } => Target::Code(Code::Glue(Glue::Call { ty, kind, params })),
        _ => {
            let Some(method) = call_method(db, ty, kind, params) else {
                return Target::Unknown(db.package_items(Db::CORE).root);
            };
            match resolve(db, method) {
                // It takes its arguments as one tuple.
                Target::Dynamic(_) | Target::Code(_) => Target::Code(Code::Glue(Glue::Call { ty, kind, params })),
                other => other,
            }
        }
    }
}

/// The way in which the body of the closure `id` takes the closure.
pub fn closure_kind(db: &Db, id: ClosureId) -> CallKind {
    db.closures[id.0 as usize].kind.unwrap_or(CallKind::Call)
}

impl CallKind {
    /// Whether a body made for one can be called in the way of the other: both
    /// take the callee behind a reference, or both take it itself.
    fn is_same(self, other: CallKind) -> bool {
        (self == CallKind::CallOnce) == (other == CallKind::CallOnce)
    }
}

/// The method that calls a value of the type `ty` with arguments of the types
/// `params`.
pub fn call_method(db: &mut Db, ty: TyId, kind: CallKind, params: List<TyId>) -> Option<FnRef> {
    let def = db.core_def(kind.trait_name())?;
    let method = db
        .members(def)
        .into_iter()
        .find(|&member| db.def(member).kind == DefKind::Fn)?;
    let mut args = vec![Arg::Ty(ty)];
    let tuple = traits::call_args(db, params);
    args.extend_from_slice(db.types.list(tuple));
    Some(FnRef { def: method, args: db.types.list_of(&args) })
}

/// The types of the parameters and of the result of calling a value of `ty`,
/// a function or a closure.
pub fn signature_of(db: &mut Db, ty: TyId) -> Option<(Vec<TyId>, TyId)> {
    let (params, ret) = match db.types.kind(ty) {
        TyKind::Fn { params, ret, .. } => (params, ret),
        TyKind::Closure { id, args } => closures::signature(db, None, id, args),
        TyKind::FnDef { def, args } => closures::declared(db, None, def, args),
        _ => return None,
    };
    let params = db.types.list(params).to_vec();
    let params = params.into_iter().map(|ty| known(db, ty)).collect();
    Some((params, known(db, ret)))
}
