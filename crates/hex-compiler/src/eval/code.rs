//! The code that the interpreter runs: a body as a row of small instructions over
//! registers (`lower` makes it, and `run` runs it).
//!
//! # Registers
//!
//! A register holds eight bytes, and each call has its own, counted from 0. A number is
//! in one, widened to 64 bits as its type says: an `i8` of -1 has all bits set. So integers of
//! every width are compared in the same way. A float is the bits that it has. A pointer takes
//! two, its offset and its `Base`. One to a slice or a `str` has the length in a third, and one
//! to an `any(...)` the `TyId` of what it hides.
//!
//! Only values that were checked get into a register, so what uses one checks nothing.
//!
//! # A call
//!
//! The registers of a call start where its caller puts the arguments, and its own memory where
//! that of its caller ends. First comes the result, and then each parameter: one that is a
//! number or a pointer in registers, and any other in memory. So where they are follows from
//! the types alone (`Shape`), and the caller of a function pointer needs to know no more.

use std::{cell::Cell, rc::Rc};

use hex_syntax::span::Span;

use super::{
    DataId, Undefined, Why,
    info::{Form, Info},
};
use crate::{
    bodies::tree::{FnRef, Later},
    mir::{BinOp, Compare, UnOp, instance},
    types::ty::TyId,
};

/// A register, counted from the first one of the call
pub type R = u16;

/// How a number is stored, and what it may be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kind(u8);

const SIGNED: u8 = 64;

impl Kind {
    pub const BOOL: Kind = Kind(128);
    pub const CHAR: Kind = Kind(129);
    pub const F32: Kind = Kind(130);
    pub const F64: Kind = Kind(131);
    pub const U64: Kind = Kind::int(false, 64);

    pub const fn int(signed: bool, bits: u32) -> Kind {
        let sign = if signed { SIGNED } else { 0 };
        Kind(sign | ((bits as u8).wrapping_sub(1) & (SIGNED - 1)))
    }

    /// `None` for a type that is no number.
    pub fn of(info: &Info) -> Option<Kind> {
        match info.form {
            Form::Int { signed, bits } => Some(Kind::int(signed, bits)),
            Form::Bool => Some(Kind::BOOL),
            Form::Char => Some(Kind::CHAR),
            Form::Float if info.size == 4 => Some(Kind::F32),
            Form::Float => Some(Kind::F64),
            _ => None,
        }
    }

    /// The unsigned integer of so many bytes
    pub fn bytes(size: u64) -> Kind {
        Kind::int(false, (size as u32) * 8)
    }

    pub fn is_int(self) -> bool {
        self.0 < Kind::BOOL.0
    }

    pub fn is_float(self) -> bool {
        self.0 >= Kind::F32.0
    }

    pub fn is_signed(self) -> bool {
        self.is_int() && ((self.0 & SIGNED) != 0)
    }

    /// How many bits it has: those of a `char` and a float are all of its bytes.
    pub fn bits(self) -> u32 {
        match self {
            Kind::BOOL => 1,
            Kind::CHAR | Kind::F32 => 32,
            Kind::F64 => 64,
            Kind(int) => u32::from(int & (SIGNED - 1)) + 1,
        }
    }

    pub fn size(self) -> usize {
        self.bits().div_ceil(8).next_power_of_two() as usize
    }

    /// Whether every pattern of its bytes is a value.
    pub fn is_any(self) -> bool {
        self.is_float() || (self.is_int() && ((self.bits() as usize) == (self.size() * 8)))
    }

    /// The number that the lowest bits of `word` are, as a register has it.
    #[inline]
    pub fn widen(self, word: u64) -> u64 {
        let unused = 64 - self.bits();
        match self.is_signed() {
            true => (((word << unused) as i64) >> unused) as u64,
            false => (word << unused) >> unused,
        }
    }

    /// The number in a register as an integer.
    #[inline]
    pub fn value(self, word: u64) -> i128 {
        match self.is_signed() {
            true => (word as i64).into(),
            false => word.into(),
        }
    }

    /// The number in a register as it is stored.
    pub fn stored(self, word: u64) -> u64 {
        word & (u64::MAX >> (64 - (self.size() * 8)))
    }

    /// Whether `stored` is how a value is stored (spec 10.21.10).
    #[inline]
    pub fn has(self, stored: u64) -> bool {
        match self {
            Kind::BOOL => stored < 2,
            Kind::CHAR => u32::try_from(stored).is_ok_and(|code| char::from_u32(code).is_some()),
            _ => self.is_any() || (self.stored(self.widen(stored)) == stored),
        }
    }
}

/// Where a value of a type goes when a function takes or gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Nothing,
    Number(Kind),
    /// A pointer in two registers
    Pair,
    /// One in three
    Triple,
    /// So many bytes of memory
    Memory(u64),
}

impl Class {
    pub fn of(info: &Info) -> Class {
        match info.form {
            _ if info.size == 0 => Class::Nothing,
            Form::Thin(_) | Form::Fn => Class::Pair,
            Form::Wide(_) | Form::Object { .. } => Class::Triple,
            _ => Kind::of(info).map_or(Class::Memory(info.size), Class::Number),
        }
    }

    /// How many registers it takes.
    pub fn words(self) -> usize {
        match self {
            Class::Nothing | Class::Memory(_) => 0,
            Class::Number(_) => 1,
            Class::Pair => 2,
            Class::Triple => 3,
        }
    }

    /// How much memory it takes, in whole words.
    pub fn room(self) -> usize {
        match self {
            Class::Memory(size) => usize::try_from(size.next_multiple_of(8)).unwrap_or(usize::MAX),
            _ => 0,
        }
    }
}

/// What a function takes and gives: the result, and then each parameter
pub type Shape = Rc<[Class]>;

/// Memory that an instruction uses
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// This byte of the call's own memory, and those after it.
    Own(u32),
    /// The same of what comes after its own memory, which is that of the next call.
    Next(u32),
    /// What is so many bytes after where the pointer is to.
    At { pointer: R, at: u32 },
}

/// One instruction. What does not fit in eight bytes is in a table of `Compiled`, by its
/// `index`. A register that is written comes first, or is `to`.
#[derive(Clone, Copy, Debug)]
pub enum Op {
    // Moves of one, two, and three registers.
    Move(R, R),
    Move2(R, R),
    Move3(R, R),
    Small(R, i32),
    /// This one of `words`.
    Word {
        to: R,
        index: u32,
    },
    /// A pointer to the static data that this one of `computed` is.
    Computed {
        to: R,
        index: u32,
    },

    // Checked arithmetic of the integers that most code counts with.
    AddI32(R, R, R),
    SubI32(R, R, R),
    MulI32(R, R, R),
    AddU32(R, R, R),
    SubU32(R, R, R),
    MulU32(R, R, R),
    AddI64(R, R, R),
    SubI64(R, R, R),
    MulI64(R, R, R),
    AddU64(R, R, R),
    SubU64(R, R, R),
    MulU64(R, R, R),
    // Wrapping, as hashes do.
    WrapAdd32(R, R, R),
    WrapSub32(R, R, R),
    WrapMul32(R, R, R),
    WrapAdd64(R, R, R),
    WrapSub64(R, R, R),
    WrapMul64(R, R, R),
    // Of any width.
    And(R, R, R),
    Or(R, R, R),
    Xor(R, R, R),
    /// `to = to op by`, of any kind of number.
    Math {
        op: BinOp,
        kind: Kind,
        to: R,
        by: R,
    },
    /// `to = op to`.
    Unary {
        op: UnOp,
        kind: Kind,
        to: R,
    },
    /// A number of any width as an integer of this one.
    Widen {
        kind: Kind,
        to: R,
        value: R,
    },
    /// A number as one of another kind, one of which is a float.
    Convert {
        from: Kind,
        kind: Kind,
        to: R,
        value: R,
    },
    /// The type in the second without its origins, which nothing is told of (spec 10.15.1).
    Erased(R, R),
    Equal(R, R, R),
    NotEqual(R, R, R),
    LessS(R, R, R),
    LessU(R, R, R),
    LessEqualS(R, R, R),
    LessEqualU(R, R, R),
    ComparePointers {
        how: Compare,
        to: R,
        a: R,
        b: R,
    },
    /// Those of three registers.
    CompareWide {
        how: Compare,
        to: R,
        a: R,
        b: R,
    },

    // Pointers.
    /// One to this one of `blocks`.
    Local {
        to: R,
        index: u32,
    },
    Add {
        to: R,
        pointer: R,
        by: u16,
    },
    /// One to the element at `index`, each of `size` bytes.
    Index {
        size: u8,
        to: R,
        pointer: R,
        index: R,
    },
    /// The same, but what is out of the block is an error, and `index` may be negative.
    Offset {
        size: u8,
        to: R,
        pointer: R,
        index: R,
    },
    /// A reference must point at so many bytes that it can be used for (spec 10.21.10), which
    /// are aligned to two to the power of `align`.
    CheckRef {
        align: u8,
        pointer: R,
        size: u32,
    },
    /// The same for a slice, whose elements have the size.
    CheckSlice {
        align: u8,
        pointer: R,
        size: u32,
    },
    /// The same for a pointer to this one of `memory`, of any size.
    CheckAny {
        pointer: R,
        index: u32,
    },
    /// The id of the type whose `TyId` is in the register.
    TypeIdOf(R, R),

    // Checks.
    Bounds {
        index: R,
        len: R,
    },
    BoundsRange {
        start: R,
        end: R,
        len: R,
    },
    /// What unchecked code promised.
    Within {
        index: R,
        len: R,
    },
    WithinRange {
        start: R,
        end: R,
        len: R,
    },
    /// Whether the `str` in three registers may be cut at the index.
    CutAt {
        text: R,
        at: R,
    },
    /// `value`, as it is stored, is a value of the kind, and `to` is that value.
    Check {
        kind: Kind,
        to: R,
        value: R,
    },
    /// `value`, read as the type on which a pattern type is, is a value of that type.
    CheckIn {
        value: R,
    },
    /// The tag of a union is less than this.
    Variant {
        tag: R,
        count: u32,
    },
    /// The tag is one that a union of `memory` has.
    VariantAny {
        tag: R,
        index: u32,
    },

    // Memory behind a pointer. `S` widens the number with its sign.
    Load1 {
        to: R,
        pointer: R,
        at: u16,
    },
    Load2 {
        to: R,
        pointer: R,
        at: u16,
    },
    Load4 {
        to: R,
        pointer: R,
        at: u16,
    },
    Load8 {
        to: R,
        pointer: R,
        at: u16,
    },
    Load1S {
        to: R,
        pointer: R,
        at: u16,
    },
    Load2S {
        to: R,
        pointer: R,
        at: u16,
    },
    Load4S {
        to: R,
        pointer: R,
        at: u16,
    },
    /// A pointer of two registers, and one of three with a length.
    LoadPair {
        to: R,
        pointer: R,
        at: u16,
    },
    LoadTriple {
        to: R,
        pointer: R,
        at: u16,
    },
    Store1 {
        value: R,
        pointer: R,
        at: u16,
    },
    Store2 {
        value: R,
        pointer: R,
        at: u16,
    },
    Store4 {
        value: R,
        pointer: R,
        at: u16,
    },
    Store8 {
        value: R,
        pointer: R,
        at: u16,
    },
    StorePair {
        value: R,
        pointer: R,
        at: u16,
    },
    StoreTriple {
        value: R,
        pointer: R,
        at: u16,
    },

    // The call's own memory.
    LoadOwn1 {
        to: R,
        at: u32,
    },
    LoadOwn2 {
        to: R,
        at: u32,
    },
    LoadOwn4 {
        to: R,
        at: u32,
    },
    LoadOwn8 {
        to: R,
        at: u32,
    },
    LoadOwn1S {
        to: R,
        at: u32,
    },
    LoadOwn2S {
        to: R,
        at: u32,
    },
    LoadOwn4S {
        to: R,
        at: u32,
    },
    LoadOwnPair {
        to: R,
        at: u32,
    },
    LoadOwnTriple {
        to: R,
        at: u32,
    },
    StoreOwn1 {
        value: R,
        at: u32,
    },
    StoreOwn2 {
        value: R,
        at: u32,
    },
    StoreOwn4 {
        value: R,
        at: u32,
    },
    StoreOwn8 {
        value: R,
        at: u32,
    },
    StoreOwnPair {
        value: R,
        at: u32,
    },
    StoreOwnTriple {
        value: R,
        at: u32,
    },

    // One of `memory`.
    /// Any other pointer, or the tag of any union, in the register.
    LoadAny {
        to: R,
        index: u32,
    },
    StoreAny {
        value: R,
        index: u32,
    },
    TagAny {
        to: R,
        index: u32,
    },
    /// Takes the value away.
    Clear(u32),
    /// Writes zeros.
    Zero(u32),
    /// One of `copies`.
    Copy(u32),
    /// One of `repeats`.
    Repeat(u32),
    /// The storage of this one of `blocks` ends.
    End(u32),

    /// So many bits of `whole`, from `from` on.
    GetBits {
        from: u8,
        to: R,
        whole: R,
        width: Kind,
    },
    SetBits {
        from: u8,
        whole: R,
        value: R,
        width: Kind,
    },

    // The way through the code.
    /// Counts the statements up to the next one of these.
    Steps(u32),
    Goto(u32),
    If(R, u32),
    IfNot(R, u32),
    Switch {
        on: R,
        index: u32,
    },
    /// Calls one of `calls`, whose arguments are from the register `at` on.
    Call {
        at: R,
        index: u32,
    },
    /// The same with a function pointer, in `callee`.
    CallPointer {
        at: R,
        callee: R,
        index: u16,
    },
    /// The same with a method of the type whose `TyId` is in `ty`.
    CallMethod {
        at: R,
        ty: R,
        index: u16,
    },
    /// Drops what the first two registers point at, of the type in the third.
    DropObject {
        at: R,
    },
    /// One of `laters`.
    Later {
        at: R,
        index: u32,
    },
    /// One of `cores`.
    Core(u32),
    /// Frees the block of the pointer in the register, which is of the type of this one of
    /// `memory`.
    Free {
        pointer: R,
        index: u32,
    },
    Return,
    /// One of `fails`.
    Fail(u32),
}

const _: () = assert!(size_of::<Op>() == 8);

/// A body to run
pub struct Compiled {
    pub code: instance::Code,
    pub ops: Vec<Op>,
    pub shape: Shape,
    /// What is known of the type of the result
    pub result: Rc<Info>,
    /// How many registers it has, those of what it calls left out.
    pub registers: usize,
    /// How much own memory it has, and how much of what comes after it is for arguments.
    pub room: [usize; 2],
    /// Where in its own memory the parameters are.
    pub given: std::ops::Range<usize>,
    /// The registers of `blocks`, which are 0 when it starts.
    pub first_block: R,
    pub blocks: Vec<Block>,

    pub words: Vec<u64>,
    pub computed: Vec<Computed>,
    pub memory: Vec<Memory>,
    pub copies: Vec<Copying>,
    pub repeats: Vec<Repeating>,
    pub switches: Vec<Switch>,
    pub calls: Vec<CallSite>,
    pub laters: Vec<LaterCall>,
    pub cores: Vec<CoreCall>,
    pub fails: Vec<Failure>,

    /// Where the instructions are from: that from the first number on, up to the next.
    pub spans: Vec<(u32, Span)>,
    /// The type of what an instruction reads, for messages, by the number of it.
    pub types: Vec<(u32, TyId)>,
}

/// A local that pointers are to. Its register has the `Base` of its block, or 0 while it
/// has none.
#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub at: u32,
    pub size: usize,
    pub align: u64,
}

/// A constant that is computed when it is first used
pub struct Computed {
    pub code: instance::Code,
    pub known: Cell<Option<DataId>>,
}

/// Memory of a type
#[derive(Clone)]
pub struct Memory {
    pub at: Side,
    pub info: Rc<Info>,
}

#[derive(Clone, Copy, Debug)]
pub struct Copying {
    pub to: Side,
    pub from: Side,
    pub size: u64,
    pub align: u64,
    /// The value is gone from `from` afterwards.
    pub moved: bool,
}

/// Fills an array with what its first element is.
#[derive(Clone, Copy, Debug)]
pub struct Repeating {
    pub at: Side,
    pub elem: u64,
    pub size: u64,
}

pub struct Switch {
    /// Each number that a register may have, in order, with where to go.
    pub cases: Vec<(u64, u32)>,
    pub otherwise: u32,
}

/// What a call runs
#[derive(Clone, Copy)]
pub enum Callee {
    Code(instance::Code),
    /// A method, which the type tells the function of
    Method(FnRef),
    /// What a pointer tells
    Pointer,
}

pub struct CallSite {
    pub callee: Callee,
    pub shape: Shape,
    /// Which of `Eval::compiled` it runs, once it did.
    pub link: Cell<Option<u32>>,
}

/// A call whose types the code computed. The arguments for them are in `computed`.
pub struct LaterCall {
    pub what: Later,
    pub computed: Vec<Argument>,
    pub args: Vec<Argument>,
    pub result: Argument,
    pub site: CallSite,
}

/// A rare operation of `core`, which `intrinsics` does.
pub struct CoreCall {
    pub which: instance::Intrinsic,
    /// The function that stands for it. An operator on vectors has none.
    pub of: Option<FnRef>,
    pub args: Vec<Argument>,
    pub result: Argument,
}

/// A value that a rare operation takes or gives
#[derive(Clone)]
pub struct Argument {
    pub info: Rc<Info>,
    pub at: Place,
    pub moved: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Place {
    Nothing,
    Registers(R),
    Memory(Side),
}

/// What code comes to that cannot run
#[derive(Clone)]
pub enum Failure {
    Why(Why),
    /// It has an error, which is reported.
    Reported,
}

impl From<Why> for Failure {
    fn from(why: Why) -> Failure {
        Failure::Why(why)
    }
}

impl From<Undefined> for Failure {
    fn from(what: Undefined) -> Failure {
        Failure::Why(what.into())
    }
}

impl Compiled {
    /// Where the instruction before `next` is from.
    pub fn span_before(&self, next: usize) -> Span {
        let at = next.saturating_sub(1) as u32;
        let after = self.spans.partition_point(|&(first, _)| first <= at);
        self.spans[..after].last().map_or(Span::default(), |&(_, span)| span)
    }

    /// The type of what the instruction before `next` reads.
    pub fn type_before(&self, next: usize) -> Option<TyId> {
        let at = next.saturating_sub(1) as u32;
        let found = self.types.binary_search_by_key(&at, |&(own, _)| own).ok()?;
        Some(self.types[found].1)
    }
}

impl Op {
    /// The register that it writes, and how many from there on, when it reads none of them
    /// and does nothing else.
    pub fn written(&mut self) -> Option<(&mut R, usize)> {
        Some(match self {
            Op::Move(to, _)
            | Op::Small(to, _)
            | Op::Word { to, .. }
            | Op::AddI32(to, ..)
            | Op::SubI32(to, ..)
            | Op::MulI32(to, ..)
            | Op::AddU32(to, ..)
            | Op::SubU32(to, ..)
            | Op::MulU32(to, ..)
            | Op::AddI64(to, ..)
            | Op::SubI64(to, ..)
            | Op::MulI64(to, ..)
            | Op::AddU64(to, ..)
            | Op::SubU64(to, ..)
            | Op::MulU64(to, ..)
            | Op::WrapAdd32(to, ..)
            | Op::WrapSub32(to, ..)
            | Op::WrapMul32(to, ..)
            | Op::WrapAdd64(to, ..)
            | Op::WrapSub64(to, ..)
            | Op::WrapMul64(to, ..)
            | Op::And(to, ..)
            | Op::Or(to, ..)
            | Op::Xor(to, ..)
            | Op::Widen { to, .. }
            | Op::Convert { to, .. }
            | Op::Equal(to, ..)
            | Op::NotEqual(to, ..)
            | Op::LessS(to, ..)
            | Op::LessU(to, ..)
            | Op::LessEqualS(to, ..)
            | Op::LessEqualU(to, ..)
            | Op::ComparePointers { to, .. }
            | Op::CompareWide { to, .. }
            | Op::TypeIdOf(to, _)
            | Op::Erased(to, _)
            | Op::Check { to, .. }
            | Op::Load1 { to, .. }
            | Op::Load2 { to, .. }
            | Op::Load4 { to, .. }
            | Op::Load8 { to, .. }
            | Op::Load1S { to, .. }
            | Op::Load2S { to, .. }
            | Op::Load4S { to, .. }
            | Op::LoadOwn1 { to, .. }
            | Op::LoadOwn2 { to, .. }
            | Op::LoadOwn4 { to, .. }
            | Op::LoadOwn8 { to, .. }
            | Op::LoadOwn1S { to, .. }
            | Op::LoadOwn2S { to, .. }
            | Op::LoadOwn4S { to, .. }
            | Op::TagAny { to, .. }
            | Op::GetBits { to, .. } => (to, 1),
            Op::Move2(to, _)
            | Op::Computed { to, .. }
            | Op::Local { to, .. }
            | Op::Add { to, .. }
            | Op::Index { to, .. }
            | Op::Offset { to, .. }
            | Op::LoadPair { to, .. }
            | Op::LoadOwnPair { to, .. } => (to, 2),
            Op::Move3(to, _) | Op::LoadTriple { to, .. } | Op::LoadOwnTriple { to, .. } => (to, 3),
            _ => return None,
        })
    }
}
