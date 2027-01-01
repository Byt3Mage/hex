//! The MIR: a function as a graph of simple statements. It says everything the
//! source leaves unsaid: the order things happen in, what is copied, moved, or
//! borrowed, where each value is dropped, and what can trap. The move checker,
//! the borrow checker, the compile-time interpreter, and the back ends read
//! it, and none of them reads the typed tree.
//!
//! - `mod`: the parts of a body.
//! - `build`: makes a body, one block after another.
//! - `lower`: makes the bodies of a function from its typed tree.
//! - `moves`: which places hold a value where, and what each drop drops.
//! - `borrows`: whether each borrow is respected while it may be used.
//! - `names`: places as the program names them, for messages.
//! - `instance`: a body with the arguments for its parameters, and what each
//!   call in it runs.
//! - `glue`: the bodies that the compiler writes itself, such as drops.
//! - `print`: a body as text, for tests and for looking into problems.
//! - `verify`: whether a body is well formed, for tests.
//!
//! # How a body is stored
//!
//! A body is a few flat arrays, and its parts name each other by number, so a
//! block or a call allocates nothing of its own. A function with parameters
//! known at compile time has one body for all its instances: whatever depends
//! on them, its types, callees, and constants, is in `Tables`, which statements
//! name by slot. An instance is the same body with other tables.
//!
//! # How to add a statement or a value
//!
//! Add the variant to `Stmt` or `Value`, and to `print`. Every reader is a
//! `match` that the compiler then rejects.

pub mod borrows;
pub mod build;
mod errors;
pub(crate) mod glue;
pub mod instance;
pub mod lanes;
pub mod lower;
pub mod moves;
mod names;
pub mod print;
pub(crate) mod reach;
#[cfg(test)]
mod tests;
pub mod verify;

use std::{fmt, num::NonZeroU32, ops::Index, rc::Rc};

use hex_syntax::{
    fx::HashMap,
    index::Idx,
    list::{List, ListArena},
    span::Span,
    symbol::Symbol,
};

pub use errors::MirErrorKind;
use instance::Glue;

use crate::{
    asm,
    bodies::tree::{FnRef, Later},
    db::Db,
    diagnostics::Diagnostic,
    resolve::DefId,
    types::{
        closures::CallKind,
        ty::{ClosureId, TyId, ValueId},
    },
};

macro_rules! ids {
    ($($(#[$meta:meta])* $id:ident,)*) => {
        $(
            $(#[$meta])*
            /// It holds one more than the index, so an `Option` of it is no
            /// larger.
            #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
            pub struct $id(NonZeroU32);

            impl Idx for $id {
                #[inline]
                fn index(self) -> usize {
                    (self.0.get() - 1) as usize
                }

                #[inline]
                fn from_index(index: usize) -> $id {
                    $id(NonZeroU32::MIN.saturating_add(index as u32))
                }
            }

            impl fmt::Debug for $id {
                fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    write!(f, "{}({})", stringify!($id), self.index())
                }
            }
        )*
    };
}

ids! {
    /// A local of a `Body`. It is not the `LocalId` of a name in the source,
    /// which has none here when nothing keeps its value.
    LocalId,
    /// A place of a `Body`. Each distinct place has one id.
    PlaceId,
    BlockId,
    /// A type in `Tables`.
    TySlot,
    /// A function to call in `Tables`.
    CallSlot,
    /// A constant in `Tables`.
    ConstSlot,
    /// An assembly block of a `Body`.
    AsmId,
}

#[derive(Clone, Debug)]
pub struct Body {
    pub owner: Owner,
    /// The result, then the parameters, then all others.
    pub locals: Vec<Local>,
    /// How many parameters there are.
    pub params: usize,
    /// A place comes after the one it is a part of.
    pub places: Vec<Place>,
    /// The first is where the body starts. Each can be reached from it.
    pub blocks: Vec<Block>,
    /// Those of one block are next to each other.
    pub stmts: Vec<Stmt>,
    /// Where each statement is from, by its index in `stmts`.
    pub spans: Vec<Span>,
    pub lists: Lists,
    pub asms: Vec<Asm>,
    /// The closures that it makes.
    pub made: Vec<ClosureId>,
    pub tables: Tables,
}

/// What a body is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Owner {
    /// A function, or the value of a constant or static.
    Def(DefId),
    Closure(ClosureId),
    /// What this one of `Lowered::computed` gives, in the function `def`.
    Computed {
        def: DefId,
        index: u32,
    },
    Glue(Glue),
}

/// The bodies made from one declaration.
#[derive(Clone, Debug, Default)]
pub struct Lowered {
    /// `None` when it has no body, or one with an error.
    pub body: Option<Body>,
    /// Those of its closures, in the order of the source, but for those in code
    /// that nothing reaches.
    pub closures: Vec<Body>,
    /// Expressions of it that are computed at compile time, once for each set
    /// of arguments.
    pub computed: Vec<Body>,
    /// What the checks of the bodies found.
    pub diagnostics: Vec<Diagnostic>,
}

/// The bodies of `def`, checked, with each drop as it happens.
pub(crate) fn checked(db: &mut Db, def: DefId) -> Lowered {
    let mut lowered = lower::lower(db, def);
    moves::check(db, def, &mut lowered);
    #[cfg(test)]
    if db.is_unchecked {
        lowered.diagnostics.clear();
        return lowered;
    }
    if lowered.diagnostics.is_empty() {
        borrows::check(db, def, &mut lowered);
    }
    if lowered.diagnostics.is_empty() && db.made(def).is_none() {
        borrows::check_declaration(db, def, &mut lowered.diagnostics);
    }
    if cfg!(debug_assertions) && lowered.diagnostics.is_empty() {
        let bodies = lowered.body.iter().chain(&lowered.closures).chain(&lowered.computed);
        for body in bodies {
            let env = Some(db.env_of(def));
            let wrong = verify::verify(db, env, body, &body.tables);
            assert!(
                wrong.is_empty(),
                "`{}` is lowered to what is not well formed:\n{}",
                db.path(def),
                wrong.join("\n")
            );
        }
    }
    lowered
        .diagnostics
        .sort_by_key(|error| (error.span.start, error.span.end));
    // A deferred statement is lowered once for each way out.
    lowered.diagnostics.dedup();
    lowered
}

/// The arenas of the lists in a body.
#[derive(Clone, Debug, Default)]
pub struct Lists {
    pub operands: ListArena<Operand>,
    pub places: ListArena<PlaceId>,
    pub parts: ListArena<Part>,
    pub cases: ListArena<(i128, BlockId)>,
}

/// What a body says that depends on the parameters known at compile time.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tables {
    pub tys: Vec<TyId>,
    pub calls: Vec<Callee>,
    pub consts: Vec<Const>,
}

#[derive(Clone, Copy, Debug)]
pub struct Local {
    /// `None` for one the source does not name.
    pub name: Option<Symbol>,
    pub ty: TySlot,
    /// The type as it is written, with its origins.
    pub declared: Option<TySlot>,
    /// It may be assigned again, or borrowed `&mut`.
    pub mutable: bool,
    /// It is declared with no value.
    pub late: bool,
    pub span: Span,
}

/// Where a value can be: a local or a static, or a part of another place.
/// `(*w).players[i].pos` is five places, each a part of the one before it: `w`,
/// `*w`, `.players`, `[i]`, and `.pos`.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    /// `None` for a local and a static alone.
    pub parent: Option<PlaceId>,
    pub step: Step,
    pub ty: TySlot,
}

/// How a place is reached from its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    Local(LocalId),
    Static(DefId),
    /// A field of a struct, a tuple, or a raw union, or a capture of a closure.
    Field(u32),
    /// What a tagged union holds when this variant is active.
    Payload(u32),
    /// What a reference, a raw pointer, or a `*own` points at.
    Deref,
    /// The element whose index the local holds.
    Index(LocalId),
    /// The elements, or the bytes of a `str`, from the first index up to and
    /// without the second.
    Range {
        start: LocalId,
        end: LocalId,
    },
    /// The element at a fixed index, which is apart from every other.
    FromStart(u32),
    /// The element that `back` of them, itself included, are left from: 1 is the
    /// last. There are at least `least` in all, so it is apart from the first
    /// `least - back`.
    FromEnd {
        back: u32,
        least: u32,
    },
    /// All but the first `front` and the last `back` elements.
    Middle {
        front: u32,
        back: u32,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub stmts: List<Stmt>,
    pub exit: Exit,
    /// Where `exit` is from.
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Writes a value into a place. What was there has been dropped.
    Set {
        to: PlaceId,
        value: Value,
    },
    /// Runs a function. It is no end of a block, since nothing unwinds.
    Call {
        to: PlaceId,
        callee: CallSlot,
        args: List<Operand>,
    },
    /// Drops the parts, in order. Lowering writes one wherever a value may end,
    /// with the whole value in it, and the move checker leaves the parts that
    /// hold a value there.
    Drop(List<Part>),
    /// Traps when the last step of the place, an index or a range, is out of
    /// range, or splits a character of a `str`.
    Bounds(PlaceId),
    /// The storage of the local ends.
    End(LocalId),
    /// Counts as a read of the place, and does nothing at run time.
    Use(PlaceId),
    Asm(AsmId),
}

/// One thing that a `Drop` drops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// The value in the place, and all in it.
    Value(PlaceId),
    /// The heap block of the `*own` in the place, whose value was moved out or
    /// is dropped before.
    Block(PlaceId),
}

/// What a `Set` writes. Its type is that of the place it is written to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Use(Operand),
    Borrow {
        mutable: bool,
        place: PlaceId,
        /// Only these parts of the place are borrowed, for a parameter with a
        /// field list. Empty for all of it.
        only: List<PlaceId>,
    },
    /// A raw pointer to the place, which borrows nothing.
    Address {
        mutable: bool,
        place: PlaceId,
    },
    Unary(UnOp, Operand),
    Binary(BinOp, Operand, Operand),
    Convert(Convert, Operand),
    /// A struct, a tuple, an array, a vector, or a closure, from each of its
    /// parts in the order they are declared. All of them are read before the
    /// place is written.
    Build(List<Operand>),
    /// A union holding this variant, or a raw union with this field written. A
    /// variant without a payload has the `void` constant.
    Variant {
        index: u32,
        payload: Operand,
    },
    /// An array of copies of one value.
    Repeat {
        value: Operand,
        count: ConstSlot,
    },
    /// The value of the tag of the union in the place.
    Tag(PlaceId),
    /// How many elements, or bytes of a `str`, are in the place.
    Len(PlaceId),
    /// The id of the type of the value in the place, which is an `any(...)`:
    /// the `u64` in its `TypeId`.
    TypeOf(PlaceId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Copy(PlaceId),
    /// The place holds no value afterwards.
    Move(PlaceId),
    Const(ConstSlot),
}

/// What arithmetic does with a result that is out of range. On floats it is
/// always `Checked`, and nothing is out of range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// Traps.
    Checked,
    Wrapping,
    Saturating,
    /// It does not happen, or the behaviour is undefined.
    Unchecked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg(Mode),
    /// `not x` of a `bool`, or `~x` of an integer.
    Not,
}

/// An operator of the built-in types. On vectors it works on each lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add(Mode),
    Sub(Mode),
    Mul(Mode),
    Div(Mode),
    Rem(Mode),
    Shl(Mode),
    Shr(Mode),
    BitAnd,
    BitOr,
    BitXor,
    /// Of numbers, `bool`s, `char`s, or pointers. Other types are compared by a
    /// call.
    Compare(Compare),
    /// `a ++ b`, of arrays.
    Concat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convert {
    /// `as` between numbers, and from or to a `bool`, a `char`, or a union by
    /// its tag.
    Number,
    /// A reference or a raw pointer to one of another type, at the same
    /// address. A raw pointer that may be `.none` stays that way.
    Pointer,
    /// A raw pointer to its address, which exposes its provenance.
    Expose,
    /// A pointer to an array to one to a slice.
    Slice,
    /// A pointer to one to `any(...)`, with a vtable.
    Object,
    /// A pointer to `any(...)` to one with fewer traits.
    Upcast,
}

/// How a block ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Goto(BlockId),
    /// Goes to the block beside the value that `on` has, a number, a `bool`, or
    /// a `char`.
    Switch {
        on: Operand,
        cases: List<(i128, BlockId)>,
        otherwise: BlockId,
    },
    /// Gives the value in the first local back to the caller.
    Return,
    /// Never reached, as after a call that does not return.
    Unreachable,
}

/// A check of the language that failed (spec 12.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    Overflow = 1,
    DivideByZero = 2,
    Bounds = 3,
    /// A `str` cut inside a character.
    CharBoundary = 4,
    OutOfMemory = 5,
    Panic = 6,
}

#[derive(Clone, Debug)]
pub struct Asm {
    pub block: Rc<asm::Block>,
    /// What each entry of its list that has a value binds, by its index there.
    pub binds: Vec<(u32, AsmBind)>,
    /// What its instructions have by its index here.
    pub values: Vec<AsmGiven>,
    /// The types that are the widths of their accesses.
    pub widths: Vec<TySlot>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmGiven {
    /// A number, or a function whose symbol it is.
    Const(ConstSlot),
    /// The symbol of this static.
    Static(DefId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmBind {
    /// The register holds the value when the block starts.
    In(Operand),
    /// The register is stored in the place afterwards.
    Out {
        place: PlaceId,
        /// It also holds the value of the place when the block starts. Lowering
        /// says so of each, and the move checker leaves it where there is one.
        reads: bool,
    },
}

/// What a call runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function. For a trait's method, the impl is found from the types, and
    /// for the method of an `any(...)`, from its vtable. The builtins `@tag`,
    /// `@tagname`, and `@destruct` have the type of their operand as their one
    /// argument, and the first two take it behind a `&`.
    Fn(FnRef),
    /// The value that is the first argument, called with the others: a closure,
    /// a function value, a type with an impl of a call trait, or an `any` of
    /// one.
    Value {
        /// The type of the value.
        ty: TyId,
        /// Whether the first argument is a `&` to it, a `&mut`, or itself.
        kind: CallKind,
    },
    /// Compares two arrays, slices, strings, or anonymous structs or unions part
    /// by part, each behind a `&` (spec 6.5.3).
    Compare { how: Compare, ty: TyId },
    /// What only code that runs at compile time does, with types and values that it computes.
    /// They are the first arguments.
    Later(Later),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Const {
    pub kind: ConstKind,
    pub ty: TyId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstKind {
    Void,
    /// An integer, a `bool`, or a `char`, as in `types::value`.
    Int(i128),
    /// The bits of an `f64`, rounded to the type.
    Float(u64),
    Str(Symbol),
    /// The zero byte that ends it is not in the text.
    CStr(Symbol),
    /// A value that is not known without the arguments for the parameters.
    Value(ValueId),
    /// The value of a named constant. With `by_ref`, a reference to static data
    /// that holds it (spec 10.2.7).
    Item {
        of: FnRef,
        by_ref: bool,
    },
    /// What `Lowered::computed` gives at `index`, or with `by_ref`, a reference
    /// to static data that holds it.
    Computed {
        index: u32,
        by_ref: bool,
    },
    /// The id of a type, as `Value::TypeOf` gives it.
    TypeId(TyId),
    /// A type as a value, which only code that runs at compile time has.
    Type(TyId),
    /// The description of the type `ty` as the module `from` sees it.
    TypeInfo {
        ty: TyId,
        from: DefId,
    },
    /// Where in a value of the type `ty` its part of this index is, or its tag for
    /// `None`.
    Offset {
        ty: TyId,
        part: Option<u32>,
    },
    /// Whether the type implements what is in `bounds`, a `type(...)`. A `bool`.
    Satisfies {
        ty: TyId,
        bounds: TyId,
    },
    /// A function as a value.
    Fn(FnRef),
    /// The closure type, which captures nothing, as a function value. It leaves
    /// out the first parameter of the closure's body, which is the closure.
    Closure(TyId),
}

const _: () = assert!(size_of::<Stmt>() == 24);
const _: () = assert!(size_of::<Exit>() <= 24);

impl Trap {
    pub fn code(self) -> u32 {
        self as u32
    }

    /// What it says of itself, as in `c/prelude.h`. A panic has a message of its own.
    pub fn text(self) -> &'static str {
        match self {
            Trap::Overflow => "integer overflow",
            Trap::DivideByZero => "division by zero",
            Trap::Bounds => "index out of range",
            Trap::CharBoundary => "`str` cut inside a character",
            Trap::OutOfMemory => "out of memory",
            Trap::Panic => "panic",
        }
    }
}

impl Operand {
    /// The place it reads.
    pub fn place(self) -> Option<PlaceId> {
        match self {
            Operand::Copy(place) | Operand::Move(place) => Some(place),
            Operand::Const(_) => None,
        }
    }
}

impl Exit {
    /// Each block that it may go to.
    pub fn targets(self, lists: &Lists) -> impl Iterator<Item = BlockId> + '_ {
        let (cases, last) = match self {
            Exit::Goto(to) => (List::EMPTY, Some(to)),
            Exit::Switch { on: _, cases, otherwise } => (cases, Some(otherwise)),
            Exit::Return | Exit::Unreachable => (List::EMPTY, None),
        };
        lists.cases.get(cases).iter().map(|&(_, to)| to).chain(last)
    }
}

impl LocalId {
    /// Where the result of the body is when it returns.
    pub const RESULT: LocalId = LocalId(NonZeroU32::MIN);
}

impl Body {
    /// The parameters, in order.
    pub fn param_ids(&self) -> impl Iterator<Item = LocalId> + use<> {
        (1..=self.params).map(LocalId::from_index)
    }

    /// A new place, which is none of those that there are.
    pub(crate) fn add_place(&mut self, parent: PlaceId, step: Step, ty: TyId) -> PlaceId {
        let slot = self.tables.tys.iter().position(|&own| own == ty);
        let slot = slot.unwrap_or_else(|| {
            self.tables.tys.push(ty);
            self.tables.tys.len() - 1
        });
        self.places.push(Place {
            parent: Some(parent),
            step,
            ty: TySlot::from_index(slot),
        });
        PlaceId::from_index(self.places.len() - 1)
    }

    /// Takes out each statement that `is_gone`, and adds to the end of each block
    /// the drop that `added` has for it.
    pub(crate) fn rewrite(&mut self, added: &HashMap<BlockId, List<Part>>, is_gone: impl Fn(&Stmt) -> bool) {
        let mut stmts = Vec::with_capacity(self.stmts.len() + added.len());
        let mut spans = Vec::with_capacity(stmts.capacity());
        for (index, block) in self.blocks.iter_mut().enumerate() {
            let start = stmts.len();
            for index in block.stmts.range().filter(|&index| !is_gone(&self.stmts[index])) {
                stmts.push(self.stmts[index]);
                spans.push(self.spans[index]);
            }
            if let Some(&parts) = added.get(&BlockId::from_index(index)) {
                stmts.push(Stmt::Drop(parts));
                spans.push(block.span);
            }
            block.stmts = List::from_parts((start as u32, (stmts.len() - start) as u32));
        }
        self.stmts = stmts;
        self.spans = spans;
    }

    pub fn block_ids(&self) -> impl Iterator<Item = BlockId> + use<> {
        (0..self.blocks.len()).map(BlockId::from_index)
    }
}

/// Lets `$owner` be indexed by each `$id`.
macro_rules! indexed {
    ($owner:ty: $($id:ty => $out:ty = |$this:ident, $at:ident| $get:expr;)*) => {
        $(
            impl Index<$id> for $owner {
                type Output = $out;

                #[inline]
                fn index(&self, $at: $id) -> &$out {
                    let $this = self;
                    &$get
                }
            }
        )*
    };
}

indexed! { Body:
    LocalId => Local = |body, id| body.locals[id.index()];
    PlaceId => Place = |body, id| body.places[id.index()];
    BlockId => Block = |body, id| body.blocks[id.index()];
    AsmId => Asm = |body, id| body.asms[id.index()];
    List<Stmt> => [Stmt] = |body, list| body.stmts[list.range()];
    List<Operand> => [Operand] = |body, list| *body.lists.operands.get(list);
    List<PlaceId> => [PlaceId] = |body, list| *body.lists.places.get(list);
    List<Part> => [Part] = |body, list| *body.lists.parts.get(list);
    List<(i128, BlockId)> => [(i128, BlockId)] = |body, list| *body.lists.cases.get(list);
}

indexed! { Tables:
    TySlot => TyId = |tables, slot| tables.tys[slot.index()];
    CallSlot => Callee = |tables, slot| tables.calls[slot.index()];
    ConstSlot => Const = |tables, slot| tables.consts[slot.index()];
}
