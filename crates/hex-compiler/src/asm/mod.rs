//! Assembly blocks (spec 14.8): what a block says once its names are known, and what the
//! compiler knows of each instruction set.
//!
//! The checker of bodies reads a `Block` from the syntax tree (`bodies::asm`), and the back
//! end writes it with `text::Writing`. In between nothing looks into it.
//!
//! An instruction set tells which names are registers, how its assembler writes an operand,
//! and which few instructions change a register that they do not name. The assembler knows
//! everything else.
//!
//! # How to add an instruction set
//!
//! Implement `Isa` in a file of its own, and add it to `ISAS`. The parser has a table too
//! (`hex_syntax::parser::asm`).

mod arm;
mod riscv;
#[cfg(test)]
pub(crate) mod tests;
pub mod text;
mod x86;

use hex_syntax::span::Span;
pub use x86::moves_stack;

use crate::target::Arch;

/// An assembly block whose names are known.
#[derive(Clone, Debug)]
pub struct Block {
    pub isa: &'static dyn Isa,
    /// What its list says, in order.
    pub binds: Vec<Bind>,
    pub lines: Vec<Line>,
    /// The registers that its instructions name.
    pub named: Vec<Reg>,
}

/// One entry of the list before a block.
#[derive(Clone, Copy, Debug)]
pub struct Bind {
    /// `None` when the compiler chooses the register.
    pub reg: Option<Reg>,
    /// Whether the register is stored in a place afterwards.
    pub is_out: bool,
}

#[derive(Clone, Debug)]
pub struct Line {
    pub at: Span,
    pub kind: LineKind,
}

#[derive(Clone, Debug)]
pub enum LineKind {
    /// The label of this number.
    Label(u32),
    Inst(Inst),
}

#[derive(Clone, Debug)]
pub struct Inst {
    pub prefixes: Vec<String>,
    pub mnemonic: String,
    pub operands: Vec<Operand>,
}

#[derive(Clone, Debug)]
pub enum Operand {
    Part(Part),
    /// `r0!`
    Writeback(Part),
    Mem(Mem),
    /// `{r4 - r7, lr}`: each register, or the first and the last of some.
    List {
        regs: Vec<(Part, Option<Part>)>,
        lane: Option<Part>,
        caret: bool,
    },
    /// `lsl 3`
    Modified {
        name: String,
        amount: Part,
    },
    /// `zmm1{k1}{z}`
    Masked {
        reg: Part,
        mask: String,
    },
    /// `{rn-sae}`
    Rounding(String),
}

/// What a name or an expression in an operand is.
#[derive(Clone, Debug)]
pub enum Part {
    /// A register, by the name that it is written with.
    Reg(Reg, String),
    /// The register that the compiler chooses for this entry of the list.
    Chosen(u32),
    /// A label of the block, by its number.
    Label(u32),
    /// A number that is written.
    Number(i128),
    /// The number that `Asm::values` of the MIR has at this index.
    Value(u32),
    /// The function or the static that it has at this index.
    Symbol(u32),
    /// A name that only the assembler knows, as `eq` or `PRIMASK`.
    Word(String),
    /// `v0.4s`, or `v0.s[1]` with a lane.
    Arranged {
        reg: Box<Part>,
        how: String,
        lane: Option<Box<Part>>,
    },
}

/// `fs:[base + (index * scale) + offset]: u32`
#[derive(Clone, Debug)]
pub struct Mem {
    pub segment: Option<String>,
    /// What is added up, in the order of the source.
    pub terms: Vec<Term>,
    pub writeback: bool,
    pub mask: Option<String>,
    pub broadcast: Option<String>,
    /// The type of the access, by its index in `Asm::widths` of the MIR.
    pub width: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct Term {
    /// It is taken away.
    pub is_minus: bool,
    pub part: Part,
    /// What a register is multiplied by.
    pub scale: Option<Part>,
}

/// A register, or the part of one that a name stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reg {
    pub bank: Bank,
    /// The units that it is made of. Two registers with a unit in common are one, or parts
    /// of one, as `s0` and `d0` of `arm` are.
    pub first: u8,
    pub count: u8,
    /// How many bytes the name stands for.
    pub bytes: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bank {
    General,
    /// Those that floats are in.
    Vector,
    /// Those that no value is bound to, as segments and masks. The code that the compiler
    /// makes uses none of them.
    Other,
}

/// What a register is for that no block may bind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kept {
    Stack,
    /// The compiler reaches the locals of a function through it.
    Frame,
    Counter,
    Zero,
    /// The platform keeps something in it, as what belongs to a thread.
    Platform,
}

impl Reg {
    const fn new(bank: Bank, first: u8, bytes: u8) -> Reg {
        Reg { bank, first, count: 1, bytes }
    }

    pub fn overlaps(self, other: Reg) -> bool {
        (self.bank == other.bank)
            && (self.first < (other.first + other.count))
            && (other.first < (self.first + self.count))
    }
}

impl Inst {
    /// Its only operand.
    fn only(&self) -> Option<&Operand> {
        match &self.operands[..] {
            [only] => Some(only),
            _ => None,
        }
    }

    /// Whether it writes to the register `reg` in the way of `mov pc, lr`, as its first
    /// operand, or of `pop {pc}`.
    fn sets(&self, reg: Reg) -> bool {
        let is_reg = |part: &Part| matches!(part, Part::Reg(own, _) if own.overlaps(reg));
        let first = self.operands.first();
        matches!(first, Some(Operand::Part(part)) if is_reg(part))
            || self.operands.iter().any(|operand| match operand {
                Operand::List { regs, .. } => regs.iter().any(|(from, to)| is_reg(to.as_ref().unwrap_or(from))),
                _ => false,
            })
    }
}

/// An instruction set.
pub trait Isa: std::fmt::Debug + Sync {
    /// Its name in the source.
    fn name(&self) -> &'static str;

    fn arch(&self) -> Arch;

    /// The size of a general register.
    fn word(&self) -> u64;

    /// The register that is called `name`.
    fn register(&self, name: &str) -> Option<Reg>;

    fn kept(&self, reg: Reg) -> Option<Kept>;

    /// Those that the compiler may choose for a value, from the first on.
    fn free(&self, bank: Bank) -> &'static [u8];

    /// How the part of `reg` is called that has a value of so many bytes.
    fn view(&self, reg: Reg, bytes: u64) -> String;

    /// How C calls `reg` where it is changed. There are several for one that C knows only the
    /// parts of.
    fn in_c(&self, reg: Reg) -> Vec<String> {
        vec![self.view(reg, reg.bytes.into())]
    }

    /// Whether `name` is a word of the assembler wherever it stands, also where the program
    /// has something with that name.
    fn is_word(&self, name: &str) -> bool;

    /// Whether the assembler knows more names than `register` and `is_word` do.
    fn has_more_words(&self) -> bool;

    /// The registers that `inst` changes and does not name. `bytes` tells the size of an
    /// operand where it is known.
    fn hidden(&self, inst: &Inst, bytes: &mut dyn FnMut(&Operand) -> Option<u64>) -> &'static [&'static str];

    /// Whether nothing after `inst` is run.
    fn leaves(&self, inst: &Inst) -> bool;

    /// Whether `inst` takes the place that a name stands for, and not what is in it.
    fn takes_name(&self, inst: &Inst) -> bool;

    /// Whether it can have an address of these terms.
    fn has_address(&self, terms: &[Term]) -> bool;

    /// Whether the width of an access is written beside its address.
    fn has_width(&self) -> bool {
        false
    }

    fn write(&self, to: &mut text::Writing, operand: &Operand);
}

const ISAS: &[&dyn Isa] = &[
    &x86::X86_64,
    &arm::Aarch64,
    &arm::Arm,
    &riscv::Riscv { word: 4 },
    &riscv::Riscv { word: 8 },
];

/// The instruction set that the source calls `name`.
pub fn isa(name: &str) -> Option<&'static dyn Isa> {
    ISAS.iter().copied().find(|isa| isa.name() == name)
}

/// The number after `prefix` in `name`, when that is less than `end`.
fn numbered(name: &str, prefix: &str, end: u8) -> Option<u8> {
    let digits = name.strip_prefix(prefix)?;
    let is_plain =
        digits.bytes().all(|digit| digit.is_ascii_digit()) && ((digits.len() == 1) || !digits.starts_with('0'));
    digits.parse().ok().filter(|&number| is_plain && (number < end))
}
