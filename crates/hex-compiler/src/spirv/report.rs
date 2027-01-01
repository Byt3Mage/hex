//! How a shader of a debug build says which check failed (spec 14.9.23): `OpAbortKHR` takes a
//! message, which the program reads from Vulkan once the device is lost.
//!
//! Vulkan does not say which shader a message is of, so the message has all that there is to say.
//! It is one array of words, which `gpu::trap_in` reads:
//!
//! - `MAGIC`, the code of the trap, and how its text is made (`How`);
//! - the line, the column, and the three numbers of the thread;
//! - how many bytes the name of the file has, how many the text, and how many values there are;
//! - each value: what it is, and the low and the high half of its bits;
//! - the name of the file and then the text, each filled up to whole words with zeros.

use super::{
    module::{Id, Module, Ty, op, push},
    shape::{Int, Kind},
};

/// "hexT", as the bytes of a little-endian word
const MAGIC: u32 = 0x5478_6568;

/// The position of a thread among all: a value of the GPU
const THREAD: u32 = 28;

/// How the text and the values are put together
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    /// The text is all there is.
    Plain = 0,
    /// Each `{...}` in the text stands for a value.
    Format = 1,
    /// The text is two things that are not equal, and there is a value for each.
    Unequal = 2,
}

/// What a failed check says
#[derive(Clone, Debug)]
pub struct Report {
    pub code: u32,
    pub how: How,
    pub text: String,
    pub file: String,
    pub line: u32,
    pub column: u32,
    /// What each value is, and its two halves
    pub values: Vec<[Id; 3]>,
}

/// What a value is, as one word: in its low byte a number for what is shown, and how many bits
/// that has above it. 0 is for what a message cannot have.
pub fn value_word(kind: Shown) -> u32 {
    match kind {
        Shown::Nothing => 0,
        Shown::Number(Int { signed: false, bits, .. }) => 1 | (bits << 8),
        Shown::Number(Int { signed: true, bits, .. }) => 2 | (bits << 8),
        Shown::Bool => 3,
        Shown::Char => 4,
        Shown::Float(ty) => 5 | ((8 * ty.bytes()) << 8),
    }
}

/// How a value is shown
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shown {
    Nothing,
    Number(Int),
    Bool,
    Char,
    Float(Ty),
}

impl Shown {
    pub fn of(kind: Kind, is_char: bool) -> Shown {
        match kind {
            Kind::Int(_) if is_char => Shown::Char,
            Kind::Int(int) => Shown::Number(int),
            Kind::Bool => Shown::Bool,
            Kind::Float(ty) => Shown::Float(ty),
            Kind::Pointer => Shown::Nothing,
        }
    }
}

/// Writes the instructions that end all work with `report`. Nothing can come after them in their
/// block. What they use outside of the function is added to `interface`.
pub fn abort(module: &mut Module, out: &mut Vec<u32>, interface: &mut Vec<Id>, report: &Report) {
    let word = module.ty(Ty::U32);
    let triple = module.vector(Ty::U32, 3);
    let thread = module.built_in(THREAD, triple);
    interface.push(thread);
    let position = module.id();
    push(out, op::LOAD, &[triple.0, position.0, thread.0]);

    let mut words = Vec::new();
    for number in [MAGIC, report.code, report.how as u32, report.line, report.column] {
        words.push(module.number(Ty::U32, number.into()));
    }
    for index in 0..3 {
        let part = module.id();
        push(out, op::COMPOSITE_EXTRACT, &[word.0, part.0, position.0, index]);
        words.push(part);
    }
    for count in [report.file.len(), report.text.len(), report.values.len()] {
        words.push(module.number(Ty::U32, count as u64));
    }
    words.extend(report.values.iter().flatten());
    for text in [&report.file, &report.text] {
        for part in text.as_bytes().chunks(4) {
            let mut bytes = [0; 4];
            bytes[..part.len()].copy_from_slice(part);
            words.push(module.number(Ty::U32, u32::from_le_bytes(bytes).into()));
        }
    }

    let (array, block) = module.block(words.len() as u32);
    let (all, message) = (module.id(), module.id());
    let mut operands = vec![array.0, all.0];
    operands.extend(words.iter().map(|word| word.0));
    push(out, op::COMPOSITE_CONSTRUCT, &operands);
    push(out, op::COMPOSITE_CONSTRUCT, &[block.0, message.0, all.0]);
    module.need(super::module::capability::ABORT);
    push(out, op::ABORT, &[block.0, message.0]);
}
