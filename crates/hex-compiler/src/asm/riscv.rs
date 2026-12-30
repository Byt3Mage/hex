//! `riscv32` and `riscv64`, which differ in the size of a register.

use super::{Bank, Inst, Isa, Kept, Mem, Operand, Part, Reg, Term, numbered, text::Writing};
use crate::target::Arch;

#[derive(Debug)]
pub struct Riscv {
    pub word: u8,
}

const GENERAL: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "s2",
    "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
];

const FLOATS: [&str; 32] = [
    "ft0", "ft1", "ft2", "ft3", "ft4", "ft5", "ft6", "ft7", "fs0", "fs1", "fa0", "fa1", "fa2", "fa3", "fa4", "fa5",
    "fa6", "fa7", "fs2", "fs3", "fs4", "fs5", "fs6", "fs7", "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
];

/// The kinds of a fence, and how a float is rounded.
const WORDS: &[&str] = &[
    "r", "w", "rw", "i", "o", "io", "ir", "or", "iw", "ow", "irw", "orw", "ior", "iow", "iorw", "rne", "rtz", "rdn",
    "rup", "rmm", "dyn",
];

impl Isa for Riscv {
    fn name(&self) -> &'static str {
        if self.word == 4 { "riscv32" } else { "riscv64" }
    }

    fn arch(&self) -> Arch {
        if self.word == 4 { Arch::Riscv32 } else { Arch::Riscv64 }
    }

    fn word(&self) -> u64 {
        self.word.into()
    }

    fn register(&self, name: &str) -> Option<Reg> {
        let named = |names: &[&str]| names.iter().position(|&own| own == name).map(|index| index as u8);
        let general = named(&GENERAL)
            .or((name == "fp").then_some(8))
            .or(numbered(name, "x", 32));
        if let Some(number) = general {
            return Some(Reg::new(Bank::General, number, self.word));
        }
        if let Some(number) = named(&FLOATS).or(numbered(name, "f", 32)) {
            return Some(Reg::new(Bank::Vector, number, 8));
        }
        numbered(name, "v", 32).map(|number| Reg::new(Bank::Other, number, 16))
    }

    fn kept(&self, reg: Reg) -> Option<Kept> {
        match (reg.bank, reg.first) {
            (Bank::General, 0) => Some(Kept::Zero),
            (Bank::General, 2) => Some(Kept::Stack),
            (Bank::General, 3 | 4) => Some(Kept::Platform),
            (Bank::General, 8) => Some(Kept::Frame),
            _ => None,
        }
    }

    fn free(&self, bank: Bank) -> &'static [u8] {
        match bank {
            Bank::General => &[
                15, 14, 13, 12, 11, 10, 16, 17, 5, 6, 7, 28, 29, 30, 31, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
            ],
            Bank::Vector => &[
                15, 14, 13, 12, 11, 10, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30, 31, 8, 9, 18, 19, 20, 21, 22, 23,
                24, 25, 26, 27,
            ],
            Bank::Other => &[],
        }
    }

    fn view(&self, reg: Reg, _: u64) -> String {
        let names = if reg.bank == Bank::Vector { &FLOATS } else { &GENERAL };
        names[reg.first as usize].to_string()
    }

    fn is_word(&self, name: &str) -> bool {
        WORDS.contains(&name)
    }

    fn has_more_words(&self) -> bool {
        true
    }

    fn hidden(&self, inst: &Inst, _: &mut dyn FnMut(&Operand) -> Option<u64>) -> &'static [&'static str] {
        match (inst.mnemonic.as_str(), inst.operands.len()) {
            ("call", 1) | ("jal" | "jalr", 1) => &["ra"],
            _ => &[],
        }
    }

    fn leaves(&self, inst: &Inst) -> bool {
        let to_zero = || match inst.operands.first() {
            Some(Operand::Part(Part::Reg(reg, _))) => self.kept(*reg) == Some(Kept::Zero),
            _ => false,
        };
        match inst.mnemonic.as_str() {
            "ret" | "j" | "jr" | "tail" | "mret" | "sret" | "uret" | "unimp" => true,
            "jal" | "jalr" => to_zero(),
            _ => false,
        }
    }

    fn takes_name(&self, _: &Inst) -> bool {
        true
    }

    fn has_address(&self, terms: &[Term]) -> bool {
        let Some((base, rest)) = terms.split_first() else { return false };
        let is_offset = |term: &Term| matches!(term.part, Part::Number(_) | Part::Value(_));
        matches!(base.part, Part::Reg(..) | Part::Chosen(_))
            && !base.is_minus
            && base.scale.is_none()
            && rest.iter().all(is_offset)
    }

    fn write(&self, to: &mut Writing, operand: &Operand) {
        let Operand::Mem(Mem { terms, .. }) = operand else { return to.plain(operand, "") };
        let (others, offset) = to.sum(terms);
        to.push(&format!("{}(", offset.unwrap_or(0)));
        for term in others {
            to.part(&term.part, "");
        }
        to.push(")");
    }
}
