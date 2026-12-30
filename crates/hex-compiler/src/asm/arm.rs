//! `aarch64` and `arm`. Both write a number after `#`, and an address with commas.

use super::{Bank, Inst, Isa, Kept, Mem, Operand, Part, Reg, Term, numbered, text::Writing};
use crate::target::Arch;

#[derive(Debug)]
pub struct Aarch64;

#[derive(Debug)]
pub struct Arm;

/// What a program may well have a name for: conditions, shifts, extensions, and the kinds of a
/// barrier.
const WORDS: &[&str] = &[
    "eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv", "lsl",
    "lsr", "asr", "ror", "rrx", "msl", "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx", "sy", "st",
    "ld", "ish", "ishst", "ishld", "nsh", "nshst", "nshld", "osh", "oshst", "oshld",
];

fn is_general(part: &Part) -> bool {
    matches!(part, Part::Reg(..) | Part::Chosen(_))
}

/// `[base]`, `[base + offset]`, or `[base + (index * scale)]`
fn has_address(terms: &[Term], may_take: bool) -> bool {
    let Some((base, rest)) = terms.split_first() else { return false };
    let is_base = is_general(&base.part) && !base.is_minus && base.scale.is_none();
    let is_index = |term: &Term| is_general(&term.part) && (may_take || !term.is_minus);
    let is_offset = |term: &Term| matches!(term.part, Part::Number(_) | Part::Value(_));
    is_base && (rest.iter().all(is_offset) || matches!(rest, [index] if is_index(index)))
}

fn write(to: &mut Writing, operand: &Operand) {
    let Operand::Mem(Mem { terms, writeback, .. }) = operand else { return to.plain(operand, "#") };
    let (others, offset) = to.sum(terms);
    to.push("[");
    for (index, term) in others.iter().enumerate() {
        if index > 0 {
            to.push(if term.is_minus { ", -" } else { ", " });
        }
        to.part(&term.part, "");
        if let Some(scale) = &term.scale {
            match to.number(scale) {
                Some(1) => {}
                Some(scale) if (scale > 0) && (scale.count_ones() == 1) => {
                    to.push(&format!(", lsl #{}", scale.trailing_zeros()));
                }
                // The assembler says that there is no such shift.
                _ => {
                    to.push(", lsl ");
                    to.part(scale, "#");
                }
            }
        }
    }
    if let Some(offset) = offset {
        to.push(&format!(", #{offset}"));
    }
    to.push(if *writeback { "]!" } else { "]" });
}

const X30: u8 = 30;

/// `sp` and the zero register are one number, which an instruction takes as either.
const A64_SP: Reg = Reg::new(Bank::Other, 0, 8);
const A64_ZERO: Reg = Reg::new(Bank::Other, 1, 8);

impl Isa for Aarch64 {
    fn name(&self) -> &'static str {
        "aarch64"
    }

    fn arch(&self) -> Arch {
        Arch::Aarch64
    }

    fn word(&self) -> u64 {
        8
    }

    fn register(&self, name: &str) -> Option<Reg> {
        for (start, bytes) in [("x", 8), ("w", 4)] {
            if let Some(number) = numbered(name, start, 31) {
                return Some(Reg::new(Bank::General, number, bytes));
            }
        }
        for (start, bytes) in [("v", 16), ("q", 16), ("d", 8), ("s", 4), ("h", 2), ("b", 1)] {
            if let Some(number) = numbered(name, start, 32) {
                return Some(Reg::new(Bank::Vector, number, bytes));
            }
        }
        match name {
            "lr" => Some(Reg::new(Bank::General, X30, 8)),
            "fp" => Some(Reg::new(Bank::General, 29, 8)),
            "sp" | "wsp" => Some(A64_SP),
            "xzr" | "wzr" => Some(A64_ZERO),
            _ => None,
        }
    }

    fn kept(&self, reg: Reg) -> Option<Kept> {
        match reg {
            A64_SP => Some(Kept::Stack),
            A64_ZERO => Some(Kept::Zero),
            Reg { bank: Bank::General, first: 29, .. } => Some(Kept::Frame),
            _ => None,
        }
    }

    fn free(&self, bank: Bank) -> &'static [u8] {
        match bank {
            Bank::General => &[
                9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
            ],
            Bank::Vector => &[
                0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11,
                12, 13, 14, 15,
            ],
            Bank::Other => &[],
        }
    }

    fn view(&self, reg: Reg, bytes: u64) -> String {
        let letter = match (reg.bank, bytes) {
            (Bank::Vector, 16) => 'v',
            (Bank::Vector, 8) => 'd',
            (Bank::Vector, _) => 's',
            (_, 8) => 'x',
            _ => 'w',
        };
        format!("{letter}{}", reg.first)
    }

    fn in_c(&self, reg: Reg) -> Vec<String> {
        vec![format!(
            "{}{}",
            if reg.bank == Bank::Vector { 'v' } else { 'x' },
            reg.first
        )]
    }

    fn is_word(&self, name: &str) -> bool {
        WORDS.contains(&name)
    }

    fn has_more_words(&self) -> bool {
        true
    }

    fn hidden(&self, inst: &Inst, _: &mut dyn FnMut(&Operand) -> Option<u64>) -> &'static [&'static str] {
        match inst.mnemonic.as_str() {
            "bl" | "blr" | "blraa" | "blrab" | "blraaz" | "blrabz" => &["x30"],
            _ => &[],
        }
    }

    fn leaves(&self, inst: &Inst) -> bool {
        matches!(
            inst.mnemonic.as_str(),
            "ret"
                | "retaa"
                | "retab"
                | "b"
                | "br"
                | "braa"
                | "brab"
                | "braaz"
                | "brabz"
                | "eret"
                | "eretaa"
                | "eretab"
                | "udf"
        )
    }

    fn takes_name(&self, _: &Inst) -> bool {
        true
    }

    fn has_address(&self, terms: &[Term]) -> bool {
        let is_sp = |term: &Term| matches!(term.part, Part::Reg(A64_SP, _));
        has_address(terms, false) && !terms.iter().skip(1).any(is_sp)
    }

    fn write(&self, to: &mut Writing, operand: &Operand) {
        write(to, operand);
    }
}

const SP: u8 = 13;
const PC: Reg = Reg::new(Bank::General, 15, 4);

impl Isa for Arm {
    fn name(&self) -> &'static str {
        "arm"
    }

    fn arch(&self) -> Arch {
        Arch::Arm
    }

    fn word(&self) -> u64 {
        4
    }

    fn register(&self, name: &str) -> Option<Reg> {
        let general = |number| Some(Reg::new(Bank::General, number, 4));
        if let Some(number) = numbered(name, "r", 16) {
            return general(number);
        }
        match name {
            "sb" => return general(9),
            "sl" => return general(10),
            "fp" => return general(11),
            "ip" => return general(12),
            "sp" => return general(SP),
            "lr" => return general(14),
            "pc" => return general(15),
            _ => {}
        }
        // The first 32 units are `s0` to `s31`, and two make a `d` register.
        for (start, count, end) in [("s", 1, 32), ("d", 2, 32), ("q", 4, 16)] {
            if let Some(number) = numbered(name, start, end) {
                let first = number * count;
                return Some(Reg { bank: Bank::Vector, first, count, bytes: count * 4 });
            }
        }
        None
    }

    fn kept(&self, reg: Reg) -> Option<Kept> {
        match reg {
            PC => Some(Kept::Counter),
            Reg { bank: Bank::General, first: SP, .. } => Some(Kept::Stack),
            _ => None,
        }
    }

    fn free(&self, bank: Bank) -> &'static [u8] {
        match bank {
            // Short instructions take only the first eight. C may have the frame in `r7`
            // or `r11`.
            Bank::General => &[0, 1, 2, 3, 4, 5, 6, 12, 14, 8, 9, 10],
            // Of two units each, for a value of either size
            Bank::Vector => &[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30],
            Bank::Other => &[],
        }
    }

    fn view(&self, reg: Reg, bytes: u64) -> String {
        match (reg.bank, reg.first) {
            (Bank::Vector, first) if bytes == 8 => format!("d{}", first / 2),
            (Bank::Vector, first) => format!("s{first}"),
            (_, SP) => "sp".to_string(),
            (_, 14) => "lr".to_string(),
            (_, 15) => "pc".to_string(),
            (_, first) => format!("r{first}"),
        }
    }

    fn in_c(&self, reg: Reg) -> Vec<String> {
        match (reg.bank, reg.count) {
            (Bank::Vector, 1) => vec![format!("s{}", reg.first)],
            (Bank::Vector, count) => (0..(count / 2))
                .map(|half| format!("d{}", (reg.first / 2) + half))
                .collect(),
            _ => vec![self.view(reg, 4)],
        }
    }

    fn is_word(&self, name: &str) -> bool {
        WORDS.contains(&name)
    }

    fn has_more_words(&self) -> bool {
        true
    }

    fn hidden(&self, inst: &Inst, _: &mut dyn FnMut(&Operand) -> Option<u64>) -> &'static [&'static str] {
        match inst.mnemonic.as_str() {
            "bl" | "blx" => &["lr"],
            _ => &[],
        }
    }

    fn leaves(&self, inst: &Inst) -> bool {
        let name = inst.mnemonic.as_str();
        let name = name.strip_suffix(".n").or(name.strip_suffix(".w")).unwrap_or(name);
        // One with a condition, as `popeq` has, may go on to what comes after it.
        match name {
            "b" | "bx" | "bxj" | "eret" | "rfeia" | "rfedb" | "udf" => true,
            "pop" | "ldr" | "mov" | "movs" | "add" | "sub" | "subs" | "ldm" | "ldmia" | "ldmfd" | "ldmdb" | "ldmea" => {
                inst.sets(PC)
            }
            _ => false,
        }
    }

    fn takes_name(&self, _: &Inst) -> bool {
        true
    }

    fn has_address(&self, terms: &[Term]) -> bool {
        has_address(terms, true)
    }

    fn write(&self, to: &mut Writing, operand: &Operand) {
        write(to, operand);
    }
}
