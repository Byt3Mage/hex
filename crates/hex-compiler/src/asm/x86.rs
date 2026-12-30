//! `x86_64`, as Intel writes it.

use super::{Bank, Block, Inst, Isa, Kept, LineKind, Operand, Part, Reg, Term, numbered, text::Writing};
use crate::target::Arch;

#[derive(Debug)]
pub struct X86_64;

/// The names of the first eight, for 8, 4, 2, and 1 bytes.
const NAMES: [[&str; 4]; 8] = [
    ["rax", "eax", "ax", "al"],
    ["rcx", "ecx", "cx", "cl"],
    ["rdx", "edx", "dx", "dl"],
    ["rbx", "ebx", "bx", "bl"],
    ["rsp", "esp", "sp", "spl"],
    ["rbp", "ebp", "bp", "bpl"],
    ["rsi", "esi", "si", "sil"],
    ["rdi", "edi", "di", "dil"],
];

/// The second byte of the first four.
const HIGH: [&str; 4] = ["ah", "ch", "dh", "bh"];

const RSP: u8 = 4;
const RBP: u8 = 5;

/// The first of `Bank::Other` is where the next instruction is.
const RIP: Reg = Reg::new(Bank::Other, 0, 8);

const OTHER: &[&str] = &["cs", "ds", "es", "fs", "gs", "ss", "st"];

/// Of so many bytes, in the way that an address says it.
fn width(bytes: u64) -> &'static str {
    match bytes {
        1 => "byte ptr ",
        2 => "word ptr ",
        4 => "dword ptr ",
        6 => "fword ptr ",
        8 => "qword ptr ",
        10 => "tbyte ptr ",
        16 => "xmmword ptr ",
        32 => "ymmword ptr ",
        64 => "zmmword ptr ",
        // The assembler says that the instruction has no such access.
        _ => "",
    }
}

impl Isa for X86_64 {
    fn name(&self) -> &'static str {
        "x86_64"
    }

    fn arch(&self) -> Arch {
        Arch::X86_64
    }

    fn word(&self) -> u64 {
        8
    }

    fn register(&self, name: &str) -> Option<Reg> {
        for (index, names) in NAMES.iter().enumerate() {
            if let Some(size) = names.iter().position(|&own| own == name) {
                return Some(Reg::new(Bank::General, index as u8, 8 >> size));
            }
        }
        if let Some(index) = HIGH.iter().position(|&own| own == name) {
            return Some(Reg::new(Bank::General, index as u8, 1));
        }
        for (end, bytes) in [("", 8), ("d", 4), ("w", 2), ("b", 1)] {
            let number = name.strip_suffix(end).and_then(|name| numbered(name, "r", 16));
            if let Some(number) = number.filter(|&number| number >= 8) {
                return Some(Reg::new(Bank::General, number, bytes));
            }
        }
        for (start, bytes) in [("xmm", 16), ("ymm", 32), ("zmm", 64)] {
            if let Some(number) = numbered(name, start, 32) {
                return Some(Reg::new(Bank::Vector, number, bytes));
            }
        }
        if (name == "rip") || (name == "eip") {
            return Some(RIP);
        }
        if let Some(index) = OTHER.iter().position(|&own| own == name) {
            return Some(Reg::new(Bank::Other, index as u8 + 1, 8));
        }
        for (start, first, end) in [
            ("k", 16, 8),
            ("mm", 32, 8),
            ("cr", 48, 16),
            ("dr", 64, 16),
            ("bnd", 80, 4),
        ] {
            if let Some(number) = numbered(name, start, end) {
                return Some(Reg::new(Bank::Other, first + number, 8));
            }
        }
        None
    }

    fn kept(&self, reg: Reg) -> Option<Kept> {
        match (reg.bank, reg.first) {
            (Bank::General, RSP) => Some(Kept::Stack),
            (Bank::General, RBP) => Some(Kept::Frame),
            _ if reg == RIP => Some(Kept::Counter),
            _ => None,
        }
    }

    fn free(&self, bank: Bank) -> &'static [u8] {
        match bank {
            Bank::General => &[0, 1, 2, 6, 7, 8, 9, 10, 11, 3, 12, 13, 14, 15],
            Bank::Vector => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            Bank::Other => &[],
        }
    }

    fn view(&self, reg: Reg, bytes: u64) -> String {
        let number = reg.first;
        match reg.bank {
            Bank::Vector => format!("xmm{number}"),
            _ if number < 8 => NAMES[number as usize][3 - bytes.max(1).ilog2().min(3) as usize].to_string(),
            _ => {
                let end = match bytes {
                    1 => "b",
                    2 => "w",
                    4 => "d",
                    _ => "",
                };
                format!("r{number}{end}")
            }
        }
    }

    fn in_c(&self, reg: Reg) -> Vec<String> {
        // C uses no others without a feature that a program cannot turn on yet, and does not
        // take their names.
        match (reg.bank == Bank::Vector) && (reg.first > 15) {
            true => Vec::new(),
            false => vec![self.view(reg, 8)],
        }
    }

    fn is_word(&self, _: &str) -> bool {
        false
    }

    fn has_more_words(&self) -> bool {
        false
    }

    fn hidden(&self, inst: &Inst, bytes: &mut dyn FnMut(&Operand) -> Option<u64>) -> &'static [&'static str] {
        let repeats = inst.prefixes.iter().any(|prefix| prefix.starts_with("rep"));
        let has_none = inst.operands.is_empty();
        match inst.mnemonic.as_str() {
            "syscall" => &["rcx", "r11"],
            "cpuid" => &["rax", "rbx", "rcx", "rdx"],
            "rdtscp" => &["rax", "rcx", "rdx"],
            "rdtsc" | "rdmsr" | "rdpmc" | "xgetbv" | "rdpkru" | "cmpxchg8b" | "cmpxchg16b" => &["rax", "rdx"],
            "mul" | "div" | "idiv" | "imul" => match inst.only().map(bytes) {
                None => &[],
                Some(Some(1)) => &["rax"],
                Some(_) => &["rax", "rdx"],
            },
            "cwd" | "cdq" | "cqo" => &["rdx"],
            "cmpxchg" | "cbw" | "cwde" | "cdqe" | "lahf" | "xlatb" | "xbegin" => &["rax"],
            "loop" | "loope" | "loopz" | "loopne" | "loopnz" | "pcmpestri" | "pcmpistri" | "vpcmpestri"
            | "vpcmpistri" => &["rcx"],
            "pcmpestrm" | "pcmpistrm" | "vpcmpestrm" | "vpcmpistrm" => &["xmm0"],
            // `movsd` and `cmpsd` with operands are of floats.
            "movsb" | "movsw" | "movsd" | "movsq" | "cmpsb" | "cmpsw" | "cmpsd" | "cmpsq" if has_none => {
                if repeats {
                    &["rcx", "rsi", "rdi"]
                } else {
                    &["rsi", "rdi"]
                }
            }
            "stosb" | "stosw" | "stosd" | "stosq" | "scasb" | "scasw" | "scasd" | "scasq" | "insb" | "insw"
            | "insd" => {
                if repeats {
                    &["rcx", "rdi"]
                } else {
                    &["rdi"]
                }
            }
            "lodsb" | "lodsw" | "lodsd" | "lodsq" => {
                if repeats {
                    &["rax", "rcx", "rsi"]
                } else {
                    &["rax", "rsi"]
                }
            }
            "outsb" | "outsw" | "outsd" => {
                if repeats {
                    &["rcx", "rsi"]
                } else {
                    &["rsi"]
                }
            }
            _ => &[],
        }
    }

    fn leaves(&self, inst: &Inst) -> bool {
        matches!(
            inst.mnemonic.as_str(),
            "ret"
                | "retf"
                | "retfq"
                | "jmp"
                | "iret"
                | "iretd"
                | "iretq"
                | "sysret"
                | "sysretq"
                | "sysexit"
                | "sysexitq"
                | "ud2"
        )
    }

    fn takes_name(&self, inst: &Inst) -> bool {
        let name = inst.mnemonic.as_str();
        name.starts_with('j') || name.starts_with("loop") || (name == "call") || (name == "xbegin")
    }

    fn has_address(&self, terms: &[Term]) -> bool {
        let regs = terms
            .iter()
            .filter(|term| matches!(term.part, Part::Reg(..) | Part::Chosen(_)));
        (regs.clone().count() <= 2) && regs.into_iter().all(|term| !term.is_minus)
    }

    fn has_width(&self) -> bool {
        true
    }

    fn write(&self, to: &mut Writing, operand: &Operand) {
        let Operand::Mem(mem) = operand else { return to.plain(operand, "") };
        if let Some(own) = mem.width {
            to.push(width(to.width(own)));
        }
        if let Some(segment) = &mem.segment {
            to.push(segment);
            to.push(":");
        }
        to.push("[");
        let (terms, offset) = to.sum(&mem.terms);
        for (index, term) in terms.iter().enumerate() {
            if index > 0 {
                to.push(" + ");
            }
            to.part(&term.part, "");
            if let Some(scale) = &term.scale {
                to.push("*");
                to.part(scale, "");
            }
        }
        match offset {
            Some(offset) if terms.is_empty() => to.push(&offset.to_string()),
            Some(offset) if offset < 0 => to.push(&format!(" - {}", offset.unsigned_abs())),
            Some(offset) => to.push(&format!(" + {offset}")),
            None => {}
        }
        to.push("]");
        if let Some(broadcast) = &mem.broadcast {
            to.push(&format!("{{{broadcast}}}"));
        }
        if let Some(mask) = &mem.mask {
            to.push(mask);
        }
    }
}

/// Whether `block` may write below where the stack pointer is at its start.
pub fn moves_stack(block: &Block) -> bool {
    let is_stack = |reg: &Reg| (reg.bank == Bank::General) && (reg.first == RSP);
    block.named.iter().any(is_stack)
        || block.lines.iter().any(|line| match &line.kind {
            LineKind::Inst(inst) => {
                let name = inst.mnemonic.as_str();
                name.starts_with("push")
                    || (name.starts_with("pop") && (name != "popcnt"))
                    || matches!(name, "call" | "enter" | "leave")
            }
            LineKind::Label(_) => false,
        })
}
