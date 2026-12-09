//! The assembler every generated function is written through. Instructions
//! are appended to a function's own buffer, which starts at a known
//! address in the module's code, and jumps name labels whose addresses are
//! filled in when the function is finished. Code whose content depends on
//! what comes after it is written later and moved into a gap left for it
//! (`gap`, `fill`). A shape id is loaded only with `shape`, which notes where,
//! so linking can give it the id of the merged shape table
//! (`hex_link::Unit`).
//!
//! A label is made with the one `Pending` that binds it, so no label is
//! bound twice; a label jumped to but never bound is an internal error that
//! `finish` returns.
//!
//! Jump targets are absolute addresses in the module's code. `JMP` holds
//! its target in the instruction's 24-bit field; compare-and-branch
//! instructions and jump tables hold full words. Conditional jumps on a
//! `bool` use `JNE value, zero`, never `JMP_T`/`JMP_F`, whose 16-bit target
//! field would cap a module at 65536 instructions.

use hex_link::{ShapeId, load_shape};
use hex_vm::{Instruction, JTABLE_MAX, Opcode, Reg, encode_abc, encode_ax, inst, jtable, loadi, loadw};

use super::errors::Limit;

/// A position in the function's code, bound once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Label(u32);

/// The right to bind a label, given with it and taken by `bind`.
#[must_use = "a label jumped to must be bound"]
#[derive(Debug)]
pub struct Pending(Label);

/// A place in the code, left for code written later (`fill`).
#[must_use = "a gap is filled or nothing is moved into it"]
#[derive(Debug)]
pub struct Gap(usize);

/// The code being written for a gap: everything from `from` on moves into
/// the gap when `fill` ends.
#[must_use = "the code written for a gap is moved into it by `end_fill`"]
#[derive(Debug)]
pub struct Fill {
    gap: usize,
    from: usize,
}

/// Where a label's address goes once it is known.
enum Fixup {
    /// The 24-bit target field of the `JMP` at this index.
    Jump(usize),
    /// The whole word at this index.
    Word(usize),
}

/// The cases of a jump table: at most `JTABLE_MAX`, as many as a `JTABLE`
/// counts.
pub struct Cases<'l>(&'l [Label]);

impl<'l> Cases<'l> {
    pub fn new(cases: &'l [Label]) -> Option<Cases<'l>> {
        (cases.len() <= JTABLE_MAX).then_some(Cases(cases))
    }
}

/// Why a function's code cannot be finished.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmError {
    /// The code ends past the module's code limit.
    TooLarge,
    /// A label is jumped to but never bound.
    Unbound,
}

/// The largest immediate `LOADI` holds.
const LOADI_MAX: i64 = 32767;

pub struct Asm {
    /// The module address of `code[0]`.
    base: u32,
    pub code: Vec<Instruction>,
    /// Each label's index in `code`, once bound.
    labels: Vec<Option<u32>>,
    fixups: Vec<(Fixup, Label)>,
    /// The index in `code` of each `load_shape`.
    shapes: Vec<usize>,
}

/// A finished function: its code, and the module address of each shape id
/// it loads.
pub struct Assembled {
    pub code: Vec<Instruction>,
    pub shape_sites: Vec<u32>,
}

impl Asm {
    /// An empty function that will start at module address `base`.
    pub fn new(base: u32) -> Asm {
        Asm {
            base,
            code: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            shapes: Vec::new(),
        }
    }

    /// A new label, and the `Pending` that binds it.
    pub fn label(&mut self) -> (Label, Pending) {
        let label = Label(self.labels.len() as u32);
        self.labels.push(None);
        (label, Pending(label))
    }

    /// Makes the pending label name the next instruction.
    pub fn bind(&mut self, pending: Pending) {
        let at = self.code.len() as u32;
        if let Some(slot) = self.labels.get_mut(pending.0.0 as usize) {
            *slot = Some(at);
        }
    }

    pub fn op(&mut self, instruction: Instruction) {
        self.code.push(instruction);
    }

    pub fn ops(&mut self, instructions: &[Instruction]) {
        self.code.extend_from_slice(instructions);
    }

    /// Jumps to `target`.
    pub fn jmp(&mut self, target: Label) {
        self.fixups.push((Fixup::Jump(self.code.len()), target));
        self.code.push(encode_ax(Opcode::JMP, 0));
    }

    /// A compare-and-branch such as `JEQ a, b` to `target`.
    pub fn branch(&mut self, op: Opcode, a: Reg, b: Reg, target: Label) {
        self.code.push(encode_abc(op, 0, a, b));
        self.fixups.push((Fixup::Word(self.code.len()), target));
        self.code.push(0);
    }

    /// Jumps to `cases[value]`, or to `default` when `value` is past the
    /// last case.
    pub fn table(&mut self, value: Reg, default: Label, cases: Cases<'_>) {
        // `Cases` holds at most `JTABLE_MAX`, which the count field holds.
        self.code.push(jtable(value, cases.0.len() as Instruction));
        for &target in std::iter::once(&default).chain(cases.0) {
            self.fixups.push((Fixup::Word(self.code.len()), target));
            self.code.push(0);
        }
    }

    /// Writes the 64-bit constant `value` to `dst`, in one word when it
    /// fits `LOADI` and in three otherwise.
    pub fn konst(&mut self, dst: Reg, value: u64) {
        let signed = value as i64;
        if (-LOADI_MAX..=LOADI_MAX).contains(&signed) {
            self.op(loadi(dst, signed));
        } else {
            self.ops(&loadw(dst, value));
        }
    }

    /// Writes the id of the shape `shape` of the unit's table to `dst`.
    pub fn shape(&mut self, dst: Reg, shape: ShapeId) {
        self.shapes.push(self.code.len());
        self.ops(&load_shape(dst, shape));
    }

    /// Leaves a gap at the next instruction, for code written later.
    pub fn gap(&mut self) -> Gap {
        Gap(self.code.len())
    }

    /// Starts the code that goes into `gap`.
    pub fn begin_fill(&mut self, gap: Gap) -> Fill {
        Fill { gap: gap.0, from: self.code.len() }
    }

    /// Moves the code written since `fill` began into its gap, before the
    /// code that was written between the gap and the fill. Labels, jumps
    /// and shape loads move with the code they belong to: a label bound at
    /// an index below the fill's start belongs to the code before it.
    pub fn end_fill(&mut self, fill: Fill) {
        // Code is only ever added, and the gap was left before the fill
        // began, so `gap <= from <= len`.
        let Fill { gap: to, from } = fill;
        let moved = self.code.len() - from;
        // Where the instruction at index `at` ends up.
        let place = |at: usize| -> usize {
            if at < to {
                at
            } else if at < from {
                at + moved
            } else {
                to + (at - from)
            }
        };
        for slot in self.labels.iter_mut().flatten() {
            *slot = place(*slot as usize) as u32;
        }
        for (fixup, _) in &mut self.fixups {
            match fixup {
                Fixup::Jump(at) | Fixup::Word(at) => *at = place(*at),
            }
        }
        for at in &mut self.shapes {
            *at = place(*at);
        }
        self.code[to..].rotate_right(moved);
    }

    /// The function's code with every jump target filled in, and where it
    /// loads shape ids; `TooLarge` when it ends past the module's code
    /// limit, so every target fits a `JMP`'s 24 bits.
    pub fn finish(mut self) -> Result<Assembled, AsmError> {
        let end = u64::from(self.base) + (self.code.len() as u64);
        if end > Limit::Code.max() {
            return Err(AsmError::TooLarge);
        }
        for (fixup, label) in std::mem::take(&mut self.fixups) {
            let Some(&Some(index)) = self.labels.get(label.0 as usize) else {
                return Err(AsmError::Unbound);
            };
            // Below `end`, so within 24 bits.
            let target = self.base + index;
            match fixup {
                Fixup::Jump(at) => self.code[at] = encode_ax(inst::op(self.code[at]), target),
                Fixup::Word(at) => self.code[at] = target,
            }
        }
        let shape_sites = self.shapes.iter().map(|&at| self.base + (at as u32)).collect();
        Ok(Assembled { code: self.code, shape_sites })
    }
}

#[cfg(test)]
mod tests {
    use hex_vm::{Opcode, inst, loadi};

    use super::{Asm, AsmError, Cases};
    use crate::codegen::errors::Limit;

    #[test]
    fn filled_gaps_take_their_labels_and_jumps_along() {
        let mut asm = Asm::new(10);
        asm.op(loadi(0, 1));
        let gap = asm.gap();
        let (body, body_at) = asm.label();
        asm.bind(body_at);
        asm.op(loadi(0, 2));
        let fill = asm.begin_fill(gap);
        let (entry, entry_at) = asm.label();
        asm.bind(entry_at);
        asm.jmp(body);
        asm.end_fill(fill);
        asm.jmp(entry);
        let code = asm.finish().expect("the function is finished").code;
        // `loadi 1`, the entry's jump to the body, the body, its jump back.
        assert_eq!(inst::ax(code[1]), 12);
        assert_eq!(inst::op(code[2]), Opcode::LOADI);
        assert_eq!(inst::ax(code[3]), 11);
    }

    #[test]
    fn code_past_the_module_limit_is_refused() {
        let start = (Limit::Code.max() - 1) as u32;
        let mut asm = Asm::new(start);
        asm.op(loadi(0, 1));
        assert!(asm.finish().is_ok());
        let mut asm = Asm::new(start);
        asm.op(loadi(0, 1));
        asm.op(loadi(0, 2));
        assert_eq!(asm.finish().err(), Some(AsmError::TooLarge));
    }

    #[test]
    fn a_label_never_bound_is_an_error() {
        let mut asm = Asm::new(0);
        let (label, _pending) = asm.label();
        asm.jmp(label);
        assert_eq!(asm.finish().err(), Some(AsmError::Unbound));
    }

    #[test]
    fn jump_tables_hold_as_many_cases_as_their_count_field() {
        let mut asm = Asm::new(0);
        let (label, _pending) = asm.label();
        let cases = vec![label; hex_vm::JTABLE_MAX + 1];
        assert!(Cases::new(&cases[..hex_vm::JTABLE_MAX]).is_some());
        assert!(Cases::new(&cases).is_none());
    }
}
