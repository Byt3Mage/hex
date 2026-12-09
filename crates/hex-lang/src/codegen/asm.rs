//! The assembler every generated function is written through. Instructions
//! are appended to a function's own buffer, which starts at a known
//! address in the module's code, and jumps name labels whose addresses are
//! filled in when the function is finished. Code written last can be moved
//! earlier with `move_to`, for parts whose content depends on what comes
//! after them. A shape id is loaded only with `shape`, which notes where,
//! so linking can give it the id of the merged shape table
//! (`hex_link::Unit`).
//!
//! Jump targets are absolute addresses in the module's code. `JMP` holds
//! its target in the instruction's 24-bit field; compare-and-branch
//! instructions and jump tables hold full words. Conditional jumps on a
//! `bool` use `JNE value, zero`, never `JMP_T`/`JMP_F`, whose 16-bit target
//! field would cap a module at 65536 instructions.

use hex_link::{ShapeId, load_shape};
use hex_vm::{Instruction, Opcode, Reg, encode_abc, encode_ax, inst, jtable, loadi, loadw};

/// A position in the function's code, bound once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Label(u32);

/// Where a label's address goes once it is known.
enum Fixup {
    /// The 24-bit target field of the `JMP` at this index.
    Jump(usize),
    /// The whole word at this index.
    Word(usize),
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
    pub fn new(base: usize) -> Asm {
        Asm {
            base: u32::try_from(base).expect("module code fits 32-bit addresses"),
            code: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            shapes: Vec::new(),
        }
    }

    /// The module address of the next instruction.
    pub fn pc(&self) -> u32 {
        self.base + (self.code.len() as u32)
    }

    pub fn label(&mut self) -> Label {
        self.labels.push(None);
        Label((self.labels.len() - 1) as u32)
    }

    /// Makes `label` name the next instruction.
    pub fn bind(&mut self, label: Label) {
        let slot = &mut self.labels[label.0 as usize];
        assert!(slot.is_none(), "a label is bound once");
        *slot = Some(self.code.len() as u32);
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
    pub fn table(&mut self, value: Reg, default: Label, cases: &[Label]) {
        self.code.push(jtable(value, cases.len() as Instruction));
        for &target in std::iter::once(&default).chain(cases) {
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

    /// The index in `code` of the next instruction, for `move_to`.
    pub fn at(&self) -> usize {
        self.code.len()
    }

    /// Moves the code from index `from` to the end so that it starts at
    /// index `to` instead, before the code that was at `to..from`. Labels,
    /// jumps and shape loads move with the code they belong to: a label bound at an
    /// index below `from` belongs to the code before it, so no label may be
    /// bound at `from` before the moved code is written.
    pub fn move_to(&mut self, from: usize, to: usize) {
        assert!(to <= from, "code moves earlier");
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
    /// loads shape ids.
    pub fn finish(mut self) -> Assembled {
        for (fixup, label) in std::mem::take(&mut self.fixups) {
            let index = self.labels[label.0 as usize].expect("every label used is bound");
            let target = self.base + index;
            match fixup {
                Fixup::Jump(at) => {
                    assert!(target < (1 << 24), "jump targets fit the 24-bit field");
                    self.code[at] = encode_ax(inst::op(self.code[at]), target);
                }
                Fixup::Word(at) => self.code[at] = target,
            }
        }
        let shape_sites = self.shapes.iter().map(|&at| self.base + (at as u32)).collect();
        Assembled { code: self.code, shape_sites }
    }
}
