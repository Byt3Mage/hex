//! Checks and terminators.
//!
//! A check that fails jumps to the function's code for its trap, which
//! throws the trap's code. A `bool` decides a branch by comparing it with
//! the `zero` register. A `Switch` over a dense range of values is a jump
//! table on the value minus the smallest case; any other is a chain of
//! comparisons.

use hex_vm::{Opcode, throw, unreachable};

use super::{FnGen, loc::Loc};
use crate::{
    codegen::{abi::Pass, asm::Label},
    mir::{Local, Operand, Terminator, Trap},
};

/// A jump table is used when it would have at most this many entries per
/// case.
const DENSITY: u64 = 3;

impl FnGen<'_, '_> {
    /// Traps with `trap` unless `cond` is `expected`.
    pub fn check(&mut self, cond: &Operand, expected: bool, trap: Trap) {
        let reg = self.operand_reg(cond);
        let zero = self.frame.zero;
        let fail = self.trap_label(trap);
        // `expected` true: fail when equal to 0; false: fail when not.
        let op = if expected { Opcode::JEQ } else { Opcode::JNE };
        self.asm.branch(op, reg, zero, fail);
    }

    /// Ends a block; `next` is the label of the block written after it.
    pub fn terminator(&mut self, term: &Terminator, next: Option<Label>) {
        match term {
            Terminator::Goto(target) => {
                let target = self.block_label(*target);
                self.goto(target, next);
            }
            Terminator::If { cond, then, otherwise } => {
                let reg = self.operand_reg(cond);
                let zero = self.frame.zero;
                let (then, otherwise) = (self.block_label(*then), self.block_label(*otherwise));
                self.asm.branch(Opcode::JNE, reg, zero, then);
                self.goto(otherwise, next);
            }
            Terminator::Switch { value, cases, otherwise } => {
                let reg = self.operand_reg(value);
                let otherwise = self.block_label(*otherwise);
                let cases: Vec<(u64, Label)> = cases
                    .iter()
                    .map(|&(bits, block)| (bits, self.block_label(block)))
                    .collect();
                self.switch(reg, &cases, otherwise);
                self.goto(otherwise, next);
            }
            Terminator::Return => self.ret(next),
            Terminator::Trap(trap) => {
                let code = self.reg();
                self.asm.op(hex_vm::loadi(code, i64::from(trap.code())));
                self.asm.op(throw(code));
            }
            Terminator::Unreachable => self.asm.op(unreachable()),
        }
    }

    /// Jumps to the label paired with the value in `reg`, falling through
    /// when none matches.
    fn switch(&mut self, reg: u8, cases: &[(u64, Label)], otherwise: Label) {
        if cases.is_empty() {
            return;
        }
        let (min, max) = cases
            .iter()
            .fold((u64::MAX, 0), |(lo, hi), &(bits, _)| (lo.min(bits), hi.max(bits)));
        let span = max.wrapping_sub(min);
        let dense = (span < (DENSITY * (cases.len() as u64))) && (span < 4096);
        if dense {
            let index = self.reg();
            self.sub_const(index, reg, min);
            let table: Vec<Label> = (0..=span)
                .map(|offset| {
                    cases
                        .iter()
                        .find(|&&(bits, _)| bits == min.wrapping_add(offset))
                        .map_or(otherwise, |&(_, label)| label)
                })
                .collect();
            self.asm.table(index, otherwise, &table);
        } else {
            let k = self.reg();
            for &(bits, label) in cases {
                self.asm.konst(k, bits);
                self.asm.branch(Opcode::JEQ, reg, k, label);
            }
        }
    }

    /// Moves the result into registers 0 on and jumps to the exit, which
    /// the last block falls into, `next` being `None` there.
    fn ret(&mut self, next: Option<Label>) {
        if let Pass::Regs(width) = self.frame.abi.ret {
            let ty = self.body.local(Local::RETURN).ty;
            let from = self.local_loc(Local::RETURN);
            match from.at {
                super::loc::At::Regs(first) => self.copy_regs(0, first, width),
                // Loaded into scratch registers first: the address it is
                // loaded from may sit in registers 0 on.
                _ => {
                    let tmp = self.regs(u32::from(width));
                    self.move_to(&from, &Loc::regs(ty, tmp));
                    self.copy_regs(0, tmp, width);
                }
            }
        }
        if next.is_some() {
            let exit = self.exit_label();
            self.asm.jmp(exit);
        }
    }
}
