//! Checks and terminators.
//!
//! A check that fails jumps to the function's code for its trap, which
//! throws the trap's code. A `bool` decides a branch by comparing it with
//! the `zero` register. A `Switch` over a dense range of values is a jump
//! table on the value minus the smallest case; any other is a chain of
//! comparisons.

use hex_vm::{Opcode, throw, unreachable};

use super::{
    Emit, FnGen,
    loc::{At, Loc},
};
use crate::{
    codegen::{
        abi::Pass,
        asm::{Cases, Label},
    },
    mir::{Local, Operand, Terminator, Trap},
};

/// A jump table is used when it would have at most this many entries per
/// case.
const DENSITY: u64 = 3;

impl FnGen<'_, '_> {
    /// Traps with `trap` unless `cond` is `expected`.
    pub fn check(&mut self, cond: &Operand, expected: bool, trap: Trap) -> Emit {
        let reg = self.operand_reg(cond)?;
        let zero = self.frame.zero;
        let fail = self.trap_label(trap);
        // `expected` true: fail when equal to 0; false: fail when not.
        let op = if expected { Opcode::JEQ } else { Opcode::JNE };
        self.asm.branch(op, reg, zero, fail);
        Ok(())
    }

    /// Ends a block; `next` is the label of the block written after it.
    pub fn terminator(&mut self, term: &Terminator, next: Option<Label>) -> Emit {
        match term {
            Terminator::Goto(target) => {
                let target = self.block_label(*target)?;
                self.goto(target, next);
            }
            Terminator::If { cond, then, otherwise } => {
                let reg = self.operand_reg(cond)?;
                let zero = self.frame.zero;
                let (then, otherwise) = (self.block_label(*then)?, self.block_label(*otherwise)?);
                self.asm.branch(Opcode::JNE, reg, zero, then);
                self.goto(otherwise, next);
            }
            Terminator::Switch { value, cases, otherwise } => {
                let reg = self.operand_reg(value)?;
                let otherwise = self.block_label(*otherwise)?;
                let cases: Vec<(u64, Label)> = cases
                    .iter()
                    .map(|&(bits, block)| Ok((bits, self.block_label(block)?)))
                    .collect::<Emit<_>>()?;
                self.switch(reg, &cases, otherwise);
                self.goto(otherwise, next);
            }
            Terminator::Return => self.ret(next)?,
            Terminator::Trap(trap) => {
                let code = self.reg();
                self.asm.op(hex_vm::loadi(code, i64::from(trap.code())));
                self.asm.op(throw(code));
            }
            Terminator::Unreachable => self.asm.op(unreachable()),
        }
        Ok(())
    }

    /// Jumps to the label paired with the value in `reg`, falling through
    /// when none matches.
    /// Jumps to `cases[value]`, or to `default` when `value` is past the
    /// last case: with a `JTABLE` when one holds that many cases, and with
    /// a comparison per case otherwise.
    pub fn jump_table(&mut self, value: u8, default: Label, cases: &[Label]) {
        match Cases::new(cases) {
            Some(cases) => self.asm.table(value, default, cases),
            None => {
                let k = self.reg();
                for (index, &label) in cases.iter().enumerate() {
                    self.asm.konst(k, index as u64);
                    self.asm.branch(Opcode::JEQ, value, k, label);
                }
                self.asm.jmp(default);
            }
        }
    }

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
            self.jump_table(index, otherwise, &table);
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
    fn ret(&mut self, next: Option<Label>) -> Emit {
        if let Pass::Regs(width) = self.frame.abi.ret {
            let from = self.local_loc(Local::RETURN)?;
            let ty = from.ty;
            match from.at {
                At::Regs(first) => self.copy_regs(0, first, width),
                // Loaded into scratch registers first: the address it is
                // loaded from may sit in registers 0 on.
                _ => {
                    let tmp = self.regs(width);
                    self.move_to(&from, &Loc::regs(ty, tmp))?;
                    self.copy_regs(0, tmp, width);
                }
            }
        }
        if next.is_some() {
            let exit = self.exit_label();
            self.asm.jmp(exit);
        }
        Ok(())
    }
}
