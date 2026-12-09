//! Checked arithmetic. Lowering spells a checked `a op b` out as three
//! statements: `t = overflows op a, b`, `check t == false else trap
//! overflow`, and `d = op a, b`. On 64-bit integers, when the three come in
//! that order and nothing else reads `t`, the back end writes them as one
//! of the VM's checked instructions (`ADDO`..`UMULO`), which computes the
//! result and throws the overflow trap's code itself, as the check would.

use hex_vm::{addo, mulo, subo, uaddo, umulo, usubo};

use super::{Emit, FnGen};
use crate::{
    layout::Scalar,
    mir::{BinOp, Operand, Place, Rvalue, Stmt, Trap},
};

/// An operation the VM has a checked instruction for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckedOp {
    Add,
    Sub,
    Mul,
}

/// A checked operation found in the statements: its instruction, whether
/// its integers are signed, and the assignment that writes its result.
pub struct Checked<'s> {
    pub op: CheckedOp,
    pub signed: bool,
    pub place: &'s Place,
    pub value: &'s Rvalue,
}

impl FnGen<'_, '_> {
    /// The checked operation `stmts[at..]` starts with, when its three
    /// statements are one: an overflow test of 64-bit integers, its check,
    /// and the operation, with nothing else reading the test.
    pub fn checked_at<'s>(&mut self, stmts: &'s [Stmt], at: usize) -> Emit<Option<Checked<'s>>> {
        let Some(
            [
                Stmt::Assign(flag, Rvalue::Overflows(op, a, b)),
                Stmt::Check { cond, expected: false, trap: Trap::Overflow },
                Stmt::Assign(place, value @ Rvalue::Binary(op2, a2, b2)),
                ..,
            ],
        ) = stmts.get(at..)
        else {
            return Ok(None);
        };
        let Some(flag) = flag.as_local() else { return Ok(None) };
        let tests_flag = cond.place().and_then(|place| place.as_local()) == Some(flag);
        let same = (op == op2) && same_operand(a, a2) && same_operand(b, b2);
        let read_once = self.read_counts.get(flag.index()) == Some(&1);
        let op = match op {
            BinOp::Add => CheckedOp::Add,
            BinOp::Sub => CheckedOp::Sub,
            BinOp::Mul => CheckedOp::Mul,
            _ => return Ok(None),
        };
        let Scalar::Int { bytes: 8, signed } = self.operand_scalar(a)? else { return Ok(None) };
        Ok((tests_flag && same && read_once).then_some(Checked { op, signed, place, value }))
    }

    /// Writes `a op b` to `dst` as the VM's checked instruction, which
    /// throws the overflow trap's code itself.
    pub fn checked(&mut self, op: CheckedOp, signed: bool, a: &Operand, b: &Operand, dst: u8) -> Emit {
        let (ra, rb) = (self.operand_reg(a)?, self.operand_reg(b)?);
        let code = u32::from(Trap::Overflow.code());
        let ops = match (op, signed) {
            (CheckedOp::Add, true) => addo(dst, ra, rb, code),
            (CheckedOp::Sub, true) => subo(dst, ra, rb, code),
            (CheckedOp::Mul, true) => mulo(dst, ra, rb, code),
            (CheckedOp::Add, false) => uaddo(dst, ra, rb, code),
            (CheckedOp::Sub, false) => usubo(dst, ra, rb, code),
            (CheckedOp::Mul, false) => umulo(dst, ra, rb, code),
        };
        self.asm.ops(&ops);
        Ok(())
    }
}

fn same_operand(x: &Operand, y: &Operand) -> bool {
    match (x, y) {
        (Operand::Const(x), Operand::Const(y)) => x == y,
        _ => x.place().is_some() && (x.place() == y.place()),
    }
}
