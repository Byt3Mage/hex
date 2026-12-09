//! Checked arithmetic. Lowering spells a checked `a op b` out as three
//! statements: `t = overflows op a, b`, `check t == false else trap
//! overflow`, and `d = op a, b`. On 64-bit integers, when the three come in
//! that order and nothing else reads `t`, the back end writes them as one
//! of the VM's checked instructions (`ADDO`..`UMULO`), which computes the
//! result and throws the overflow trap's code itself, as the check would.

use hex_vm::{addo, mulo, subo, uaddo, umulo, usubo};

use super::FnGen;
use crate::{
    layout::Scalar,
    mir::{BinOp, Operand, Rvalue, Stmt, Trap},
};

impl FnGen<'_, '_> {
    /// Whether `stmts[at..]` starts with the three statements of one
    /// checked operation on 64-bit integers.
    pub fn checked_at(&mut self, stmts: &[Stmt], at: usize) -> bool {
        let [
            Stmt::Assign(flag, Rvalue::Overflows(op, a, b)),
            Stmt::Check { cond, expected: false, trap: Trap::Overflow },
            Stmt::Assign(_, Rvalue::Binary(op2, a2, b2)),
            ..,
        ] = &stmts[at..]
        else {
            return false;
        };
        let Some(flag) = flag.as_local() else { return false };
        let tests_flag = cond.place().and_then(|place| place.as_local()) == Some(flag);
        let same = (op == op2) && same_operand(a, a2) && same_operand(b, b2);
        let wide = matches!(self.operand_scalar(a), Scalar::Int { bytes: 8, .. });
        let arithmetic = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul);
        tests_flag && same && wide && arithmetic && (self.read_counts[flag.index()] == 1)
    }

    /// `dst = a op b` on 64-bit integers, throwing the overflow trap's
    /// code when the result leaves the range.
    pub fn checked(&mut self, op: BinOp, a: &Operand, b: &Operand, dst: u8) {
        let Scalar::Int { signed, .. } = self.operand_scalar(a) else {
            unreachable!("checked arithmetic is on integers")
        };
        let (ra, rb) = (self.operand_reg(a), self.operand_reg(b));
        let code = u32::from(Trap::Overflow.code());
        let ops = match (op, signed) {
            (BinOp::Add, true) => addo(dst, ra, rb, code),
            (BinOp::Sub, true) => subo(dst, ra, rb, code),
            (BinOp::Mul, true) => mulo(dst, ra, rb, code),
            (BinOp::Add, false) => uaddo(dst, ra, rb, code),
            (BinOp::Sub, false) => usubo(dst, ra, rb, code),
            (BinOp::Mul, false) => umulo(dst, ra, rb, code),
            (other, _) => unreachable!("`{other:?}` has no checked instruction"),
        };
        self.asm.ops(&ops);
    }
}

/// Whether two operands read the same value: the same constant, or the
/// same place, whether copied or moved.
fn same_operand(x: &Operand, y: &Operand) -> bool {
    match (x, y) {
        (Operand::Const(x), Operand::Const(y)) => x == y,
        _ => x.place().is_some() && (x.place() == y.place()),
    }
}
