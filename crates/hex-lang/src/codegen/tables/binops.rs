//! The VM operation for each MIR binary operation on each kind of scalar.
//! Floats are computed as `f64`: an `f32` operand is widened first and an
//! `f32` result rounded back, which gives the correctly rounded `f32`
//! result, since `f64` has more than twice `f32`'s precision.
//!
//! `wraps` marks an integer result that can leave the type's width, so the
//! back end re-normalizes it to the width afterwards.
//!
//! # How to add a row
//!
//! When MIR gains a binary operation, add one row per kind of operand it
//! applies to: the operation, the kind, the VM opcode, and whether the
//! result wraps. The test below checks every operation of every kind that
//! the language allows has a row.

use hex_vm::Opcode;

use crate::mir::BinOp;

/// How the VM sees an operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Signed,
    /// Unsigned integers, `bool`, `char`, addresses and function values.
    Unsigned,
    Float,
}

pub struct Row {
    pub op: BinOp,
    pub kind: Kind,
    pub opcode: Opcode,
    pub wraps: bool,
}

use Kind::*;

#[rustfmt::skip]
const ROWS: &[(BinOp, Kind, Opcode, bool)] = &[
    // operation      kind      opcode         wraps
    (BinOp::Add,    Signed,   Opcode::ADD,   true),
    (BinOp::Add,    Unsigned, Opcode::ADD,   true),
    (BinOp::Add,    Float,    Opcode::FADD,  false),
    (BinOp::Sub,    Signed,   Opcode::SUB,   true),
    (BinOp::Sub,    Unsigned, Opcode::SUB,   true),
    (BinOp::Sub,    Float,    Opcode::FSUB,  false),
    (BinOp::Mul,    Signed,   Opcode::MUL,   true),
    (BinOp::Mul,    Unsigned, Opcode::MUL,   true),
    (BinOp::Mul,    Float,    Opcode::FMUL,  false),
    (BinOp::Div,    Signed,   Opcode::SDIV,  true),
    (BinOp::Div,    Unsigned, Opcode::UDIV,  false),
    (BinOp::Div,    Float,    Opcode::FDIV,  false),
    (BinOp::Rem,    Signed,   Opcode::SREM,  false),
    (BinOp::Rem,    Unsigned, Opcode::UREM,  false),
    (BinOp::Rem,    Float,    Opcode::FREM,  false),
    (BinOp::BitAnd, Signed,   Opcode::AND,   false),
    (BinOp::BitAnd, Unsigned, Opcode::AND,   false),
    (BinOp::BitOr,  Signed,   Opcode::OR,    false),
    (BinOp::BitOr,  Unsigned, Opcode::OR,    false),
    (BinOp::BitXor, Signed,   Opcode::XOR,   false),
    (BinOp::BitXor, Unsigned, Opcode::XOR,   false),
    (BinOp::Shl,    Signed,   Opcode::SHL,   true),
    (BinOp::Shl,    Unsigned, Opcode::SHL,   true),
    (BinOp::Shr,    Signed,   Opcode::ASHR,  false),
    (BinOp::Shr,    Unsigned, Opcode::LSHR,  false),
    (BinOp::Eq,     Signed,   Opcode::EQ,    false),
    (BinOp::Eq,     Unsigned, Opcode::EQ,    false),
    (BinOp::Eq,     Float,    Opcode::FEQ,   false),
    (BinOp::Ne,     Signed,   Opcode::NE,    false),
    (BinOp::Ne,     Unsigned, Opcode::NE,    false),
    (BinOp::Ne,     Float,    Opcode::FNE,   false),
    (BinOp::Lt,     Signed,   Opcode::SLT,   false),
    (BinOp::Lt,     Unsigned, Opcode::ULT,   false),
    (BinOp::Lt,     Float,    Opcode::FLT,   false),
    (BinOp::Le,     Signed,   Opcode::SLE,   false),
    (BinOp::Le,     Unsigned, Opcode::ULE,   false),
    (BinOp::Le,     Float,    Opcode::FLE,   false),
    (BinOp::Gt,     Signed,   Opcode::SGT,   false),
    (BinOp::Gt,     Unsigned, Opcode::UGT,   false),
    (BinOp::Gt,     Float,    Opcode::FGT,   false),
    (BinOp::Ge,     Signed,   Opcode::SGE,   false),
    (BinOp::Ge,     Unsigned, Opcode::UGE,   false),
    (BinOp::Ge,     Float,    Opcode::FGE,   false),
];

/// The row for `op` on operands of `kind`, if the VM has one.
pub fn row(op: BinOp, kind: Kind) -> Option<Row> {
    let &(op, kind, opcode, wraps) = ROWS.iter().find(|row| (row.0 == op) && (row.1 == kind))?;
    Some(Row { op, kind, opcode, wraps })
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [BinOp; 16] = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
    ];

    /// Integers allow every operation; floats every one but the bitwise
    /// ones and shifts.
    #[test]
    fn every_allowed_operation_has_a_row() {
        for op in ALL {
            assert!(row(op, Kind::Signed).is_some(), "{op:?} on signed integers");
            assert!(row(op, Kind::Unsigned).is_some(), "{op:?} on unsigned integers");
            let bitwise = matches!(
                op,
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            );
            assert_eq!(row(op, Kind::Float).is_some(), !bitwise, "{op:?} on floats");
        }
    }

    #[test]
    fn each_row_is_listed_once() {
        for (index, a) in ROWS.iter().enumerate() {
            assert!(
                !ROWS[index + 1..].iter().any(|b| (a.0 == b.0) && (a.1 == b.1)),
                "{:?} on {:?} is listed twice",
                a.0,
                a.1
            );
        }
    }
}
