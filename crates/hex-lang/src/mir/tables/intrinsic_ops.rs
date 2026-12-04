//! Intrinsics that are an existing MIR operation or a constant. A call of
//! one of these lowers to the operation or the constant directly, so the
//! interpreter and the back ends never see it. Every other intrinsic stays an `Rvalue::Intrinsic`, which
//! the interpreter and each back end implement.
//!
//! # How to add a row
//!
//! When a new intrinsic is just a MIR operation on its arguments in order,
//! or a constant computed from its type argument, add a row naming the
//! intrinsic and the operation. Nothing else changes.

use crate::{
    mir::stmt::{BinOp, UnOp},
    sema::tables::intrinsics::Intrinsic,
};

/// What a call of an intrinsic lowers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntrinsicOp {
    /// The operation on the two arguments, with no overflow check.
    Binary(BinOp),
    /// The operation on the one argument, with no overflow check.
    Unary(UnOp),
    /// The `&TypeInfo` of the type argument, a constant.
    TypeInfo,
    /// The name of the type argument, a constant `&str`.
    TypeName,
    /// The size in bytes of the type argument, a constant `int`.
    SizeOf,
    /// The alignment in bytes of the type argument, a constant `int`.
    AlignOf,
    /// An operation of its own, kept as `Rvalue::Intrinsic`.
    Runtime,
}

#[rustfmt::skip]
const OPS: &[(Intrinsic, IntrinsicOp)] = &[
    (Intrinsic::WrappingAdd, IntrinsicOp::Binary(BinOp::Add)),
    (Intrinsic::WrappingSub, IntrinsicOp::Binary(BinOp::Sub)),
    (Intrinsic::WrappingMul, IntrinsicOp::Binary(BinOp::Mul)),
    (Intrinsic::WrappingNeg, IntrinsicOp::Unary(UnOp::Neg)),
    (Intrinsic::TypeInfo,    IntrinsicOp::TypeInfo),
    (Intrinsic::TypeName,    IntrinsicOp::TypeName),
    (Intrinsic::SizeOf,      IntrinsicOp::SizeOf),
    (Intrinsic::AlignOf,     IntrinsicOp::AlignOf),
];

/// What a call of `which` lowers to.
pub fn op(which: Intrinsic) -> IntrinsicOp {
    OPS.iter()
        .find(|(intrinsic, _)| *intrinsic == which)
        .map_or(IntrinsicOp::Runtime, |&(_, op)| op)
}
