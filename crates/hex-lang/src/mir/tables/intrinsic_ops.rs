//! Intrinsics that are an existing MIR operation or a constant. A call of
//! one of these lowers to the operation or the constant directly, so the
//! interpreter and the back ends never see it. Every other intrinsic stays an `Rvalue::Intrinsic`, which
//! the interpreter and each back end implement.
//!
//! # How to add an intrinsic here
//!
//! `op` names every intrinsic. When a new one is just a MIR operation on
//! its arguments in order, or a constant computed from its type argument,
//! give it an arm with that operation; otherwise add it to the
//! `Runtime` arm.

use crate::{
    mir::{
        Trap,
        stmt::{BinOp, UnOp},
    },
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
    /// The length of the slice or `str` the one argument refers to.
    Len,
    /// The trap, which always happens.
    Trap(Trap),
    /// An operation of its own, kept as `Rvalue::Intrinsic`.
    Runtime,
}

/// What a call of `which` lowers to. The match names every intrinsic, so
/// a new one does not compile until this stage says what it is.
pub fn op(which: Intrinsic) -> IntrinsicOp {
    match which {
        Intrinsic::WrappingAdd => IntrinsicOp::Binary(BinOp::Add),
        Intrinsic::WrappingSub => IntrinsicOp::Binary(BinOp::Sub),
        Intrinsic::WrappingMul => IntrinsicOp::Binary(BinOp::Mul),
        Intrinsic::WrappingNeg => IntrinsicOp::Unary(UnOp::Neg),
        Intrinsic::TypeInfo => IntrinsicOp::TypeInfo,
        Intrinsic::TypeName => IntrinsicOp::TypeName,
        Intrinsic::SizeOf => IntrinsicOp::SizeOf,
        Intrinsic::AlignOf => IntrinsicOp::AlignOf,
        Intrinsic::SliceLen | Intrinsic::StrLen => IntrinsicOp::Len,
        Intrinsic::OutOfBounds => IntrinsicOp::Trap(Trap::OutOfBounds),
        Intrinsic::CharBoundary => IntrinsicOp::Trap(Trap::CharBoundary),
        // The types are never called; the rest are operations of their own.
        Intrinsic::Vec
        | Intrinsic::String
        | Intrinsic::Alloc
        | Intrinsic::Replace
        | Intrinsic::Swap
        | Intrinsic::Copy
        | Intrinsic::AnyTypeInfo
        | Intrinsic::AnyRef
        | Intrinsic::AnyMut
        | Intrinsic::AllocN
        | Intrinsic::Read
        | Intrinsic::StrUnchecked
        | Intrinsic::VecLen
        | Intrinsic::VecCapacity
        | Intrinsic::VecIsEmpty
        | Intrinsic::StringLen
        | Intrinsic::StrAsBytes
        | Intrinsic::F32ToBits
        | Intrinsic::F64ToBits
        | Intrinsic::CharFromU32
        | Intrinsic::Write
        | Intrinsic::FloatText => IntrinsicOp::Runtime,
    }
}
