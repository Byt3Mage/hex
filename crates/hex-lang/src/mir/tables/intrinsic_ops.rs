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
    db::Db,
    mir::{
        Trap,
        stmt::{BinOp, UnOp},
    },
    sema::{
        tables::intrinsics::Intrinsic,
        ty::{Prim, TyId, TyKind},
    },
};

/// What a call of an intrinsic lowers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntrinsicOp {
    /// The operation on the two arguments, with no overflow check.
    Binary(BinOp),
    /// The operation on the one argument, with no overflow check.
    Unary(UnOp),
    /// The `TypeInfo` of the type argument, a constant that exists only at
    /// compile time.
    TypeInfo,
    /// The `Layout` of the type argument, a constant.
    Layout,
    /// The `TypeId` of the type argument, a constant.
    TypeId,
    /// The name of the type argument, a constant `&str`.
    TypeName,
    /// The size in bytes of the type argument, a constant `int`.
    SizeOf,
    /// The alignment in bytes of the type argument, a constant `int`.
    AlignOf,
    /// The length of the slice the one argument refers to.
    Len,
    /// A reference, `&mut` when `mutable`, to the element at the second
    /// argument of the slice the first refers to, with no bounds check.
    Element { mutable: bool },
    /// The trap, which always happens.
    Trap(Trap),
    /// An operation of its own, kept as `Rvalue::Intrinsic`.
    Runtime,
}

/// How many words of a reference of type `ty` `@same` compares, which the
/// interpreter and the back ends agree on (spec 7.7.17): two for a slice or
/// `str`, its address and its length, and one otherwise, the address alone
/// even for a trait object, whose second word is its vtable. `None` for a
/// type that is no reference, which `@same` never takes: the verifier
/// checks its arguments of every body (`mir::verify`).
pub fn same_words(db: &Db, ty: TyId) -> Option<usize> {
    let TyKind::Ref { to, .. } = db.types.kind(ty) else { return None };
    Some(match db.types.kind(to) {
        TyKind::Slice(_) | TyKind::Prim(Prim::Str) => 2,
        _ => 1,
    })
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
        Intrinsic::Layout => IntrinsicOp::Layout,
        Intrinsic::TypeId => IntrinsicOp::TypeId,
        Intrinsic::TypeName => IntrinsicOp::TypeName,
        Intrinsic::SizeOf => IntrinsicOp::SizeOf,
        Intrinsic::AlignOf => IntrinsicOp::AlignOf,
        Intrinsic::SliceLen => IntrinsicOp::Len,
        Intrinsic::GetUnchecked => IntrinsicOp::Element { mutable: false },
        Intrinsic::GetUncheckedMut => IntrinsicOp::Element { mutable: true },
        Intrinsic::Overflow => IntrinsicOp::Trap(Trap::Overflow),
        Intrinsic::OutOfBounds => IntrinsicOp::Trap(Trap::OutOfBounds),
        Intrinsic::CharBoundary => IntrinsicOp::Trap(Trap::CharBoundary),
        Intrinsic::MissingKey => IntrinsicOp::Trap(Trap::MissingKey),
        // Operations of their own.
        // Run only at compile time, by the interpreter.
        Intrinsic::Reify => IntrinsicOp::Runtime,
        Intrinsic::Alloc
        | Intrinsic::Copy
        | Intrinsic::AnyTypeId
        | Intrinsic::AnyRef
        | Intrinsic::AnyMut
        | Intrinsic::Same
        | Intrinsic::AllocN
        | Intrinsic::Read
        | Intrinsic::Bitcast => IntrinsicOp::Runtime,
    }
}
