//! The code for each intrinsic that stays an `Rvalue::Intrinsic` in MIR
//! (`mir::tables::intrinsic_ops` lowers the rest): each arm of `emit`
//! names the function in `emit::intrinsic` that writes it.
//!
//! # How to add an intrinsic here
//!
//! Write its function in `emit::intrinsic` following the rules the
//! comptime interpreter follows (`comptime::intrinsics`), and give it an
//! arm. The test checks that exactly the intrinsics MIR keeps have one.

use crate::{
    codegen::emit::{self, FnGen, intrinsic as e, loc::Loc},
    mir::Operand,
    sema::tables::intrinsics::Intrinsic,
};

/// Writes an intrinsic call: its operands, and the fresh storage for its
/// result.
pub type Write = fn(&mut FnGen, &[Operand], &Loc) -> emit::Emit;

/// The function that writes `which`, or `None` for an intrinsic MIR
/// lowers to an operation or a constant. The match names every intrinsic,
/// so a new one does not compile until this stage says how to write it.
pub fn emit(which: Intrinsic) -> Option<Write> {
    let emit: Write = match which {
        Intrinsic::Alloc => e::alloc,
        Intrinsic::Copy => e::copy_elements,
        Intrinsic::AnyTypeId => e::any_typeid,
        Intrinsic::Reify => e::reify,
        Intrinsic::AnyRef => e::any_cast,
        Intrinsic::AnyMut => e::any_cast,
        Intrinsic::Same => e::same_place,
        Intrinsic::AllocN => e::allocn,
        Intrinsic::Read => e::read,
        Intrinsic::Bitcast => e::same,
        Intrinsic::WrappingAdd
        | Intrinsic::WrappingSub
        | Intrinsic::WrappingMul
        | Intrinsic::WrappingNeg
        | Intrinsic::TypeInfo
        | Intrinsic::Layout
        | Intrinsic::TypeId
        | Intrinsic::TypeName
        | Intrinsic::SizeOf
        | Intrinsic::AlignOf
        | Intrinsic::Overflow
        | Intrinsic::OutOfBounds
        | Intrinsic::CharBoundary
        | Intrinsic::MissingKey
        | Intrinsic::SliceLen
        | Intrinsic::GetUnchecked
        | Intrinsic::GetUncheckedMut => return None,
    };
    Some(emit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        mir::tables::intrinsic_ops::{IntrinsicOp, op},
        sema::tables::intrinsics::{ALL, name},
    };

    /// Every intrinsic MIR keeps as an operation has a function, and no
    /// other intrinsic has one.
    #[test]
    fn exactly_runtime_intrinsics_are_written() {
        for &which in ALL {
            let name = name(which);
            let kept = op(which) == IntrinsicOp::Runtime;
            assert_eq!(emit(which).is_some(), kept, "`{name}`");
        }
    }
}
