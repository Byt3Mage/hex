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
    codegen::emit::{FnGen, intrinsic as e, loc::Loc},
    mir::Operand,
    sema::tables::intrinsics::Intrinsic,
};

/// Writes an intrinsic call: its operands, and the fresh storage for its
/// result.
pub type Emit = fn(&mut FnGen, &[Operand], &Loc);

/// The function that writes `which`, or `None` for an intrinsic MIR
/// lowers to an operation or a constant (and for the types `vec` and
/// `string`, which are never called). The match names every intrinsic, so
/// a new one does not compile until this stage says how to write it.
pub fn emit(which: Intrinsic) -> Option<Emit> {
    let emit: Emit = match which {
        Intrinsic::Alloc => e::alloc,
        Intrinsic::Replace => e::replace,
        Intrinsic::Swap => e::swap,
        Intrinsic::Copy => e::copy_elements,
        Intrinsic::AnyTypeInfo => e::any_type_info,
        Intrinsic::AnyRef => e::any_cast,
        Intrinsic::AnyMut => e::any_cast,
        Intrinsic::AllocN => e::allocn,
        Intrinsic::Read => e::read,
        Intrinsic::StrUnchecked => e::same,
        Intrinsic::VecLen => e::vec_len,
        Intrinsic::VecCapacity => e::vec_capacity,
        Intrinsic::VecIsEmpty => e::vec_is_empty,
        Intrinsic::StringLen => e::vec_len,
        Intrinsic::StrAsBytes => e::same,
        Intrinsic::F32ToBits => e::same,
        Intrinsic::F64ToBits => e::same,
        Intrinsic::CharFromU32 => e::char_from_u32,
        Intrinsic::Write => e::write,
        Intrinsic::FloatText => e::float_text,
        Intrinsic::Vec
        | Intrinsic::String
        | Intrinsic::WrappingAdd
        | Intrinsic::WrappingSub
        | Intrinsic::WrappingMul
        | Intrinsic::WrappingNeg
        | Intrinsic::TypeInfo
        | Intrinsic::TypeName
        | Intrinsic::SizeOf
        | Intrinsic::AlignOf
        | Intrinsic::OutOfBounds
        | Intrinsic::CharBoundary
        | Intrinsic::SliceLen
        | Intrinsic::StrLen => return None,
    };
    Some(emit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        mir::tables::intrinsic_ops::{IntrinsicOp, op},
        sema::tables::intrinsics::INTRINSICS,
    };

    /// Every intrinsic MIR keeps as an operation has a function, and no
    /// other intrinsic has one. The types `vec` and `string` are never
    /// called.
    #[test]
    fn exactly_runtime_intrinsics_are_written() {
        for &(name, which) in INTRINSICS {
            let kept = (op(which) == IntrinsicOp::Runtime) && !matches!(which, Intrinsic::Vec | Intrinsic::String);
            assert_eq!(emit(which).is_some(), kept, "`{name}`");
        }
    }
}
