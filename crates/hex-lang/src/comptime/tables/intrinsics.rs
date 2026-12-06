//! The function that runs each intrinsic at compile time.
//!
//! Intrinsics that lower to MIR operations or constants
//! (`mir::tables::intrinsic_ops`) never reach the interpreter, and the
//! type intrinsics `vec` and `string` are never called; none of them has a
//! function.
//!
//! # How to add an intrinsic here
//!
//! Write a function `fn(&mut Machine, Call) -> Result<Vec<u8>, ComptimeError>`
//! that gives the bytes of the result in `comptime::intrinsics`, and give
//! the intrinsic an arm in `run` naming it.

use crate::{
    comptime::{Machine, errors::ComptimeError, intrinsics as misc},
    sema::{tables::intrinsics::Intrinsic, ty::TyId},
};

/// One call of an intrinsic: the bytes of each argument, their types, and
/// the type of the result.
pub struct Call {
    pub args: Vec<Vec<u8>>,
    pub tys: Vec<TyId>,
    pub ret: TyId,
}

pub type Run = fn(&mut Machine, Call) -> Result<Vec<u8>, ComptimeError>;

/// The function that runs `which`, or `None` for an intrinsic MIR lowers
/// to an operation or a constant (and for the types `vec` and `string`,
/// which are never called). The match names every intrinsic, so a new one
/// does not compile until this stage says how to run it.
pub fn run(which: Intrinsic) -> Option<Run> {
    let run: Run = match which {
        Intrinsic::Alloc => misc::alloc,
        Intrinsic::Replace => misc::replace,
        Intrinsic::Swap => misc::swap,
        Intrinsic::Copy => misc::copy,
        Intrinsic::AnyTypeInfo => misc::any_type_info,
        Intrinsic::AnyRef => misc::any_cast,
        Intrinsic::AnyMut => misc::any_cast,
        Intrinsic::AllocN => misc::allocn,
        Intrinsic::Read => misc::read,
        Intrinsic::StrUnchecked => misc::same,
        Intrinsic::VecLen => misc::vec_len,
        Intrinsic::VecCapacity => misc::vec_capacity,
        Intrinsic::VecIsEmpty => misc::vec_is_empty,
        Intrinsic::StringLen => misc::vec_len,
        Intrinsic::StrAsBytes => misc::same,
        Intrinsic::F32ToBits => misc::same,
        Intrinsic::F64ToBits => misc::same,
        Intrinsic::CharFromU32 => misc::char_from_u32,
        Intrinsic::Write => misc::write,
        Intrinsic::FloatText => misc::float_text,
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
    Some(run)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        mir::tables::intrinsic_ops::{IntrinsicOp, op},
        sema::tables::intrinsics::INTRINSICS,
    };

    /// Every intrinsic MIR keeps as an operation runs at compile time.
    #[test]
    fn exactly_runtime_intrinsics_run() {
        for &(name, which) in INTRINSICS {
            let kept = (op(which) == IntrinsicOp::Runtime) && !matches!(which, Intrinsic::Vec | Intrinsic::String);
            assert_eq!(run(which).is_some(), kept, "`{name}`");
        }
    }
}
