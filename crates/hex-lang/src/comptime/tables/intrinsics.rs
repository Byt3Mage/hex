//! The function that runs each intrinsic at compile time.
//!
//! Intrinsics that lower to MIR operations or constants
//! (`mir::tables::intrinsic_ops`) never reach the interpreter, so none of
//! them has a function.
//!
//! The runtime's own natives and syscalls in `core` that code run at
//! compile time may call have a function here too, by name (`foreign`):
//! output and a float's text. Every other `#[native]` or `#[syscall]`
//! function cannot run at compile time.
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
/// to an operation or a constant. The match names every intrinsic, so a new one
/// does not compile until this stage says how to run it.
pub fn run(which: Intrinsic) -> Option<Run> {
    let run: Run = match which {
        Intrinsic::Alloc => misc::alloc,
        Intrinsic::Copy => misc::copy,
        Intrinsic::AnyTypeId => misc::any_typeid,
        Intrinsic::AnyRef => misc::any_cast,
        Intrinsic::AnyMut => misc::any_cast,
        Intrinsic::Same => misc::same_place,
        Intrinsic::AllocN => misc::allocn,
        Intrinsic::Read => misc::read,
        Intrinsic::Bitcast => misc::same,
        Intrinsic::Reify => super::super::reify::reify,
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
    Some(run)
}

/// The function that runs the `#[native]` or `#[syscall]` function `core`
/// declares under `name`, if the compiler implements it.
pub fn foreign(name: &str) -> Option<Run> {
    let run: Run = match name {
        "write" => misc::write,
        "float_text" => misc::float_text,
        _ => return None,
    };
    Some(run)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        mir::tables::intrinsic_ops::{IntrinsicOp, op},
        sema::tables::intrinsics::{ALL, name},
    };

    /// Every intrinsic MIR keeps as an operation runs at compile time.
    #[test]
    fn exactly_runtime_intrinsics_run() {
        for &which in ALL {
            let name = name(which);
            let kept = op(which) == IntrinsicOp::Runtime;
            assert_eq!(run(which).is_some(), kept, "`{name}`");
        }
    }
}
