//! Which arguments of each runtime intrinsic it may keep: store into the
//! heap, or into a place its caller cannot see, where a reference inside
//! the argument outlives the call. Escape analysis reads this table to
//! decide whether a local whose address reaches such an argument must live
//! on the heap.
//!
//! An intrinsic that keeps nothing only reads its arguments, or copies
//! bytes out of them, or gives back a result made from them, which the
//! analysis follows like any other value.
//!
//! # How to add an intrinsic here
//!
//! `stores` names every intrinsic. Give a new one an arm with the
//! positions of the arguments it stores somewhere that lives past the
//! call, or add it to the arm that keeps nothing.

use crate::sema::tables::intrinsics::Intrinsic;

/// The positions of the arguments `which` may keep past the call,
/// counting from 0. The match names every intrinsic, so a new one does not
/// compile until this stage says what it keeps.
pub fn stores(which: Intrinsic) -> &'static [usize] {
    match which {
        Intrinsic::Alloc => &[0],
        Intrinsic::Replace => &[1],
        Intrinsic::Swap => &[0, 1],
        // The elements behind `src` are copied to wherever `dst` refers.
        Intrinsic::Copy => &[1],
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
        | Intrinsic::AnyTypeInfo
        | Intrinsic::AnyRef
        | Intrinsic::AnyMut
        | Intrinsic::AllocN
        | Intrinsic::Read
        | Intrinsic::StrUnchecked
        | Intrinsic::OutOfBounds
        | Intrinsic::CharBoundary
        | Intrinsic::SliceLen
        | Intrinsic::VecLen
        | Intrinsic::VecCapacity
        | Intrinsic::VecIsEmpty
        | Intrinsic::StringLen
        | Intrinsic::StrLen
        | Intrinsic::StrAsBytes
        | Intrinsic::F32ToBits
        | Intrinsic::F64ToBits
        | Intrinsic::CharFromU32
        | Intrinsic::Write
        | Intrinsic::FloatText => &[],
    }
}
