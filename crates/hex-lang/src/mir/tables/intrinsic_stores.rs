//! Which arguments of each runtime intrinsic it may keep: store into the
//! heap, or into a place its caller cannot see, where a reference inside
//! the argument outlives the call. Escape analysis reads this table to
//! decide whether a local whose address reaches such an argument must live
//! on the heap.
//!
//! An intrinsic not listed keeps nothing: it only reads its arguments, or
//! copies bytes out of them, or gives back a result made from them, which
//! the analysis follows like any other value.
//!
//! # How to add a row
//!
//! When a new intrinsic stores one of its arguments somewhere that lives
//! past the call, add a row naming the intrinsic and the positions of those
//! arguments, counting from 0.

use crate::sema::tables::intrinsics::Intrinsic;

#[rustfmt::skip]
const STORES: &[(Intrinsic, &[usize])] = &[
    // intrinsic              arguments kept
    (Intrinsic::Alloc,        &[0]),
    (Intrinsic::Replace,      &[1]),
    (Intrinsic::Swap,         &[0, 1]),
    (Intrinsic::VecPush,      &[1]),
    (Intrinsic::VecInsert,    &[2]),
    (Intrinsic::VecAppend,    &[1]),
    (Intrinsic::VecExtend,    &[1]),
];

/// The positions of the arguments `which` may keep past the call.
pub fn stores(which: Intrinsic) -> &'static [usize] {
    STORES
        .iter()
        .find(|(intrinsic, _)| *intrinsic == which)
        .map_or(&[], |&(_, kept)| kept)
}
