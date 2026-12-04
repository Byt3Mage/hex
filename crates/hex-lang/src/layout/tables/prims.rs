//! The size, alignment and kind of each primitive type.
//!
//! # How to add a row
//!
//! A new primitive in `sema::ty::Prim` gets a row here with its size and
//! alignment in bytes and the kind of value it is. A primitive that only
//! exists behind a reference, such as `str`, has no row.

use super::super::Scalar;
use crate::sema::ty::Prim;

/// `(primitive, size, alignment, kind)`; a kind of `None` takes no bytes.
#[rustfmt::skip]
const PRIMS: &[(Prim, u64, u64, Option<Scalar>)] = &[
    // primitive  size align kind
    (Prim::Bool,  1,   1,    Some(Scalar::Bool)),
    (Prim::Char,  4,   4,    Some(Scalar::Char)),
    (Prim::I8,    1,   1,    Some(Scalar::Int { bytes: 1, signed: true })),
    (Prim::I16,   2,   2,    Some(Scalar::Int { bytes: 2, signed: true })),
    (Prim::I32,   4,   4,    Some(Scalar::Int { bytes: 4, signed: true })),
    (Prim::I64,   8,   8,    Some(Scalar::Int { bytes: 8, signed: true })),
    (Prim::U8,    1,   1,    Some(Scalar::Int { bytes: 1, signed: false })),
    (Prim::U16,   2,   2,    Some(Scalar::Int { bytes: 2, signed: false })),
    (Prim::U32,   4,   4,    Some(Scalar::Int { bytes: 4, signed: false })),
    (Prim::U64,   8,   8,    Some(Scalar::Int { bytes: 8, signed: false })),
    (Prim::F32,   4,   4,    Some(Scalar::Float { bytes: 4 })),
    (Prim::F64,   8,   8,    Some(Scalar::Float { bytes: 8 })),
    (Prim::Void,  0,   1,    None),
    (Prim::Never, 0,   1,    None),
];

/// The size, alignment and kind of `prim`, or `None` for a primitive that
/// is unsized.
pub fn prim(prim: Prim) -> Option<(u64, u64, Option<Scalar>)> {
    PRIMS
        .iter()
        .find(|row| row.0 == prim)
        .map(|&(_, size, align, kind)| (size, align, kind))
}
