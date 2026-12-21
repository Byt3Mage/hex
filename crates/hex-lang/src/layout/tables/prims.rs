//! The ABI form and kind of each primitive type.
//!
//! # How to add a row
//!
//! A new primitive in `sema::ty::Prim` gets a row here with the ABI type it
//! is laid out as and the kind of value it is. A primitive that only
//! exists behind a reference, such as `str`, has no row.

use hex_vm::abi::{Float, Form, Int};

use super::super::Scalar;
use crate::sema::ty::Prim;

/// `(primitive, ABI form, kind)`; a kind of `None` takes no bytes.
#[rustfmt::skip]
const PRIMS: &[(Prim, Form, Option<Scalar>)] = &[
    // primitive  form                     kind
    (Prim::Bool,  Form::int(Int::U8),      Some(Scalar::Bool)),
    (Prim::Char,  Form::int(Int::U32),     Some(Scalar::Char)),
    (Prim::I8,    Form::int(Int::I8),      Some(Scalar::Int { bytes: 1, signed: true })),
    (Prim::I16,   Form::int(Int::I16),     Some(Scalar::Int { bytes: 2, signed: true })),
    (Prim::I32,   Form::int(Int::I32),     Some(Scalar::Int { bytes: 4, signed: true })),
    (Prim::I64,   Form::int(Int::I64),     Some(Scalar::Int { bytes: 8, signed: true })),
    (Prim::U8,    Form::int(Int::U8),      Some(Scalar::Int { bytes: 1, signed: false })),
    (Prim::U16,   Form::int(Int::U16),     Some(Scalar::Int { bytes: 2, signed: false })),
    (Prim::U32,   Form::int(Int::U32),     Some(Scalar::Int { bytes: 4, signed: false })),
    (Prim::U64,   Form::int(Int::U64),     Some(Scalar::Int { bytes: 8, signed: false })),
    (Prim::F32,   Form::float(Float::F32), Some(Scalar::Float { bytes: 4 })),
    (Prim::F64,   Form::float(Float::F64), Some(Scalar::Float { bytes: 8 })),
    (Prim::Void,  Form::VOID,              None),
    (Prim::Never, Form::VOID,              None),
    (Prim::Module, Form::int(Int::U64),    Some(Scalar::Module)),
];

/// The ABI form and kind of `prim`, or `None` for a primitive that is
/// unsized.
pub fn prim(prim: Prim) -> Option<(Form, Option<Scalar>)> {
    PRIMS
        .iter()
        .find(|row| row.0 == prim)
        .map(|&(_, form, kind)| (form, kind))
}
