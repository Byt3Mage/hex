//! Primitive values as the optimizer sees them: how a type's bits are
//! read (`comptime::arith::Num`), every value a type holds, and the bits
//! of a primitive constant.

pub(crate) use crate::comptime::arith::Num;
use crate::{
    db::Db,
    layout::{LayoutKind, Scalar},
    mir::{body::Body, instance::InstanceId, place::Place, types},
    sema::ty::TyId,
};

/// The highest code point a `char` holds.
const CHAR_MAX: i128 = 0x10_FFFF;

/// How a value of `ty` is read, when `ty` is an integer, a float, a
/// `bool`, a `char`, or an enum: the types a `Const::Scalar` holds.
pub fn num_of(db: &mut Db, ty: TyId) -> Option<Num> {
    let layout = db.layout(ty);
    match &layout.kind {
        LayoutKind::Scalar(Scalar::Int { .. } | Scalar::Float { .. } | Scalar::Bool | Scalar::Char) => {
            Some(Num::of(&layout.kind, layout.size))
        }
        _ => None,
    }
}

/// The lowest and highest value of a type read as `num`: none for a float.
/// A one-byte `Bits` is a `bool` and a four-byte one a `char`, the only
/// kinds `num_of` gives.
pub fn type_range(num: Num) -> Option<(i128, i128)> {
    match num {
        Num::Int { bytes, signed: true } => {
            let bits = (bytes * 8) as u32;
            Some((-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1))
        }
        Num::Int { bytes, signed: false } => Some((0, (1i128 << (bytes * 8)) - 1)),
        Num::Bits { bytes: 1 } => Some((0, 1)),
        Num::Bits { .. } => Some((0, CHAR_MAX)),
        Num::Float { .. } => None,
    }
}

/// The bits of the constant `id`, read whole at `place`, when it is a
/// primitive value that was computed.
pub fn const_bits(db: &mut Db, body: &Body, place: &Place, id: InstanceId) -> Option<u64> {
    let ty = types::place_ty(db, body, place)?;
    num_of(db, ty)?;
    let result = db.const_eval(id);
    let value = result.as_ref().as_ref().ok()?;
    let bytes = &value.value().bytes;
    let mut word = [0u8; 8];
    word[..bytes.len().min(8)].copy_from_slice(&bytes[..bytes.len().min(8)]);
    Some(u64::from_le_bytes(word))
}
