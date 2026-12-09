//! The conversions `x as T` allows. `as` is the only conversion syntax;
//! there are no implicit numeric conversions.
//!
//! Each row converts one class of type to another and says what happens
//! to the value. Integer conversions wrap: narrowing keeps the low bits,
//! and widening sign- or zero-extends by the source's signedness. A float
//! converted to an integer saturates at the integer's range, and NaN gives
//! 0, so `as` never traps. Conversions involving raw pointers need
//! `unsafe`.
//!
//! Left out on purpose: integer to `char` (not every integer is a valid
//! character; `u8` is), integer to enum (not every integer is a variant),
//! and integer to or from a raw pointer (the collector cannot follow an
//! address made from an integer).
//!
//! # How to add a cast
//!
//! Add a row to `CASTS` with the source class, the target class, the
//! `Cast` that names the operation, and whether it needs `unsafe`. A new
//! operation needs a variant in `Cast` and its instruction in MIR
//! lowering; a new class needs a variant in `Class` and a case in
//! `classes`.

use crate::{
    db::Db,
    resolve::DefKind,
    sema::ty::{Prim, TyId, TyKind, VarKind},
};

/// A group of types that convert alike.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// Every integer type, including integer literals.
    Int,
    /// `u8`, which is also an integer.
    Byte,
    /// Every float type, including float literals.
    Float,
    Bool,
    Char,
    /// A plain enum, named or anonymous.
    Enum,
    /// `&T` or `&mut T`.
    Ref,
    /// `*raw T`.
    Raw,
}

/// The operation a cast performs, for MIR lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cast {
    /// `x as T` where `x` already has type `T`.
    Identity,
    IntToInt,
    IntToFloat,
    /// Saturating; NaN gives 0.
    FloatToInt,
    FloatToFloat,
    /// `false` is 0 and `true` is 1.
    BoolToInt,
    /// The code point, wrapped to the target width.
    CharToInt,
    /// The byte as a code point, which is always valid.
    ByteToChar,
    /// The variant's backing value, wrapped to the target width.
    EnumToInt,
    /// The address of what the reference points at. The pointee type must
    /// stay the same; convert between raw pointers afterwards.
    RefToRaw,
    /// The same address, viewed as another pointee type.
    RawToRaw,
}

/// A permitted cast and whether it may only appear inside `unsafe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CastRule {
    pub cast: Cast,
    pub needs_unsafe: bool,
}

use Class::*;

#[rustfmt::skip]
const CASTS: &[(Class, Class, Cast, bool)] = &[
    // from   to     operation           unsafe
    (Int,     Int,   Cast::IntToInt,     false),
    (Int,     Float, Cast::IntToFloat,   false),
    (Float,   Int,   Cast::FloatToInt,   false),
    (Float,   Float, Cast::FloatToFloat, false),
    (Bool,    Int,   Cast::BoolToInt,    false),
    (Char,    Int,   Cast::CharToInt,    false),
    (Byte,    Char,  Cast::ByteToChar,   false),
    (Enum,    Int,   Cast::EnumToInt,    false),
    (Ref,     Raw,   Cast::RefToRaw,     true),
    (Raw,     Raw,   Cast::RawToRaw,     true),
];

/// Whether `from as to` is allowed, and how. Both types should be resolved
/// as far as inference allows. `None` when the cast is not allowed, which
/// includes a source whose type is not known at all; the checker asks for
/// an annotation in that case, and skips the error type, before asking
/// here.
pub fn cast(db: &Db, from: TyId, to: TyId) -> Option<CastRule> {
    if from == to {
        return Some(CastRule { cast: Cast::Identity, needs_unsafe: false });
    }
    by_class(db, from, to)
}

/// The cast between the classes of `from` and `to`, even when they are one
/// type: what a cast decided while a literal's type was still open, such
/// as `IntToInt` for `x as int` with `x` an untyped integer, is once the
/// type is known. On one type, each such cast changes nothing.
pub fn by_class(db: &Db, from: TyId, to: TyId) -> Option<CastRule> {
    let (from_classes, to_classes) = (classes(db, from), classes(db, to));
    let &(_, _, cast, needs_unsafe) = CASTS
        .iter()
        .find(|(f, t, _, _)| from_classes.contains(f) && to_classes.contains(t))?;
    if (cast == Cast::RefToRaw) && (pointee(db, from) != pointee(db, to)) {
        return None;
    }
    Some(CastRule { cast, needs_unsafe })
}

/// The classes `ty` belongs to; `u8` is both a byte and an integer.
fn classes(db: &Db, ty: TyId) -> &'static [Class] {
    match db.types.kind(ty) {
        TyKind::Prim(Prim::U8) => &[Byte, Int],
        TyKind::Prim(prim) if prim.is_int() => &[Int],
        TyKind::Prim(prim) if prim.is_float() => &[Float],
        TyKind::Prim(Prim::Bool) => &[Bool],
        TyKind::Prim(Prim::Char) => &[Char],
        TyKind::Var(_, VarKind::Int) => &[Int],
        TyKind::Var(_, VarKind::Float) => &[Float],
        TyKind::Enum { .. } => &[Enum],
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => &[Enum],
        TyKind::Ref { .. } => &[Ref],
        TyKind::Raw(_) => &[Raw],
        _ => &[],
    }
}

/// What a reference or raw pointer points at.
fn pointee(db: &Db, ty: TyId) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } | TyKind::Raw(to) => Some(to),
        _ => None,
    }
}
