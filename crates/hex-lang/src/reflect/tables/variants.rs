//! Which `TypeInfo` variant describes each kind of type, and what its
//! payload is.
//!
//! # How to add a variant
//!
//! 1. Add it to `TypeInfo` in `core.hxl`, with its payload type.
//! 2. Add a row to `VARIANTS` naming it and its payload: `record` for a
//!    core struct filled from `facts`, `nothing` for `void`, or a function
//!    of its own.
//! 3. Return its name from `variant_of` for the types it describes.

use crate::{
    db::Db,
    reflect::{Fact, Subject},
    resolve::DefKind,
    sema::{
        items::AdtKind,
        tables::intrinsics::Intrinsic,
        ty::{Prim, TyId, TyKind},
    },
};

/// What fills a variant's payload for a type it describes.
pub type Payload = fn(&mut Db, TyId) -> Fact;

#[rustfmt::skip]
const VARIANTS: &[(&str, Payload)] = &[
    ("primitive",     primitive),
    ("struct_type",   record),
    ("union_type",    record),
    ("enum_type",     record),
    ("array_type",    record),
    ("slice_type",    record),
    ("optional_type", record),
    ("ref_type",      record),
    ("raw_type",      record),
    ("fn_type",       record),
    ("any_type",      record),
    ("vec_type",      record),
    ("string_type",   nothing),
    ("str_type",      nothing),
    ("type_type",     nothing),
];

/// The variant of core's `Primitive` naming each primitive.
#[rustfmt::skip]
const PRIMITIVES: &[(Prim, &str)] = &[
    (Prim::Bool, "Bool"), (Prim::Char, "Char"), (Prim::Void, "Void"), (Prim::Never, "Never"),
    (Prim::I8, "I8"), (Prim::I16, "I16"), (Prim::I32, "I32"), (Prim::I64, "I64"),
    (Prim::U8, "U8"), (Prim::U16, "U16"), (Prim::U32, "U32"), (Prim::U64, "U64"),
    (Prim::F32, "F32"), (Prim::F64, "F64"),
];

/// The names of the variants with rows, in row order.
pub fn names() -> impl Iterator<Item = &'static str> {
    VARIANTS.iter().map(|(name, _)| *name)
}

/// What fills the payload of `variant`.
pub fn payload(variant: &str) -> Payload {
    VARIANTS
        .iter()
        .find(|(name, _)| *name == variant)
        .map(|(_, payload)| *payload)
        .unwrap_or_else(|| panic!("`TypeInfo` variant `{variant}` has no row in `reflect::tables::variants`"))
}

/// The variant that describes `ty`, which is monomorphic.
pub fn variant_of(db: &mut Db, ty: TyId) -> &'static str {
    match db.types.kind(ty).clone() {
        TyKind::Prim(Prim::Str) => "str_type",
        TyKind::Prim(_) => "primitive",
        TyKind::Ref { .. } => "ref_type",
        TyKind::Raw(_) => "raw_type",
        TyKind::Optional(_) => "optional_type",
        TyKind::Array(..) => "array_type",
        TyKind::Slice(_) => "slice_type",
        TyKind::Fn { .. } => "fn_type",
        TyKind::Any(_) => "any_type",
        TyKind::Type(_) => "type_type",
        TyKind::Record { union: true, .. } => "union_type",
        TyKind::Record { union: false, .. } | TyKind::Closure { .. } => "struct_type",
        TyKind::Enum { .. } => "enum_type",
        TyKind::Named { def, .. } => match (db.adt(def).attrs.intrinsic, db.def(def).kind) {
            (Some(Intrinsic::Vec), _) => "vec_type",
            (Some(Intrinsic::String), _) => "string_type",
            (_, DefKind::Enum) => "enum_type",
            _ => match db.adt(def).kind {
                AdtKind::Union(_) => "union_type",
                _ => "struct_type",
            },
        },
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) | TyKind::Error => {
            unreachable!("reflection describes monomorphic types")
        }
    }
}

/// A primitive's variant of `Primitive`.
fn primitive(db: &mut Db, ty: TyId) -> Fact {
    let TyKind::Prim(prim) = db.types.kind(ty).clone() else { unreachable!("chosen for primitives") };
    let name = PRIMITIVES
        .iter()
        .find(|(p, _)| *p == prim)
        .map(|(_, name)| *name)
        .expect("every primitive but `str` has a `Primitive` variant");
    Fact::Variant(name)
}

/// A core struct describing the type, filled from `facts`.
fn record(_: &mut Db, ty: TyId) -> Fact {
    Fact::Record(Subject::Type(ty))
}

/// A `void` payload.
fn nothing(_: &mut Db, _: TyId) -> Fact {
    Fact::Void
}
