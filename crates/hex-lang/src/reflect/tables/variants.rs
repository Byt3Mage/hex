//! Which `TypeInfo` variant describes each kind of type, and what its
//! payload is.
//!
//! # How to add a variant
//!
//! 1. Add it to `TypeInfo` in `core/reflect.hxl`, with its payload type.
//! 2. Add a case to `Kind`, to `KINDS`, and to `Kind::name` and
//!    `Kind::payload`: `Payload::Record` names the core struct filled from
//!    `facts`, `Payload::Type` is the one type inside (`inner`), and
//!    `Payload::Void` is `void`.
//! 3. Return it from `variant_of` for the types it describes.
//!
//! `reflect::validate` compares all of this with the declarations when the
//! database is made, so a mismatch stops the compiler before it compiles
//! anything.

use crate::{
    db::Db,
    resolve::DefKind,
    sema::{
        items::AdtKind,
        ty::{Prim, TyId, TyKind},
    },
};

/// The kinds of type a description tells apart: one per `TypeInfo`
/// variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Primitive,
    Struct,
    Union,
    Enum,
    Array,
    Slice,
    Optional,
    Ref,
    Raw,
    Fn,
    Any,
    Str,
    Type,
    Module,
}

/// Every kind, in the order `TypeInfo` declares its variants.
pub const KINDS: [Kind; 14] = [
    Kind::Primitive,
    Kind::Struct,
    Kind::Union,
    Kind::Enum,
    Kind::Array,
    Kind::Slice,
    Kind::Optional,
    Kind::Ref,
    Kind::Raw,
    Kind::Fn,
    Kind::Any,
    Kind::Str,
    Kind::Type,
    Kind::Module,
];

/// What fills a variant's payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload {
    /// The variant of core's `Primitive` naming the primitive.
    Primitive,
    /// The core struct of this name, filled from `facts` for the whole
    /// type.
    Record(&'static str),
    /// The one type inside a slice, an optional or a raw pointer, as a
    /// `type` value (`inner`).
    Type,
    /// `void`.
    Void,
}

impl Kind {
    /// The name of the `TypeInfo` variant.
    pub fn name(self) -> &'static str {
        match self {
            Kind::Primitive => "primitive",
            Kind::Struct => "struct_type",
            Kind::Union => "union_type",
            Kind::Enum => "enum_type",
            Kind::Array => "array_type",
            Kind::Slice => "slice_type",
            Kind::Optional => "optional_type",
            Kind::Ref => "ref_type",
            Kind::Raw => "raw_type",
            Kind::Fn => "fn_type",
            Kind::Any => "any_type",
            Kind::Str => "str_type",
            Kind::Type => "type_type",
            Kind::Module => "module_type",
        }
    }

    pub fn payload(self) -> Payload {
        match self {
            Kind::Primitive => Payload::Primitive,
            Kind::Struct => Payload::Record("StructInfo"),
            Kind::Union => Payload::Record("UnionInfo"),
            Kind::Enum => Payload::Record("EnumInfo"),
            Kind::Array => Payload::Record("ArrayInfo"),
            Kind::Slice | Kind::Optional | Kind::Raw => Payload::Type,
            Kind::Ref => Payload::Record("RefInfo"),
            Kind::Fn => Payload::Record("FnInfo"),
            Kind::Any | Kind::Type => Payload::Record("ConstraintInfo"),
            Kind::Str | Kind::Module => Payload::Void,
        }
    }
}

/// The variant of core's `Primitive` naming each primitive.
#[rustfmt::skip]
pub const PRIMITIVES: &[(Prim, &str)] = &[
    (Prim::Bool, "Bool"), (Prim::Char, "Char"), (Prim::Void, "Void"), (Prim::Never, "Never"),
    (Prim::I8, "I8"), (Prim::I16, "I16"), (Prim::I32, "I32"), (Prim::I64, "I64"),
    (Prim::U8, "U8"), (Prim::U16, "U16"), (Prim::U32, "U32"), (Prim::U64, "U64"),
    (Prim::F32, "F32"), (Prim::F64, "F64"),
];

/// The kind of `ty`, or `None` for a type that is not monomorphic, which
/// has no description.
pub fn variant_of(db: &mut Db, ty: TyId) -> Option<Kind> {
    Some(match db.types.kind(ty) {
        TyKind::Prim(Prim::Str) => Kind::Str,
        TyKind::Prim(Prim::Module) => Kind::Module,
        TyKind::Prim(_) => Kind::Primitive,
        TyKind::Ref { .. } => Kind::Ref,
        TyKind::Raw(_) => Kind::Raw,
        TyKind::Optional(_) => Kind::Optional,
        TyKind::Array(..) => Kind::Array,
        TyKind::Slice(_) => Kind::Slice,
        TyKind::Fn { .. } => Kind::Fn,
        TyKind::Any(_) => Kind::Any,
        TyKind::Type(_) => Kind::Type,
        TyKind::Record { union: true, .. } => Kind::Union,
        TyKind::Record { union: false, .. } | TyKind::Closure { .. } => Kind::Struct,
        TyKind::Enum { .. } => Kind::Enum,
        TyKind::Named { def, .. } => match (db.def(def).kind, &db.adt(def).kind) {
            (DefKind::Enum, _) => Kind::Enum,
            (_, AdtKind::Union(_)) => Kind::Union,
            _ => Kind::Struct,
        },
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) | TyKind::Error(_) => {
            return None;
        }
    })
}

/// The name of the variant of core's `Primitive` naming `ty`, or `None`
/// for a type that is not a primitive with one.
pub fn primitive(db: &mut Db, ty: TyId) -> Option<&'static str> {
    let TyKind::Prim(prim) = db.types.kind(ty) else { return None };
    PRIMITIVES.iter().find(|(p, _)| *p == prim).map(|(_, name)| *name)
}

/// The one type inside a slice, an optional or a raw pointer, which
/// `Payload::Type` gives; `None` for any other type.
pub fn inner(db: &mut Db, ty: TyId) -> Option<TyId> {
    match db.types.kind(ty) {
        TyKind::Slice(elem) | TyKind::Optional(elem) | TyKind::Raw(elem) => Some(elem),
        _ => None,
    }
}
