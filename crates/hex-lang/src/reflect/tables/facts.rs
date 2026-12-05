//! What fills each field of each core reflection struct: one row per
//! field, naming the struct, the field, and the function that reads the
//! fact from the subject being described (see `Subject`).
//!
//! # How to add or change a field
//!
//! 1. Declare the field in its struct in `core.hxl`.
//! 2. Add a row `("Struct", "field", reader)` here. The reader returns a
//!    `Fact` that fits the field's declared type: `Int` for an integer,
//!    `Bool`, `Str` for `&str`, `Info` for `&TypeInfo`, `Variant` for a
//!    plain enum, `List` for a slice, `Record` for a struct.
//!
//! A renamed field needs its row renamed; a removed field needs its row
//! removed. The tests fail on a field without a row and on a row without a
//! field.

use crate::{
    db::Db,
    layout::LayoutKind,
    reflect::{Fact, Subject, Viewer},
    resolve::DefKind,
    sema::{
        display,
        items::{self, AdtKind},
        ty::{Field, TyId, TyKind},
    },
    syntax::{ast::Visibility, symbol::Symbol},
};

/// Reads a field's fact from the subject, as the viewer sees it.
pub type Fill = fn(&mut Db, Subject, Viewer) -> Fact;

#[rustfmt::skip]
const FACTS: &[(&str, &str, Fill)] = &[
    ("StructInfo",  "name",           type_name),
    ("StructInfo",  "size",           size),
    ("StructInfo",  "align",          align),
    ("StructInfo",  "fields",         fields),
    ("UnionInfo",   "name",           type_name),
    ("UnionInfo",   "size",           size),
    ("UnionInfo",   "align",          align),
    ("UnionInfo",   "tag_offset",     tag_offset),
    ("UnionInfo",   "payload_offset", payload_offset),
    ("UnionInfo",   "fields",         fields),
    ("Field",       "name",           member_name),
    ("Field",       "ty",             member_ty),
    ("Field",       "offset",         member_offset),
    ("EnumInfo",    "name",           type_name),
    ("EnumInfo",    "backing",        backing),
    ("EnumInfo",    "variants",       variants),
    ("EnumVariant", "name",           variant_name),
    ("EnumVariant", "value",          variant_value),
    ("ArrayInfo",   "elem",           inner),
    ("ArrayInfo",   "len",            array_len),
    ("ArrayInfo",   "stride",         stride),
    ("ElemInfo",    "elem",           inner),
    ("RefInfo",     "to",             inner),
    ("RefInfo",     "mutable",        mutable),
    ("FnInfo",      "params",         params),
    ("FnInfo",      "ret",            ret),
    ("AnyInfo",     "traits",         traits),
];

/// The reader for `field` of the core struct `name`.
pub fn fill(name: &str, field: &str) -> Option<Fill> {
    FACTS
        .iter()
        .find(|(s, f, _)| (*s == name) && (*f == field))
        .map(|(_, _, fill)| *fill)
}

/// Every row's struct and field, in row order.
pub fn rows() -> impl Iterator<Item = (&'static str, &'static str)> {
    FACTS.iter().map(|(s, f, _)| (*s, *f))
}

/// How a field is named: its name, or its position in a tuple.
pub fn field_name(db: &Db, field: Field) -> String {
    match field {
        Field::Named(name) => db.name(name).to_string(),
        Field::Index(index) => index.to_string(),
    }
}

// -------------------------------------------------------------------------
// Subjects

/// The type a `Subject::Type` describes.
fn whole(subject: Subject) -> TyId {
    match subject {
        Subject::Type(ty) => ty,
        other => unreachable!("a whole type is described here, not {other:?}"),
    }
}

/// The type and position of a `Subject::Field`.
fn member(subject: Subject) -> (TyId, usize) {
    match subject {
        Subject::Field { owner, index } => (owner, index),
        other => unreachable!("a field is described here, not {other:?}"),
    }
}

/// The type and position of a `Subject::Variant`.
fn enum_variant(subject: Subject) -> (TyId, usize) {
    match subject {
        Subject::Variant { owner, index } => (owner, index),
        other => unreachable!("an enum variant is described here, not {other:?}"),
    }
}

/// The names and types of every field of a struct, tuple, closure or
/// union, with the type's arguments filled in.
fn members(db: &mut Db, ty: TyId) -> Vec<(String, TyId)> {
    let (types, _) = db.fields(ty).expect("described types with fields have fields");
    let names: Vec<String> = match db.types.kind(ty) {
        TyKind::Named { def, .. } => match db.adt(def).kind.clone() {
            AdtKind::Struct(declared) | AdtKind::Union(declared) => {
                declared.iter().map(|&(field, _)| field_name(db, field)).collect()
            }
            AdtKind::Enum { .. } => unreachable!("an enum has no fields"),
        },
        TyKind::Record { fields, .. } => db
            .types
            .list(fields)
            .iter()
            .map(|&(field, _)| field_name(db, field))
            .collect(),
        _ => (0..types.len()).map(|index| index.to_string()).collect(),
    };
    names.into_iter().zip(types).collect()
}

/// Whether the viewer sees field `index` of `ty`. Only declared structs
/// and unions have private fields.
fn listed(db: &mut Db, ty: TyId, index: usize, viewer: Viewer) -> bool {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return true };
    match viewer {
        Viewer::Module(module) => items::field_visible(db, def, index, module),
        Viewer::Everywhere => {
            (items::field_vis(db, def, index) == Visibility::Pub) || (db.def(def).vis != Visibility::Pub)
        }
    }
}

/// The backing type and the variants of a plain enum.
fn enum_parts(db: &mut Db, ty: TyId) -> (TyId, Vec<(Symbol, i64)>) {
    match db.types.kind(ty) {
        TyKind::Enum { backing, variants } => (backing, db.types.list(variants).to_vec()),
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => match db.adt(def).kind.clone() {
            AdtKind::Enum { backing, variants } => (backing, variants),
            _ => unreachable!("an enum's ADT is an enum"),
        },
        _ => unreachable!("an enum is described here"),
    }
}

// -------------------------------------------------------------------------
// Readers

/// The type's name as written in source.
fn type_name(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    Fact::Str(display::show(db, whole(subject)))
}

fn size(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    Fact::Int(db.layout(whole(subject)).size as i64)
}

fn align(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    Fact::Int(db.layout(whole(subject)).align as i64)
}

/// The fields the viewer sees, each a `Field` record.
fn fields(db: &mut Db, subject: Subject, viewer: Viewer) -> Fact {
    let owner = whole(subject);
    let count = members(db, owner).len();
    let mut out = Vec::new();
    for index in 0..count {
        if listed(db, owner, index, viewer) {
            out.push(Fact::Record(Subject::Field { owner, index }));
        }
    }
    Fact::List(out)
}

fn tag_offset(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    match &db.layout(whole(subject)).kind {
        LayoutKind::Union(at) => Fact::Int(at.tag as i64),
        other => unreachable!("a union lays out as a union, not {other:?}"),
    }
}

fn payload_offset(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    match &db.layout(whole(subject)).kind {
        LayoutKind::Union(at) => Fact::Int(at.payload as i64),
        other => unreachable!("a union lays out as a union, not {other:?}"),
    }
}

fn member_name(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let (owner, index) = member(subject);
    Fact::Str(members(db, owner).swap_remove(index).0)
}

fn member_ty(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let (owner, index) = member(subject);
    Fact::Info(members(db, owner)[index].1)
}

/// A struct field's own offset; every union variant is at the payload.
/// A struct with no bytes has every field at 0.
fn member_offset(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let (owner, index) = member(subject);
    let offset = match &db.layout(owner).kind {
        LayoutKind::Fields(offsets) => offsets[index],
        LayoutKind::Union(at) => at.payload,
        LayoutKind::Zero => 0,
        other => unreachable!("a type with fields lays out with fields, not {other:?}"),
    };
    Fact::Int(offset as i64)
}

fn backing(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    Fact::Info(enum_parts(db, whole(subject)).0)
}

fn variants(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let owner = whole(subject);
    let count = enum_parts(db, owner).1.len();
    Fact::List(
        (0..count)
            .map(|index| Fact::Record(Subject::Variant { owner, index }))
            .collect(),
    )
}

fn variant_name(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let (owner, index) = enum_variant(subject);
    let name = enum_parts(db, owner).1[index].0;
    Fact::Str(db.name(name).to_string())
}

fn variant_value(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let (owner, index) = enum_variant(subject);
    Fact::Int(enum_parts(db, owner).1[index].1)
}

/// The one type inside an array, a slice, an optional, a reference, a raw
/// pointer or a `vec`.
fn inner(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let ty = whole(subject);
    let inner = match db.types.kind(ty) {
        TyKind::Optional(to) | TyKind::Raw(to) | TyKind::Ref { to, .. } => to,
        _ => db
            .element(ty)
            .expect("an array, a slice or a `vec` has an element type"),
    };
    Fact::Info(inner)
}

fn array_len(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Array(_, len) = db.types.kind(whole(subject)) else {
        unreachable!("an array is described here")
    };
    Fact::Int(
        db.types
            .poly(len)
            .as_constant()
            .expect("array lengths are concrete when reflected"),
    )
}

/// The distance between elements: the element's size.
fn stride(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Array(elem, _) = db.types.kind(whole(subject)) else {
        unreachable!("an array is described here")
    };
    Fact::Int(db.layout(elem).size as i64)
}

fn mutable(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Ref { mutable, .. } = db.types.kind(whole(subject)) else {
        unreachable!("a reference is described here")
    };
    Fact::Bool(mutable)
}

fn params(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Fn { params, .. } = db.types.kind(whole(subject)) else {
        unreachable!("a function type is described here")
    };
    Fact::List(db.types.list(params).iter().map(|&param| Fact::Info(param)).collect())
}

fn ret(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Fn { ret, .. } = db.types.kind(whole(subject)) else {
        unreachable!("a function type is described here")
    };
    Fact::Info(ret)
}

/// Each trait of an `any(..)`, written as in source, such as `Add(int)`.
fn traits(db: &mut Db, subject: Subject, _: Viewer) -> Fact {
    let TyKind::Any(traits) = db.types.kind(whole(subject)) else {
        unreachable!("an `any` is described here")
    };
    let traits: Vec<_> = db.types.trait_refs(traits).collect();
    Fact::List(
        traits
            .into_iter()
            .map(|trait_ref| Fact::Str(display::show_trait(db, trait_ref)))
            .collect(),
    )
}
