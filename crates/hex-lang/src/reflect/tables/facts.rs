//! What fills each field of each core reflection struct: one row per
//! field, naming the struct, the field, what the struct describes, and the
//! function that reads the fact from it (see `Subject`).
//!
//! A row's `Fill` says by its case what kind of fact its function gives,
//! so the fact always has the kind the row declares; `reflect::validate`
//! checks each kind against the field's declared type, when the database
//! is made.
//!
//! # How to add or change a field
//!
//! 1. Declare the field in its struct in `core/reflect.hxl`.
//! 2. Add a row `("Struct", "field", Of::…, Fill::…(reader))` here. The case
//!    of `Fill` fits the field's declared type: `Int` for an integer,
//!    `Bool`, `Str` for `&str`, `Info` for `&TypeInfo`, `Variant` for a
//!    plain enum, `Infos` and `Strs` for slices of those, `Records` for a
//!    slice of a core struct.
//!
//! A renamed field needs its row renamed; a removed field needs its row
//! removed. `reflect::validate` refuses a field without a row and a row
//! without a field.
//!
//! A reader gives `None` only for a subject it does not describe, which a
//! validated table never asks it for: `variant_of` chooses each record by
//! the kind of the type, and each row of the record reads only that kind.

use crate::{
    db::Db,
    layout::LayoutKind,
    reflect::{Subject, Viewer},
    resolve::DefKind,
    sema::{
        display,
        items::{self, AdtKind},
        ty::{Field, TyId, TyKind},
    },
    syntax::{ast::Visibility, symbol::Symbol},
};

/// What a core struct describes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
    /// A whole type (`Subject::Type`).
    Type,
    /// A field of a type (`Subject::Field`).
    Field,
    /// A variant of a plain enum (`Subject::Variant`).
    Variant,
}

/// How a field is filled: the kind of fact, and the function that reads
/// it from the subject as the viewer sees it.
#[derive(Clone, Copy)]
pub enum Fill {
    Int(fn(&mut Db, Subject) -> Option<i128>),
    Bool(fn(&mut Db, Subject) -> Option<bool>),
    Str(fn(&mut Db, Subject) -> Option<String>),
    /// A `&TypeInfo`: the description of the type read.
    Info(fn(&mut Db, Subject) -> Option<TyId>),
    /// A variant of the core enum `enum`, given by its position in
    /// `names`, the variants the reader can give.
    Variant {
        enum_name: &'static str,
        names: &'static [&'static str],
        read: fn(&mut Db, Subject) -> Option<usize>,
    },
    /// A slice of `&TypeInfo`.
    Infos(fn(&mut Db, Subject) -> Option<Vec<TyId>>),
    /// A slice of `&str`.
    Strs(fn(&mut Db, Subject) -> Option<Vec<String>>),
    /// A slice of the core struct `name`, each describing what `of` says.
    Records {
        name: &'static str,
        of: Of,
        read: fn(&mut Db, Subject, Viewer) -> Option<Vec<Subject>>,
    },
}

#[rustfmt::skip]
const FACTS: &[(&str, &str, Of, Fill)] = &[
    ("StructInfo",  "name",           Of::Type,    Fill::Str(type_name)),
    ("StructInfo",  "kind",           Of::Type,    STRUCT_KIND),
    ("StructInfo",  "size",           Of::Type,    Fill::Int(size)),
    ("StructInfo",  "align",          Of::Type,    Fill::Int(align)),
    ("StructInfo",  "fields",         Of::Type,    FIELDS),
    ("UnionInfo",   "name",           Of::Type,    Fill::Str(type_name)),
    ("UnionInfo",   "kind",           Of::Type,    UNION_KIND),
    ("UnionInfo",   "size",           Of::Type,    Fill::Int(size)),
    ("UnionInfo",   "align",          Of::Type,    Fill::Int(align)),
    ("UnionInfo",   "tag_offset",     Of::Type,    Fill::Int(tag_offset)),
    ("UnionInfo",   "payload_offset", Of::Type,    Fill::Int(payload_offset)),
    ("UnionInfo",   "fields",         Of::Type,    FIELDS),
    ("Field",       "name",           Of::Field,   Fill::Str(member_name)),
    ("Field",       "ty",             Of::Field,   Fill::Info(member_ty)),
    ("Field",       "offset",         Of::Field,   Fill::Int(member_offset)),
    ("EnumInfo",    "name",           Of::Type,    Fill::Str(type_name)),
    ("EnumInfo",    "backing",        Of::Type,    Fill::Info(backing)),
    ("EnumInfo",    "variants",       Of::Type,    Fill::Records { name: "EnumVariant", of: Of::Variant, read: variants }),
    ("EnumVariant", "name",           Of::Variant, Fill::Str(variant_name)),
    ("EnumVariant", "value",          Of::Variant, Fill::Int(variant_value)),
    ("ArrayInfo",   "elem",           Of::Type,    Fill::Info(inner)),
    ("ArrayInfo",   "len",            Of::Type,    Fill::Int(array_len)),
    ("ArrayInfo",   "stride",         Of::Type,    Fill::Int(stride)),
    ("ElemInfo",    "elem",           Of::Type,    Fill::Info(inner)),
    ("RefInfo",     "to",             Of::Type,    Fill::Info(inner)),
    ("RefInfo",     "mutable",        Of::Type,    Fill::Bool(mutable)),
    ("FnInfo",      "params",         Of::Type,    Fill::Infos(params)),
    ("FnInfo",      "ret",            Of::Type,    Fill::Info(ret)),
    ("AnyInfo",     "traits",         Of::Type,    Fill::Strs(traits)),
];

/// A struct's `fields`: a `Field` for each field the viewer sees.
const FIELDS: Fill = Fill::Records { name: "Field", of: Of::Field, read: fields };

const STRUCT_KIND: Fill = Fill::Variant {
    enum_name: "StructKind",
    names: &["Named", "Anonymous", "Tuple", "Closure"],
    read: struct_kind,
};

const UNION_KIND: Fill = Fill::Variant {
    enum_name: "UnionKind",
    names: &["Named", "Anonymous"],
    read: union_kind,
};

/// The row for `field` of the core struct `name`: what the struct
/// describes, and how the field is filled.
pub fn row(name: &str, field: &str) -> Option<(Of, Fill)> {
    FACTS
        .iter()
        .find(|(s, f, _, _)| (*s == name) && (*f == field))
        .map(|&(_, _, of, fill)| (of, fill))
}

/// Every row's struct and field, in row order.
pub fn rows() -> impl Iterator<Item = (&'static str, &'static str)> {
    FACTS.iter().map(|(s, f, _, _)| (*s, *f))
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
fn whole(subject: Subject) -> Option<TyId> {
    match subject {
        Subject::Type(ty) => Some(ty),
        _ => None,
    }
}

/// The type and position of a `Subject::Field`.
fn member(subject: Subject) -> Option<(TyId, usize)> {
    match subject {
        Subject::Field { owner, index } => Some((owner, index)),
        _ => None,
    }
}

/// The type and position of a `Subject::Variant`.
fn enum_variant(subject: Subject) -> Option<(TyId, usize)> {
    match subject {
        Subject::Variant { owner, index } => Some((owner, index)),
        _ => None,
    }
}

/// The names and types of every field of a struct, tuple, closure or
/// union, with the type's arguments filled in.
fn members(db: &mut Db, ty: TyId) -> Option<Vec<(String, TyId)>> {
    let (types, _) = db.fields(ty)?;
    let names: Vec<String> = match db.types.kind(ty) {
        TyKind::Named { def, .. } => match db.adt(def).kind.clone() {
            AdtKind::Struct(declared) | AdtKind::Union(declared) => {
                declared.iter().map(|&(field, _)| field_name(db, field)).collect()
            }
            AdtKind::Enum { .. } => return None,
        },
        TyKind::Record { fields, .. } => db
            .types
            .list(fields)
            .iter()
            .map(|&(field, _)| field_name(db, field))
            .collect(),
        _ => (0..types.len()).map(|index| index.to_string()).collect(),
    };
    Some(names.into_iter().zip(types).collect())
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
fn enum_parts(db: &mut Db, ty: TyId) -> Option<(TyId, Vec<(Symbol, i128)>)> {
    match db.types.kind(ty) {
        TyKind::Enum { backing, variants } => Some((backing, db.types.list(variants).to_vec())),
        TyKind::Named { def, .. } if db.def(def).kind == DefKind::Enum => match db.adt(def).kind.clone() {
            AdtKind::Enum { backing, variants } => Some((backing, variants)),
            _ => None,
        },
        _ => None,
    }
}

// -------------------------------------------------------------------------
// Readers

/// The type's name as written in source.
fn type_name(db: &mut Db, subject: Subject) -> Option<String> {
    Some(display::show(db, whole(subject)?))
}

fn size(db: &mut Db, subject: Subject) -> Option<i128> {
    Some(db.layout(whole(subject)?).size as i128)
}

fn align(db: &mut Db, subject: Subject) -> Option<i128> {
    Some(db.layout(whole(subject)?).align as i128)
}

/// The fields the viewer sees, each a `Field` record.
fn fields(db: &mut Db, subject: Subject, viewer: Viewer) -> Option<Vec<Subject>> {
    let owner = whole(subject)?;
    let count = members(db, owner)?.len();
    let mut out = Vec::new();
    for index in 0..count {
        if listed(db, owner, index, viewer) {
            out.push(Subject::Field { owner, index });
        }
    }
    Some(out)
}

fn tag_offset(db: &mut Db, subject: Subject) -> Option<i128> {
    match &db.layout(whole(subject)?).kind {
        LayoutKind::Union(at) => Some(i128::from(at.tag)),
        _ => None,
    }
}

fn payload_offset(db: &mut Db, subject: Subject) -> Option<i128> {
    match &db.layout(whole(subject)?).kind {
        LayoutKind::Union(at) => Some(i128::from(at.payload)),
        _ => None,
    }
}

fn member_name(db: &mut Db, subject: Subject) -> Option<String> {
    let (owner, index) = member(subject)?;
    members(db, owner)?.into_iter().nth(index).map(|(name, _)| name)
}

fn member_ty(db: &mut Db, subject: Subject) -> Option<TyId> {
    let (owner, index) = member(subject)?;
    members(db, owner)?.get(index).map(|&(_, ty)| ty)
}

/// A struct field's own offset; every union variant is at the payload.
/// A struct with no bytes has every field at 0.
fn member_offset(db: &mut Db, subject: Subject) -> Option<i128> {
    let (owner, index) = member(subject)?;
    let offset = match &db.layout(owner).kind {
        LayoutKind::Fields(offsets) => *offsets.get(index)?,
        LayoutKind::Union(at) => at.payload,
        LayoutKind::Zero => 0,
        _ => return None,
    };
    Some(offset as i128)
}

/// A struct's variant of `StructKind`, by its position in `STRUCT_KIND`'s
/// names: a declared struct is `Named` even when its fields are
/// positional.
fn struct_kind(db: &mut Db, subject: Subject) -> Option<usize> {
    Some(match db.types.kind(whole(subject)?) {
        TyKind::Closure { .. } => 3,
        TyKind::Record { fields, .. } => match db.types.list(fields).first() {
            Some(&(Field::Index(_), _)) => 2,
            _ => 1,
        },
        _ => 0,
    })
}

/// A union's variant of `UnionKind`, by its position in `UNION_KIND`'s
/// names.
fn union_kind(db: &mut Db, subject: Subject) -> Option<usize> {
    Some(match db.types.kind(whole(subject)?) {
        TyKind::Record { .. } => 1,
        _ => 0,
    })
}

fn backing(db: &mut Db, subject: Subject) -> Option<TyId> {
    Some(enum_parts(db, whole(subject)?)?.0)
}

fn variants(db: &mut Db, subject: Subject, _: Viewer) -> Option<Vec<Subject>> {
    let owner = whole(subject)?;
    let count = enum_parts(db, owner)?.1.len();
    Some((0..count).map(|index| Subject::Variant { owner, index }).collect())
}

fn variant_name(db: &mut Db, subject: Subject) -> Option<String> {
    let (owner, index) = enum_variant(subject)?;
    let name = enum_parts(db, owner)?.1.get(index)?.0;
    Some(db.name(name).to_string())
}

fn variant_value(db: &mut Db, subject: Subject) -> Option<i128> {
    let (owner, index) = enum_variant(subject)?;
    Some(enum_parts(db, owner)?.1.get(index)?.1)
}

/// The one type inside an array, a slice, an optional, a reference or a raw
/// pointer.
fn inner(db: &mut Db, subject: Subject) -> Option<TyId> {
    let ty = whole(subject)?;
    match db.types.kind(ty) {
        TyKind::Optional(to) | TyKind::Raw(to) | TyKind::Ref { to, .. } => Some(to),
        _ => db.element(ty),
    }
}

fn array_len(db: &mut Db, subject: Subject) -> Option<i128> {
    let TyKind::Array(_, len) = db.types.kind(whole(subject)?) else { return None };
    db.types.poly(len).as_constant()
}

/// The distance between elements: the element's size.
fn stride(db: &mut Db, subject: Subject) -> Option<i128> {
    let TyKind::Array(elem, _) = db.types.kind(whole(subject)?) else { return None };
    Some(db.layout(elem).size as i128)
}

fn mutable(db: &mut Db, subject: Subject) -> Option<bool> {
    let TyKind::Ref { mutable, .. } = db.types.kind(whole(subject)?) else { return None };
    Some(mutable)
}

fn params(db: &mut Db, subject: Subject) -> Option<Vec<TyId>> {
    let TyKind::Fn { params, .. } = db.types.kind(whole(subject)?) else { return None };
    Some(db.types.list(params).to_vec())
}

fn ret(db: &mut Db, subject: Subject) -> Option<TyId> {
    let TyKind::Fn { ret, .. } = db.types.kind(whole(subject)?) else { return None };
    Some(ret)
}

/// Each trait of an `any(..)`, written as in source, such as `Add(int)`.
fn traits(db: &mut Db, subject: Subject) -> Option<Vec<String>> {
    let TyKind::Any(traits) = db.types.kind(whole(subject)?) else { return None };
    let traits: Vec<_> = db.types.trait_refs(traits).collect();
    Some(
        traits
            .into_iter()
            .map(|trait_ref| display::show_trait(db, trait_ref))
            .collect(),
    )
}
