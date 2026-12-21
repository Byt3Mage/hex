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
//!    `Seen` for an integer that depends on where the description is
//!    written, `OptInt` for an optional integer, `Bool`, `Str` for `&str`,
//!    `Type` for `type`, `OptType` for `?type`, `Variant` for a plain enum, `Types` and `Strs`
//!    for slices of those, `Args` for a slice of `TypeArg`, `Attrs` for a
//!    slice of `Attr`, `Records` for a slice of a core struct.
//!
//! A renamed field needs its row renamed; a removed field needs its row
//! removed. `reflect::validate` refuses a field without a row and a row
//! without a field.
//!
//! A reader gives `None` only for a subject it does not describe, which a
//! validated table never asks it for: `variant_of` chooses each record by
//! the kind of the type, and each row of the record reads only that kind.

use crate::{
    comptime::ConstError,
    db::Db,
    layout::LayoutKind,
    reflect::Subject,
    resolve::{DefId, DefKind},
    sema::{
        attrs::{self, AttrValue, Target},
        items::{self, AdtKind},
        ty::{Arg, Field, List, TyId, TyKind},
    },
    syntax::symbol::Symbol,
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
/// it from the subject.
#[derive(Clone, Copy)]
pub enum Fill {
    Int(fn(&mut Db, Subject) -> Option<i128>),
    /// An integer that depends on the module the description is written
    /// in, such as how many fields it leaves out.
    Seen(fn(&mut Db, Subject, DefId) -> Option<i128>),
    /// An optional integer: the outer `None` for a subject the reader does
    /// not describe, the inner one for `null`.
    OptInt(fn(&mut Db, Subject) -> Option<Option<i128>>),
    Bool(fn(&mut Db, Subject) -> Option<bool>),
    Str(fn(&mut Db, Subject) -> Option<String>),
    /// A `type` value.
    Type(fn(&mut Db, Subject) -> Option<TyId>),
    /// An optional `type` value: the outer `None` for a subject the reader
    /// does not describe, the inner one for `null`.
    OptType(fn(&mut Db, Subject) -> Option<Option<TyId>>),
    /// A variant of the core enum `enum`, given by its position in
    /// `names`, the variants the reader can give.
    Variant {
        enum_name: &'static str,
        names: &'static [&'static str],
        read: fn(&mut Db, Subject) -> Option<usize>,
    },
    /// A slice of `type` values.
    Types(fn(&mut Db, Subject) -> Option<Vec<TyId>>),
    /// A slice of `&str`.
    Strs(fn(&mut Db, Subject) -> Option<Vec<String>>),
    /// A slice of the core union `TypeArg`, one per argument.
    Args(fn(&mut Db, Subject) -> Option<Vec<Arg>>),
    /// The user attributes on the subject (`sema::attrs`), a slice of the
    /// core struct `Attr`: the outer `None` for a subject the reader does
    /// not describe, an error for an attribute that could not be computed.
    Attrs(fn(&mut Db, Subject) -> Option<Result<Vec<AttrValue>, ConstError>>),
    /// A slice of the core struct `name`, each describing what `of` says,
    /// as the module the description is written in sees them.
    Records {
        name: &'static str,
        of: Of,
        read: fn(&mut Db, Subject, DefId) -> Option<Vec<Subject>>,
    },
}

#[rustfmt::skip]
const FACTS: &[(&str, &str, Of, Fill)] = &[
    ("StructInfo",  "name",       Of::Type,    Fill::Str(type_name)),
    ("StructInfo",  "kind",       Of::Type,    STRUCT_KIND),
    ("StructInfo",  "args",       Of::Type,    Fill::Args(type_args)),
    ("StructInfo",  "fields",     Of::Type,    FIELDS),
    ("StructInfo",  "hidden",     Of::Type,    Fill::Seen(hidden)),
    ("StructInfo",  "attrs",      Of::Type,    Fill::Attrs(type_attrs)),
    ("UnionInfo",   "name",       Of::Type,    Fill::Str(type_name)),
    ("UnionInfo",   "kind",       Of::Type,    UNION_KIND),
    ("UnionInfo",   "args",       Of::Type,    Fill::Args(type_args)),
    ("UnionInfo",   "fields",     Of::Type,    FIELDS),
    ("UnionInfo",   "hidden",     Of::Type,    Fill::Seen(hidden)),
    ("UnionInfo",   "attrs",      Of::Type,    Fill::Attrs(type_attrs)),
    ("Field",       "name",       Of::Field,   Fill::Str(member_name)),
    ("Field",       "ty",         Of::Field,   Fill::Type(member_ty)),
    ("Field",       "attrs",      Of::Field,   Fill::Attrs(member_attrs)),
    ("Field",       "owner",      Of::Field,   Fill::OptType(member_owner)),
    ("Field",       "index",      Of::Field,   Fill::Int(member_index)),
    ("EnumInfo",    "name",       Of::Type,    Fill::Str(type_name)),
    ("EnumInfo",    "kind",       Of::Type,    ENUM_KIND),
    ("EnumInfo",    "backing",    Of::Type,    Fill::Type(backing)),
    ("EnumInfo",    "variants",   Of::Type,    Fill::Records { name: "EnumVariant", of: Of::Variant, read: variants }),
    ("EnumInfo",    "attrs",      Of::Type,    Fill::Attrs(type_attrs)),
    ("EnumVariant", "name",       Of::Variant, Fill::Str(variant_name)),
    ("EnumVariant", "value",      Of::Variant, Fill::Int(variant_value)),
    ("EnumVariant", "attrs",      Of::Variant, Fill::Attrs(variant_attrs)),
    ("ArrayInfo",   "elem",       Of::Type,    Fill::Type(element)),
    ("ArrayInfo",   "len",        Of::Type,    Fill::Int(array_len)),
    ("RefInfo",     "to",         Of::Type,    Fill::Type(pointee)),
    ("RefInfo",     "mutable",    Of::Type,    Fill::Bool(mutable)),
    ("FnInfo",      "params",     Of::Type,    Fill::Types(params)),
    ("FnInfo",      "ret",        Of::Type,    Fill::Type(ret)),
    ("AnyInfo",     "traits",     Of::Type,    Fill::Strs(traits)),
    ("Layout",      "size",       Of::Type,    Fill::Int(size)),
    ("Layout",      "align",      Of::Type,    Fill::Int(align)),
    ("Layout",      "tag_offset", Of::Type,    Fill::OptInt(tag_offset)),
];

/// A struct's `fields`: a `Field` for each field the module sees.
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

const ENUM_KIND: Fill = Fill::Variant {
    enum_name: "EnumKind",
    names: &["Named", "Anonymous"],
    read: enum_kind,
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

/// Whether `module` can name field `index` of `ty`. Only declared structs
/// and unions have private fields.
fn listed(db: &mut Db, ty: TyId, index: usize, module: DefId) -> bool {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return true };
    items::field_visible(db, def, index, module)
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

/// A named type's canonical path, without its arguments, as ABI names
/// write it: `List`, `game::Health`. Anonymous types, tuples and closures
/// have none, and give `""`.
fn type_name(db: &mut Db, subject: Subject) -> Option<String> {
    let mut out = String::new();
    if let TyKind::Named { def, .. } = db.types.kind(whole(subject)?) {
        let _ = crate::sema::display::write_path(db, def, &mut out);
    }
    Some(out)
}

/// A named type's arguments, in parameter order; none for any other type.
fn type_args(db: &mut Db, subject: Subject) -> Option<Vec<Arg>> {
    Some(match db.types.kind(whole(subject)?) {
        TyKind::Named { args, .. } => db.types.list(args).to_vec(),
        _ => Vec::new(),
    })
}

fn size(db: &mut Db, subject: Subject) -> Option<i128> {
    Some(db.layout(whole(subject)?).size as i128)
}

fn align(db: &mut Db, subject: Subject) -> Option<i128> {
    Some(db.layout(whole(subject)?).align as i128)
}

/// The fields the module sees, each a `Field` record.
fn fields(db: &mut Db, subject: Subject, module: DefId) -> Option<Vec<Subject>> {
    let owner = whole(subject)?;
    let count = members(db, owner)?.len();
    let mut out = Vec::new();
    for index in 0..count {
        if listed(db, owner, index, module) {
            out.push(Subject::Field { owner, index });
        }
    }
    Some(out)
}

/// How many fields the module does not see.
fn hidden(db: &mut Db, subject: Subject, module: DefId) -> Option<i128> {
    let owner = whole(subject)?;
    let count = members(db, owner)?.len();
    let mut out = 0;
    for index in 0..count {
        if !listed(db, owner, index, module) {
            out += 1;
        }
    }
    Some(out)
}

/// Where a union keeps its tag; `null` for any other type.
fn tag_offset(db: &mut Db, subject: Subject) -> Option<Option<i128>> {
    Some(match &db.layout(whole(subject)?).kind {
        LayoutKind::Union(at) => Some(i128::from(at.tag)),
        _ => None,
    })
}

fn member_name(db: &mut Db, subject: Subject) -> Option<String> {
    let (owner, index) = member(subject)?;
    members(db, owner)?.into_iter().nth(index).map(|(name, _)| name)
}

fn member_ty(db: &mut Db, subject: Subject) -> Option<TyId> {
    let (owner, index) = member(subject)?;
    members(db, owner)?.get(index).map(|&(_, ty)| ty)
}

/// The user attributes on a named type; an anonymous one carries none.
fn type_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    Some(match db.types.kind(whole(subject)?) {
        TyKind::Named { def, args } => attrs::values(db, def, Target::Item, args),
        _ => Ok(Vec::new()),
    })
}

/// The user attributes on a field of a declared struct or union; those of
/// an anonymous type, a tuple or a closure carry none.
fn member_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    let (owner, index) = member(subject)?;
    Some(match db.types.kind(owner) {
        TyKind::Named { def, args } => attrs::values(db, def, Target::Field(index), args),
        _ => Ok(Vec::new()),
    })
}

/// The user attributes on a variant of a declared plain enum, which is
/// never generic; an anonymous enum's carry none.
fn variant_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    let Subject::Variant { owner, index } = subject else { return None };
    Some(match db.types.kind(owner) {
        TyKind::Named { def, .. } => attrs::values(db, def, Target::Variant(index), List::EMPTY),
        _ => Ok(Vec::new()),
    })
}

/// The type a field belongs to, which a description's `Field` always
/// records.
fn member_owner(_: &mut Db, subject: Subject) -> Option<Option<TyId>> {
    let (owner, _) = member(subject)?;
    Some(Some(owner))
}

/// A field's position in its type, counting every field.
fn member_index(_: &mut Db, subject: Subject) -> Option<i128> {
    let (_, index) = member(subject)?;
    Some(index as i128)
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

/// An enum's variant of `EnumKind`, by its position in `ENUM_KIND`'s names.
fn enum_kind(db: &mut Db, subject: Subject) -> Option<usize> {
    Some(match db.types.kind(whole(subject)?) {
        TyKind::Enum { .. } => 1,
        _ => 0,
    })
}

fn backing(db: &mut Db, subject: Subject) -> Option<TyId> {
    Some(enum_parts(db, whole(subject)?)?.0)
}

fn variants(db: &mut Db, subject: Subject, _: DefId) -> Option<Vec<Subject>> {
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

fn element(db: &mut Db, subject: Subject) -> Option<TyId> {
    let TyKind::Array(elem, _) = db.types.kind(whole(subject)?) else { return None };
    Some(elem)
}

fn array_len(db: &mut Db, subject: Subject) -> Option<i128> {
    let TyKind::Array(_, len) = db.types.kind(whole(subject)?) else { return None };
    db.types.poly(len).as_constant()
}

fn pointee(db: &mut Db, subject: Subject) -> Option<TyId> {
    let TyKind::Ref { to, .. } = db.types.kind(whole(subject)?) else { return None };
    Some(to)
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
            .map(|trait_ref| crate::sema::display::show_trait(db, trait_ref))
            .collect(),
    )
}
