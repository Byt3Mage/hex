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
//!    `Type` for `type`, `OptType` for `?type`, `Variant` for a plain enum,
//!    `Choice` for a core union whose variants hold records, types or
//!    modules, `Types` and `Strs` for slices of those, `Args` for a slice
//!    of `TypeArg`, `Attrs` for a slice of `Attr`, `Records` for a slice of
//!    a core struct.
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
    reflect::{Source, Subject},
    resolve::{DefId, DefKind},
    sema::{
        attrs::{self, AttrValue, Target},
        impls,
        items::{self, AdtKind},
        subst::Subst,
        traits,
        ty::{Arg, Field, List, TraitRef, TyId, TyKind},
    },
    syntax::{
        ast::{ItemKind, PatKind},
        symbol::Symbol,
    },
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
    /// A declaration (`Subject::Decl`).
    Decl,
    /// A parameter of a function declaration (`Subject::Param`).
    Param,
    /// A trait of a constraint (`Subject::Trait`).
    Trait,
}

/// What a variant of a core union filled by `Fill::Choice` holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carries {
    /// The core struct of this name, describing what `Of` says.
    Record(&'static str, Of),
    /// A `?type`.
    OptType,
    /// A `type`.
    Type,
    /// A `module`.
    Module,
}

/// The value a `Fill::Choice` reader gives its chosen variant, of the kind
/// that variant `Carries`.
#[derive(Clone, Copy, Debug)]
pub enum Choice {
    Record(Subject),
    OptType(Option<TyId>),
    Type(TyId),
    Module(DefId),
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
    /// A variant of the core union `union_name`: the reader gives the
    /// position of the variant in `variants`, which says what each holds,
    /// and its value.
    Choice {
        union_name: &'static str,
        variants: &'static [(&'static str, Carries)],
        read: fn(&mut Db, Subject) -> Option<(usize, Choice)>,
    },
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
    ("ConstraintInfo", "traits",  Of::Type,    Fill::Records { name: "TraitInfo", of: Of::Trait, read: constraint_traits }),
    ("TraitInfo",   "name",       Of::Trait,   Fill::Str(trait_name)),
    ("TraitInfo",   "args",       Of::Trait,   Fill::Args(trait_args)),
    ("TraitInfo",   "supers",     Of::Trait,   Fill::Types(trait_supers)),
    ("TraitInfo",   "decls",      Of::Trait,   Fill::Records { name: "Decl", of: Of::Decl, read: trait_decls }),
    ("TraitInfo",   "attrs",      Of::Trait,   Fill::Attrs(trait_attrs)),
    ("TraitInfo",   "of",         Of::Trait,   Fill::Type(trait_constraint)),
    ("Decl",        "name",       Of::Decl,    Fill::Str(decl_name)),
    ("Decl",        "kind",       Of::Decl,    DECL_KIND),
    ("Decl",        "attrs",      Of::Decl,    Fill::Attrs(decl_attrs)),
    ("Decl",        "from",       Of::Decl,    DECL_FROM),
    ("Decl",        "item",       Of::Decl,    Fill::Int(decl_item)),
    ("FnDecl",      "generic",    Of::Decl,    Fill::Bool(fn_generic)),
    ("FnDecl",      "params",     Of::Decl,    Fill::Records { name: "Param", of: Of::Param, read: fn_params }),
    ("FnDecl",      "ret",        Of::Decl,    Fill::OptType(fn_ret)),
    ("Param",       "name",       Of::Param,   Fill::Str(param_name)),
    ("Param",       "is_comptime", Of::Param,  Fill::Bool(param_comptime)),
    ("Param",       "ty",         Of::Param,   Fill::OptType(param_ty)),
    ("Param",       "attrs",      Of::Param,   Fill::Attrs(param_attrs)),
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

/// A `Decl`'s `kind`: what kind of item it declares.
const DECL_KIND: Fill = Fill::Choice {
    union_name: "DeclKind",
    variants: &[
        ("func", Carries::Record("FnDecl", Of::Decl)),
        ("constant", Carries::OptType),
        ("type_decl", Carries::OptType),
        ("module_decl", Carries::Module),
        ("trait_decl", Carries::OptType),
    ],
    read: decl_kind,
};

/// A `Decl`'s `from`: what it was listed from.
const DECL_FROM: Fill = Fill::Choice {
    union_name: "DeclFrom",
    variants: &[("module_decls", Carries::Module), ("type_decls", Carries::Type)],
    read: decl_from,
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

// -------------------------------------------------------------------------
// Constraints and traits

/// The traits of a `type(..)` or an `any(..)`, in canonical order (spec
/// 8.1.3): sorted by path, as an `any(..)` keeps them.
fn constraint_traits(db: &mut Db, subject: Subject, _: DefId) -> Option<Vec<Subject>> {
    let listed = match db.types.kind(whole(subject)?) {
        TyKind::Type(listed) | TyKind::Any(listed) => listed,
        _ => return None,
    };
    let refs: Vec<TraitRef> = db.types.trait_refs(listed).collect();
    let canonical = traits::object_traits(db, refs);
    Some(
        (0..canonical.len())
            .map(|i| Subject::Trait(db.types.at(canonical, i)))
            .collect(),
    )
}

/// The trait reference a `Subject::Trait` describes.
fn trait_of(db: &Db, subject: Subject) -> Option<TraitRef> {
    match subject {
        Subject::Trait(id) => Some(db.types.trait_ref(id)),
        _ => None,
    }
}

/// A trait's canonical path, as ABI names write it.
fn trait_name(db: &mut Db, subject: Subject) -> Option<String> {
    let trait_ref = trait_of(db, subject)?;
    let mut out = String::new();
    let _ = crate::sema::display::write_path(db, trait_ref.def, &mut out);
    Some(out)
}

fn trait_args(db: &mut Db, subject: Subject) -> Option<Vec<Arg>> {
    let trait_ref = trait_of(db, subject)?;
    Some(db.types.list(trait_ref.args).to_vec())
}

/// A trait's direct supertraits, each as the constraint `type(S)` with the
/// trait's arguments in place of its parameters.
fn trait_supers(db: &mut Db, subject: Subject) -> Option<Vec<TyId>> {
    let trait_ref = trait_of(db, subject)?;
    let self_ty = db.types.intern(TyKind::Param(crate::sema::ty::GenericId {
        owner: trait_ref.def,
        index: crate::sema::ty::GenericId::SELF,
    }));
    let supers = traits::supertraits(db, trait_ref, self_ty);
    Some(supers.into_iter().map(|sup| constraint(db, sup)).collect())
}

/// A trait's items the module sees, listed from the constraint `type(K)`.
fn trait_decls(db: &mut Db, subject: Subject, module: DefId) -> Option<Vec<Subject>> {
    let trait_ref = trait_of(db, subject)?;
    let from = Source::Type(constraint(db, trait_ref));
    decl_subjects(db, from, module)
}

/// The user attributes on a trait, which never name its parameters.
fn trait_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    let trait_ref = trait_of(db, subject)?;
    Some(attrs::values(db, trait_ref.def, Target::Item, List::EMPTY))
}

/// The constraint `type(K(args))` of one trait, which `@reify` builds
/// from.
fn trait_constraint(db: &mut Db, subject: Subject) -> Option<TyId> {
    let trait_ref = trait_of(db, subject)?;
    Some(constraint(db, trait_ref))
}

/// The constraint `type(K)` of the one trait `trait_ref`.
pub fn constraint(db: &mut Db, trait_ref: TraitRef) -> TyId {
    let id = db.types.intern_trait_ref(trait_ref);
    let list = db.types.intern_list(&[id]);
    db.types.intern(TyKind::Type(list))
}

// -------------------------------------------------------------------------
// Declarations

/// The declarations `from` lists that `module` sees, in declaration order
/// (spec 7.8.10); `None` for a type that lists none, which is neither a
/// named type nor a constraint with exactly one trait.
pub fn decl_subjects(db: &mut Db, from: Source, module: DefId) -> Option<Vec<Subject>> {
    let mut items = Vec::new();
    match from {
        Source::Module(of) => {
            for &item in items::children(db, of).iter() {
                let data = db.def(item);
                if (data.kind != DefKind::Impl) && data.name.is_some() {
                    items.push(item);
                }
            }
        }
        Source::Type(ty) => match db.types.kind(ty) {
            TyKind::Named { .. } => {
                let head = impls::head_of(&mut db.types, ty)?;
                let table = db.impl_table();
                for &impl_def in table.inherent(head) {
                    let Some(subst) = impls::match_head(db, impl_def, ty) else { continue };
                    if traits::bounds_hold(db, impl_def, &subst) != Some(true) {
                        continue;
                    }
                    for &item in items::children(db, impl_def).iter() {
                        if matches!(db.def(item).kind, DefKind::Fn | DefKind::Const) {
                            items.push(item);
                        }
                    }
                }
            }
            TyKind::Type(listed) if listed.len() == 1 => {
                let trait_ref = db.types.trait_ref(db.types.at(listed, 0));
                items.extend(items::children(db, trait_ref.def).iter().copied());
            }
            _ => return None,
        },
    }
    Some(
        items
            .into_iter()
            .filter(|&item| item_visible(db, item, module))
            .map(|item| Subject::Decl { from, item })
            .collect(),
    )
}

/// Whether `module` can name `item`. A module is declared in its parent,
/// and a trait's items are visible wherever the trait is.
fn item_visible(db: &Db, item: DefId, module: DefId) -> bool {
    let mut item = item;
    if let Some(parent) = db.def(item).parent
        && db.def(parent).kind == DefKind::Trait
    {
        item = parent;
    }
    let data = db.def(item);
    let owner = match data.kind {
        DefKind::Module => data.parent.map_or(item, |parent| db.def(parent).module),
        _ => data.module,
    };
    crate::resolve::visible(db, data.vis, owner, module)
}

/// What a `Subject::Decl` or `Subject::Param` was listed from, and its
/// item.
fn decl_of(subject: Subject) -> Option<(Source, DefId)> {
    match subject {
        Subject::Decl { from, item } | Subject::Param { from, item, .. } => Some((from, item)),
        _ => None,
    }
}

/// The substitution that gives the parameters of the impl `item` is in
/// their values for the type it was listed from; empty for anything else.
fn listed_subst(db: &mut Db, from: Source, item: DefId) -> Subst {
    let parent = db.def(item).parent;
    match (from, parent) {
        (Source::Type(ty), Some(parent)) if db.def(parent).kind == DefKind::Impl => {
            impls::match_head(db, parent, ty).unwrap_or_default()
        }
        _ => Subst::new(),
    }
}

/// `ty` with the parameters of the impl `item` is in given their values,
/// or `None` while it still names a generic parameter.
fn listed_ty(db: &mut Db, from: Source, item: DefId, ty: TyId) -> Option<TyId> {
    let subst = listed_subst(db, from, item);
    let ty = subst.ty(db, ty);
    (!db.types.mentions_params(ty)).then_some(ty)
}

fn decl_name(db: &mut Db, subject: Subject) -> Option<String> {
    let (_, item) = decl_of(subject)?;
    let name = db.def(item).name?;
    Some(db.name(name).to_string())
}

/// What kind of item a declaration is, by its position in `DECL_KIND`'s
/// variants.
fn decl_kind(db: &mut Db, subject: Subject) -> Option<(usize, Choice)> {
    let (from, item) = decl_of(subject)?;
    let takes_params = !db.generics(item).params.is_empty();
    Some(match db.def(item).kind {
        DefKind::Fn => (0, Choice::Record(subject)),
        DefKind::Const => {
            let ty = match takes_params {
                true => None,
                false => db.const_type(item).and_then(|ty| listed_ty(db, from, item, ty)),
            };
            (1, Choice::OptType(ty))
        }
        DefKind::Struct | DefKind::Union | DefKind::Enum => {
            let ty = (!takes_params).then(|| db.types.intern(TyKind::Named { def: item, args: List::EMPTY }));
            (2, Choice::OptType(ty))
        }
        DefKind::Module => (3, Choice::Module(item)),
        DefKind::Trait => {
            let ty =
                (!takes_params).then(|| constraint(db, TraitRef { def: item, args: List::EMPTY, assoc: List::EMPTY }));
            (4, Choice::OptType(ty))
        }
        DefKind::Impl => return None,
    })
}

/// The user attributes on a declaration. A type constructor's may name
/// its parameters, so its `Decl` carries none: each instance's
/// description lists them.
fn decl_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    let (_, item) = decl_of(subject)?;
    let constructor =
        matches!(db.def(item).kind, DefKind::Struct | DefKind::Union) && !db.generics(item).params.is_empty();
    Some(match constructor {
        true => Ok(Vec::new()),
        false => attrs::values(db, item, Target::Item, List::EMPTY),
    })
}

/// What a declaration was listed from, by its position in `DECL_FROM`'s
/// variants.
fn decl_from(_: &mut Db, subject: Subject) -> Option<(usize, Choice)> {
    let (from, _) = decl_of(subject)?;
    Some(match from {
        Source::Module(of) => (0, Choice::Module(of)),
        Source::Type(ty) => (1, Choice::Type(ty)),
    })
}

/// The number of a declaration's item, which `@decl` reads back.
fn decl_item(_: &mut Db, subject: Subject) -> Option<i128> {
    let (_, item) = decl_of(subject)?;
    Some(item.index() as i128)
}

/// Whether a function is generic (spec 7.8.12): it has `<...>` or comptime
/// parameters, or it is a trait's method, described with `Self` unknown.
fn is_generic_fn(db: &mut Db, item: DefId) -> bool {
    let in_trait = db
        .def(item)
        .parent
        .is_some_and(|parent| db.def(parent).kind == DefKind::Trait);
    in_trait || !db.generics(item).params.is_empty()
}

fn fn_generic(db: &mut Db, subject: Subject) -> Option<bool> {
    let (_, item) = decl_of(subject)?;
    Some(is_generic_fn(db, item))
}

/// A function's parameters, each a `Param` record, comptime parameters
/// counted.
fn fn_params(db: &mut Db, subject: Subject, _: DefId) -> Option<Vec<Subject>> {
    let (from, item) = decl_of(subject)?;
    let count = fn_param_decls(db, item)?.len();
    Some((0..count).map(|index| Subject::Param { from, item, index }).collect())
}

/// A function's result type; `null` for a generic one.
fn fn_ret(db: &mut Db, subject: Subject) -> Option<Option<TyId>> {
    let (from, item) = decl_of(subject)?;
    if is_generic_fn(db, item) {
        return Some(None);
    }
    let ret = db.fn_sig(item).ret;
    Some(listed_ty(db, from, item, ret))
}

/// The declared parameters of the function `item`: whether each is
/// `comptime`, and its name, `""` for a pattern that is not a single name.
fn fn_param_decls(db: &mut Db, item: DefId) -> Option<Vec<(bool, String)>> {
    let declared = db.def(item).item?;
    let parsed = db.file_ast(db.def(item).decl_file);
    let ast = &parsed.ast;
    let ItemKind::Fn(decl) = &ast[declared].kind else { return None };
    Some(
        ast.list(decl.params)
            .iter()
            .map(|param| {
                let name = match ast[param.pat].kind {
                    PatKind::Bind { name, .. } => db.name(name.name).to_string(),
                    _ => String::new(),
                };
                (param.comptime, name)
            })
            .collect(),
    )
}

/// The function and position of a `Subject::Param`.
fn param_of(subject: Subject) -> Option<(Source, DefId, usize)> {
    match subject {
        Subject::Param { from, item, index } => Some((from, item, index)),
        _ => None,
    }
}

fn param_name(db: &mut Db, subject: Subject) -> Option<String> {
    let (_, item, index) = param_of(subject)?;
    fn_param_decls(db, item)?.into_iter().nth(index).map(|(_, name)| name)
}

fn param_comptime(db: &mut Db, subject: Subject) -> Option<bool> {
    let (_, item, index) = param_of(subject)?;
    fn_param_decls(db, item)?
        .into_iter()
        .nth(index)
        .map(|(comptime, _)| comptime)
}

/// A parameter's type; `null` for a parameter of a generic function.
fn param_ty(db: &mut Db, subject: Subject) -> Option<Option<TyId>> {
    let (from, item, index) = param_of(subject)?;
    if is_generic_fn(db, item) {
        return Some(None);
    }
    let ty = *db.fn_sig(item).params.get(index)?;
    Some(listed_ty(db, from, item, ty))
}

/// The user attributes on a parameter, which never name a generic
/// parameter.
fn param_attrs(db: &mut Db, subject: Subject) -> Option<Result<Vec<AttrValue>, ConstError>> {
    let (_, item, index) = param_of(subject)?;
    Some(attrs::values(db, item, Target::Param(index), List::EMPTY))
}
