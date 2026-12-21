//! Reflection: the `TypeInfo` values `@typeinfo` returns, the `Layout`
//! values `@layout` returns, and the `Decl`s `@decls` lists, built from the
//! type system, from layouts, and from the items a module, a type or a
//! trait declares.
//!
//! `core/reflect.hxl` alone decides what these hold: the variants of
//! `TypeInfo`, the structs they carry, and those structs' fields. The
//! compiler never lists them itself. It reads the declarations and fills
//! each part by its name from two tables:
//!
//! - `tables::variants` says which variant describes each kind of type and
//!   what its payload is;
//! - `tables::facts` says what fills each field of each core struct.
//!
//! A row's `Fill` says what kind of fact it gives, such as an integer, a
//! name or a type, and reads it. `describe` and `layout` turn facts into
//! `Value`s shaped by the declared field types: a struct is built field by
//! field, a list becomes a slice, and a type becomes a `type` value.
//!
//! A description covers one type alone (spec 7.8.2): every type it
//! mentions is a `type` value, never another description, so building one
//! never recurses into the types it names.
//!
//! `validate` checks the tables against the declarations when the database
//! is made (`Db::new`): a declared field with no row, a row with no field,
//! or a row whose kind of fact does not fit its field stops the compiler
//! before it compiles anything, naming the struct and field. Building a
//! value relies on that check, and a step it rules out gives a `Mismatch`,
//! which its callers report as an internal error.
//!
//! Which fields a description lists depends on the module it is written
//! in (spec 7.8.3), so `describe` takes that module.
//!
//! The comptime interpreter reads the values directly. A `TypeInfo` exists
//! only at compile time; a `Layout` holds only numbers, and the hex back
//! end lays it out as static data with the layout of the core type.
//!
//! # How to change what `TypeInfo` or `Layout` holds
//!
//! Edit the declarations in `core/reflect.hxl`, then the rows: a new or
//! renamed field needs its row in `tables::facts`, and a new variant needs
//! its row in `tables::variants` and a case in `tables::variants::variant_of`.

pub mod tables;

#[cfg(test)]
mod tests;

use crate::{
    comptime::statics::Static,
    db::Db,
    layout::{LayoutKind, tables::prims},
    resolve::{DefId, DefKind},
    sema::{
        items::AdtKind,
        ty::{Arg, List, Prim, TraitRefId, TyId, TyKind},
    },
    syntax::symbol::Symbol,
};
use tables::{
    facts::{Carries, Choice, Fill, Of},
    variants::Payload,
};

/// A value of a core reflection type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// An integer, a `bool` or a plain enum value, as `Const::Scalar`
    /// holds one: its bits zero-extended to 64.
    Scalar {
        ty: TyId,
        bits: u64,
    },
    /// A `&str`.
    Str(Symbol),
    /// A `type` value: the type itself.
    Type(TyId),
    /// A `&[elem]` over these items, which live in static data.
    Slice {
        elem: TyId,
        items: Box<[Value]>,
    },
    /// A struct, its fields in declaration order.
    Struct {
        ty: TyId,
        fields: Box<[Value]>,
    },
    /// A union with the variant at `tag` active.
    Union {
        ty: TyId,
        tag: u32,
        payload: Box<Value>,
    },
    /// A `?T` of type `ty`: `null`, or a value.
    Optional {
        ty: TyId,
        value: Option<Box<Value>>,
    },
    /// A `&any` to `value`, a value of type `of` computed at compile time:
    /// a user attribute's.
    AnyRef {
        of: TyId,
        value: crate::comptime::statics::StaticId,
    },
    /// A `module` value: the module itself.
    Module(DefId),
    Void,
}

/// What a core struct describes; a row reads its fact from it.
#[derive(Clone, Copy, Debug)]
pub enum Subject {
    /// A whole type.
    Type(TyId),
    /// Field `index` of a struct, tuple, closure or union, counting every
    /// field, listed or not.
    Field { owner: TyId, index: usize },
    /// Variant `index` of a plain enum.
    Variant { owner: TyId, index: usize },
    /// The declaration of `item`, as listed from `from` (spec 7.8.11).
    Decl { from: Source, item: DefId },
    /// Parameter `index` of the function `item`, comptime parameters
    /// counted, as listed from `from`.
    Param { from: Source, item: DefId, index: usize },
    /// One trait of a constraint.
    Trait(TraitRefId),
}

/// What `@decls` lists declarations from: a module, or a type, which lists
/// them only when it is named or a constraint with exactly one trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    Module(DefId),
    Type(TyId),
}

/// The description of `ty`, a monomorphic type, as `@typeinfo` written in
/// `module` gives it: the core `TypeInfo` union value.
pub fn describe(db: &mut Db, ty: TyId, module: DefId) -> Result<Value, DescribeError> {
    let info_ty = type_info_ty(db);
    let kind = tables::variants::variant_of(db, ty).ok_or(Mismatch::NOT_MONOMORPHIC)?;
    let (tag, payload_ty) = declared_fields(db, info_ty)
        .into_iter()
        .enumerate()
        .find(|(_, (name, _))| name == kind.name())
        .map(|(tag, (_, field_ty))| (tag as u32, field_ty))
        .ok_or(Mismatch::TABLES)?;
    let payload = match kind.payload() {
        Payload::Void => Value::Void,
        Payload::Primitive => {
            let name = tables::variants::primitive(db, ty).ok_or(Mismatch::READER)?;
            enum_value(db, payload_ty, name)?
        }
        Payload::Type => Value::Type(tables::variants::inner(db, ty).ok_or(Mismatch::READER)?),
        Payload::Record(name) => record(db, name, Subject::Type(ty), payload_ty, module)?,
    };
    Ok(Value::Union { ty: info_ty, tag, payload: Box::new(payload) })
}

/// The layout of `ty`, a monomorphic type of known size, as `@layout`
/// gives it: the core `Layout` struct value. Its facts do not depend on
/// where it is asked for, so the module is the type's own.
pub fn layout(db: &mut Db, ty: TyId) -> Result<Value, Mismatch> {
    let layout_ty = layout_ty(db);
    let module = db.def(db.lang.layout).module;
    match record(db, "Layout", Subject::Type(ty), layout_ty, module) {
        Ok(value) => Ok(value),
        Err(DescribeError::Mismatch(mismatch)) => Err(mismatch),
        // A layout lists no attributes.
        Err(DescribeError::Attr(_)) => Err(Mismatch::READER),
    }
}

/// The declarations `from` lists, as `@decls` written in `module` gives
/// them: a `&[Decl]` (spec 7.8.10). `from` must list declarations
/// (`lists_decls`).
pub fn decls(db: &mut Db, from: Source, module: DefId) -> Result<Value, DescribeError> {
    let elem = decl_ty(db);
    let subjects = tables::facts::decl_subjects(db, from, module).ok_or(Mismatch::READER)?;
    let mut items = Vec::with_capacity(subjects.len());
    for subject in subjects {
        items.push(record(db, "Decl", subject, elem, module)?);
    }
    Ok(Value::Slice { elem, items: items.into() })
}

/// Whether `@decls` lists declarations from `from`: a module, a named type,
/// or a constraint with exactly one trait.
pub fn lists_decls(db: &Db, from: Source) -> bool {
    match from {
        Source::Module(_) => true,
        Source::Type(ty) => match db.types.kind(ty) {
            TyKind::Named { .. } => true,
            TyKind::Type(listed) => listed.len() == 1,
            _ => false,
        },
    }
}

/// The core struct `name`, of type `ty`, describing `subject` as seen from
/// `module`: each field filled by its row.
fn record(db: &mut Db, name: &str, subject: Subject, ty: TyId, module: DefId) -> Result<Value, DescribeError> {
    let mut fields = Vec::new();
    for (field, field_ty) in declared_fields(db, ty) {
        let (_, fill) = tables::facts::row(name, &field).ok_or(Mismatch::TABLES)?;
        fields.push(fill_value(db, fill, subject, field_ty, module)?);
    }
    Ok(Value::Struct { ty, fields: fields.into() })
}

/// The value `fill` reads from `subject`, for a field of declared type
/// `ty`.
fn fill_value(db: &mut Db, fill: Fill, subject: Subject, ty: TyId, module: DefId) -> Result<Value, DescribeError> {
    Ok(match fill {
        Fill::Int(read) => {
            let value = read(db, subject).ok_or(Mismatch::READER)?;
            int_value(db, ty, value)?
        }
        Fill::Seen(read) => {
            let value = read(db, subject, module).ok_or(Mismatch::READER)?;
            int_value(db, ty, value)?
        }
        Fill::OptInt(read) => {
            let TyKind::Optional(inner) = db.types.kind(ty) else { return Err(Mismatch::TABLES.into()) };
            let value = match read(db, subject).ok_or(Mismatch::READER)? {
                Some(value) => Some(Box::new(int_value(db, inner, value)?)),
                None => None,
            };
            Value::Optional { ty, value }
        }
        Fill::Bool(read) => Value::Scalar {
            ty,
            bits: u64::from(read(db, subject).ok_or(Mismatch::READER)?),
        },
        Fill::Str(read) => {
            let text = read(db, subject).ok_or(Mismatch::READER)?;
            Value::Str(db.interner.intern(&text))
        }
        Fill::Type(read) => Value::Type(read(db, subject).ok_or(Mismatch::READER)?),
        Fill::OptType(read) => {
            let value = read(db, subject).ok_or(Mismatch::READER)?;
            Value::Optional {
                ty,
                value: value.map(|of| Box::new(Value::Type(of))),
            }
        }
        Fill::Variant { names, read, .. } => {
            let index = read(db, subject).ok_or(Mismatch::READER)?;
            let name = names.get(index).ok_or(Mismatch::READER)?;
            enum_value(db, ty, name)?
        }
        Fill::Types(read) => {
            let elem = slice_elem(db, ty)?;
            let items = read(db, subject).ok_or(Mismatch::READER)?;
            Value::Slice {
                elem,
                items: items.into_iter().map(Value::Type).collect(),
            }
        }
        Fill::Strs(read) => {
            let elem = slice_elem(db, ty)?;
            let items = read(db, subject).ok_or(Mismatch::READER)?;
            let items = items
                .into_iter()
                .map(|text| Value::Str(db.interner.intern(&text)))
                .collect();
            Value::Slice { elem, items }
        }
        Fill::Args(read) => {
            let elem = slice_elem(db, ty)?;
            let args = read(db, subject).ok_or(Mismatch::READER)?;
            let mut items = Vec::with_capacity(args.len());
            for arg in args {
                items.push(type_arg(db, elem, arg)?);
            }
            Value::Slice { elem, items: items.into() }
        }
        Fill::Choice { variants, read, .. } => {
            let (index, choice) = read(db, subject).ok_or(Mismatch::READER)?;
            let &(variant, _) = variants.get(index).ok_or(Mismatch::READER)?;
            let declared = declared_fields(db, ty);
            let (tag, payload_ty) = declared
                .iter()
                .enumerate()
                .find(|(_, (name, _))| name == variant)
                .map(|(tag, &(_, payload_ty))| (tag as u32, payload_ty))
                .ok_or(Mismatch::TABLES)?;
            let payload = match choice {
                Choice::Record(of) => {
                    let Some(&(_, Carries::Record(name, _))) = variants.get(index) else {
                        return Err(Mismatch::READER.into());
                    };
                    record(db, name, of, payload_ty, module)?
                }
                Choice::OptType(value) => Value::Optional {
                    ty: payload_ty,
                    value: value.map(|of| Box::new(Value::Type(of))),
                },
                Choice::Type(of) => Value::Type(of),
                Choice::Module(of) => Value::Module(of),
            };
            Value::Union { ty, tag, payload: Box::new(payload) }
        }
        Fill::Records { name, read, .. } => {
            let elem = slice_elem(db, ty)?;
            let mut items = Vec::new();
            for item in read(db, subject, module).ok_or(Mismatch::READER)? {
                items.push(record(db, name, item, elem, module)?);
            }
            Value::Slice { elem, items: items.into() }
        }
        Fill::Attrs(read) => {
            let elem = slice_elem(db, ty)?;
            let attrs = read(db, subject)
                .ok_or(Mismatch::READER)?
                .map_err(DescribeError::Attr)?;
            let items = attrs
                .into_iter()
                .map(|attr| Value::Struct {
                    ty: elem,
                    fields: [Value::Type(attr.ty), Value::AnyRef { of: attr.ty, value: attr.value }].into(),
                })
                .collect();
            Value::Slice { elem, items }
        }
    })
}

/// The integer `value` as a field of the integer type `ty`.
fn int_value(db: &mut Db, ty: TyId, value: i128) -> Result<Value, Mismatch> {
    let TyKind::Prim(prim) = db.types.kind(ty) else { return Err(Mismatch::TABLES) };
    Ok(Value::Scalar {
        ty,
        bits: truncate(value, prim).ok_or(Mismatch::TABLES)?,
    })
}

/// One argument of a named type as a value of the core union `TypeArg`,
/// of type `ty`: a type as its `ty` variant, and any other argument as the
/// bits of its value in its `value` variant.
fn type_arg(db: &mut Db, ty: TyId, arg: Arg) -> Result<Value, Mismatch> {
    let declared = declared_fields(db, ty);
    let (variant, payload) = match arg {
        Arg::Ty(of) => ("ty", Value::Type(of)),
        Arg::Value(value) => {
            let bits = db.types.poly(value).as_constant().ok_or(Mismatch::NOT_MONOMORPHIC)?;
            let value_ty = declared
                .iter()
                .find(|(name, _)| name == "value")
                .map(|&(_, ty)| ty)
                .ok_or(Mismatch::TABLES)?;
            ("value", int_value(db, value_ty, bits)?)
        }
    };
    let tag = declared
        .iter()
        .position(|(name, _)| name == variant)
        .ok_or(Mismatch::TABLES)?;
    Ok(Value::Union { ty, tag: tag as u32, payload: Box::new(payload) })
}

/// Why a description could not be built: a state `validate` rules out, or
/// a user attribute that could not be computed, whose error is the
/// program's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DescribeError {
    Mismatch(Mismatch),
    Attr(crate::comptime::ConstError),
}

impl From<Mismatch> for DescribeError {
    fn from(mismatch: Mismatch) -> DescribeError {
        DescribeError::Mismatch(mismatch)
    }
}

/// Why a value could not be built: a state `validate`, run when the
/// database is made, rules out, reported as an internal error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mismatch(&'static str);

impl Mismatch {
    /// The tables and core's declarations disagree.
    const TABLES: Mismatch = Mismatch("reflection's tables disagree with core's reflection types");
    /// A row's reader does not describe the subject it was given.
    const READER: Mismatch = Mismatch("a reflection reader was given a subject it does not describe");
    /// A type that is not monomorphic has no description.
    const NOT_MONOMORPHIC: Mismatch = Mismatch("a description is asked for of a type that is not monomorphic");

    /// What went wrong, for the internal error.
    pub fn what(self) -> &'static str {
        self.0
    }
}

/// The value of the variant `name` of the core enum `ty`.
fn enum_value(db: &mut Db, ty: TyId, name: &str) -> Result<Value, Mismatch> {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return Err(Mismatch::TABLES) };
    let AdtKind::Enum { backing, variants } = db.adt(def).kind.clone() else {
        return Err(Mismatch::TABLES);
    };
    let value = variants
        .iter()
        .find(|(variant, _)| db.name(*variant) == name)
        .map(|&(_, value)| value)
        .ok_or(Mismatch::TABLES)?;
    let TyKind::Prim(backing) = db.types.kind(backing) else { return Err(Mismatch::TABLES) };
    Ok(Value::Scalar {
        ty,
        bits: truncate(value, backing).ok_or(Mismatch::TABLES)?,
    })
}

/// The element type of the slice a field of type `ty`, a `&[elem]`,
/// refers to.
fn slice_elem(db: &mut Db, ty: TyId) -> Result<TyId, Mismatch> {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } => match db.types.kind(to) {
            TyKind::Slice(elem) => Ok(elem),
            _ => Err(Mismatch::TABLES),
        },
        _ => Err(Mismatch::TABLES),
    }
}

/// Checks the reflection tables against core's declarations, once, when
/// the database is made: every `TypeInfo` variant has a kind and every
/// kind a variant, with the payload it names; every field of every core
/// struct a description or a layout can hold has a row and every row a
/// field; each row fills its struct for what the struct describes; and
/// each row's kind of fact fits its field's declared type. Passing this is
/// what makes each `Mismatch::TABLES` above unreachable. The error names
/// what disagrees.
pub fn validate(db: &mut Db) -> Result<(), String> {
    let info_ty = type_info_ty(db);
    let declared = declared_fields(db, info_ty);
    if !is_adt(db, info_ty, |kind| matches!(kind, AdtKind::Union(_))) {
        return Err("core's `TypeInfo` is not a union".to_string());
    }
    for kind in tables::variants::KINDS {
        if !declared.iter().any(|(name, _)| name == kind.name()) {
            return Err(format!("core's `TypeInfo` has no variant `{}`", kind.name()));
        }
    }
    let mut checked: Vec<(String, Of)> = Vec::new();
    for (name, payload_ty) in &declared {
        let Some(kind) = tables::variants::KINDS.iter().find(|kind| kind.name() == name) else {
            return Err(format!(
                "`TypeInfo` variant `{name}` has no kind in `reflect::tables::variants`"
            ));
        };
        match kind.payload() {
            Payload::Void => {
                if db.types.kind(*payload_ty) != TyKind::Prim(Prim::Void) {
                    return Err(format!("`TypeInfo.{name}` is not `void`"));
                }
            }
            Payload::Type => {
                if !is_type_ty(db, *payload_ty) {
                    return Err(format!("`TypeInfo.{name}` is not `type`"));
                }
            }
            Payload::Primitive => {
                let names: Vec<&str> = tables::variants::PRIMITIVES.iter().map(|(_, name)| *name).collect();
                check_enum(db, *payload_ty, "Primitive", &names)?;
            }
            Payload::Record(record) => check_struct(db, record, *payload_ty, Of::Type, &mut checked)?,
        }
    }
    let layout_ty = layout_ty(db);
    check_struct(db, "Layout", layout_ty, Of::Type, &mut checked)?;
    let decl_ty = decl_ty(db);
    check_struct(db, "Decl", decl_ty, Of::Decl, &mut checked)?;
    // Every row belongs to a struct that was checked.
    for (record, field) in tables::facts::rows() {
        if !checked.iter().any(|(name, _)| name == record) {
            return Err(format!(
                "`reflect::tables::facts` has a row for `{record}.{field}`, which no description holds"
            ));
        }
    }
    Ok(())
}

/// Checks that `ty` is core's struct `name`, filled for what `of` says:
/// each field has a row for it whose fact fits the field.
fn check_struct(db: &mut Db, name: &str, ty: TyId, of: Of, checked: &mut Vec<(String, Of)>) -> Result<(), String> {
    match checked.iter().find(|(seen, _)| seen == name) {
        Some((_, seen_of)) if *seen_of == of => return Ok(()),
        Some(_) => return Err(format!("core's `{name}` describes two kinds of subject")),
        None => {}
    }
    if !is_core_adt(db, ty, name, DefKind::Struct) {
        return Err(format!(
            "a description holds a `{}` where core's `{name}` is expected",
            crate::sema::display::show(db, ty)
        ));
    }
    checked.push((name.to_string(), of));
    let fields = declared_fields(db, ty);
    for (_, field) in tables::facts::rows().filter(|(record, _)| *record == name) {
        if !fields.iter().any(|(declared, _)| declared == field) {
            return Err(format!(
                "`reflect::tables::facts` has a row for `{name}.{field}`, which core does not declare"
            ));
        }
    }
    for (field, field_ty) in fields {
        let Some((row_of, fill)) = tables::facts::row(name, &field) else {
            return Err(format!(
                "core's `{name}.{field}` has no row in `reflect::tables::facts`"
            ));
        };
        if row_of != of {
            return Err(format!(
                "the row for `{name}.{field}` reads a different subject than `{name}` describes"
            ));
        }
        let fits = |db: &mut Db, what: &str, ok: bool| match ok {
            true => Ok(()),
            false => {
                let shown = crate::sema::display::show(db, field_ty);
                Err(format!(
                    "core's `{name}.{field}` is `{shown}`, which cannot hold {what}"
                ))
            }
        };
        match fill {
            Fill::Int(_) | Fill::Seen(_) => fits(db, "an integer", is_int(db, field_ty))?,
            Fill::OptInt(_) => {
                let ok = matches!(db.types.kind(field_ty), TyKind::Optional(inner) if is_int(db, inner));
                fits(db, "an optional integer", ok)?;
            }
            Fill::Bool(_) => fits(db, "a `bool`", db.types.kind(field_ty) == TyKind::Prim(Prim::Bool))?,
            Fill::Str(_) => fits(db, "a `&str`", is_str_ref(db, field_ty))?,
            Fill::Type(_) => fits(db, "a `type`", is_type_ty(db, field_ty))?,
            Fill::OptType(_) => {
                let ok = matches!(db.types.kind(field_ty), TyKind::Optional(inner) if is_type_ty(db, inner));
                fits(db, "an optional `type`", ok)?;
            }
            Fill::Variant { enum_name, names, .. } => check_enum(db, field_ty, enum_name, names)?,
            Fill::Types(_) => {
                let ok = slice_elem(db, field_ty).is_ok_and(|elem| is_type_ty(db, elem));
                fits(db, "a `&[type]`", ok)?;
            }
            Fill::Strs(_) => {
                let ok = slice_elem(db, field_ty).is_ok_and(|elem| is_str_ref(db, elem));
                fits(db, "a `&[&str]`", ok)?;
            }
            Fill::Args(_) => match slice_elem(db, field_ty) {
                Ok(elem) => check_type_arg(db, elem)?,
                Err(_) => fits(db, "a slice of `TypeArg`", false)?,
            },
            Fill::Attrs(_) => match slice_elem(db, field_ty) {
                Ok(elem) => check_attr(db, elem)?,
                Err(_) => fits(db, "a slice of `Attr`", false)?,
            },
            Fill::Choice { union_name, variants, .. } => check_choice(db, union_name, variants, field_ty, checked)?,
            Fill::Records { name: record, of: inner, .. } => match slice_elem(db, field_ty) {
                Ok(elem) => check_struct(db, record, elem, inner, checked)?,
                Err(_) => fits(db, "a slice of records", false)?,
            },
        }
    }
    Ok(())
}

/// Checks that `ty` is core's union `name` with exactly the variants
/// `variants`, in any order, each holding what it `Carries`.
fn check_choice(
    db: &mut Db,
    name: &str,
    variants: &[(&str, Carries)],
    ty: TyId,
    checked: &mut Vec<(String, Of)>,
) -> Result<(), String> {
    if !is_core_adt(db, ty, name, DefKind::Union) {
        return Err(format!(
            "a description holds a `{}` where core's union `{name}` is expected",
            crate::sema::display::show(db, ty)
        ));
    }
    let declared = declared_fields(db, ty);
    if declared.len() != variants.len() {
        return Err(format!(
            "core's `{name}` does not have the variants `reflect::tables::facts` lists"
        ));
    }
    for &(variant, carries) in variants {
        let Some(&(_, payload)) = declared.iter().find(|(declared, _)| declared == variant) else {
            return Err(format!("core's `{name}` has no variant `{variant}`"));
        };
        let fits = match carries {
            Carries::Record(record, of) => {
                check_struct(db, record, payload, of, checked)?;
                true
            }
            Carries::OptType => matches!(db.types.kind(payload), TyKind::Optional(inner) if is_type_ty(db, inner)),
            Carries::Type => is_type_ty(db, payload),
            Carries::Module => db.types.kind(payload) == TyKind::Prim(Prim::Module),
        };
        if !fits {
            let shown = crate::sema::display::show(db, payload);
            return Err(format!(
                "core's `{name}.{variant}` is `{shown}`, which cannot hold what it lists"
            ));
        }
    }
    Ok(())
}

/// Checks that `ty` is core's union `TypeArg`, with a `ty` variant of type
/// `type` and a `value` variant of an integer type.
fn check_type_arg(db: &mut Db, ty: TyId) -> Result<(), String> {
    if !is_core_adt(db, ty, "TypeArg", DefKind::Union) {
        return Err(format!(
            "a description holds a `{}` where core's `TypeArg` is expected",
            crate::sema::display::show(db, ty)
        ));
    }
    let declared = declared_fields(db, ty);
    let ty_ok = declared
        .iter()
        .any(|&(ref name, field_ty)| (name == "ty") && is_type_ty(db, field_ty));
    let value_ok = declared
        .iter()
        .any(|&(ref name, field_ty)| (name == "value") && is_int(db, field_ty));
    match ty_ok && value_ok && (declared.len() == 2) {
        true => Ok(()),
        false => Err("core's `TypeArg` is not a union of `ty: type` and an integer `value`".to_string()),
    }
}

/// Checks that `ty` is core's struct `Attr`: a `ty: type` and then a
/// `value: &any`, the order `fill_value` writes them in.
fn check_attr(db: &mut Db, ty: TyId) -> Result<(), String> {
    if !is_core_adt(db, ty, "Attr", DefKind::Struct) {
        return Err(format!(
            "a description holds a `{}` where core's `Attr` is expected",
            crate::sema::display::show(db, ty)
        ));
    }
    let declared = declared_fields(db, ty);
    let shape_ok = match declared.as_slice() {
        [(ty_name, ty_field), (value_name, value_field)] => {
            let any_ref = matches!(
                db.types.kind(*value_field),
                TyKind::Ref { mutable: false, to } if db.types.kind(to) == TyKind::Any(List::EMPTY)
            );
            (ty_name == "ty") && is_type_ty(db, *ty_field) && (value_name == "value") && any_ref
        }
        _ => false,
    };
    match shape_ok {
        true => Ok(()),
        false => Err("core's `Attr` is not a struct of `ty: type` and then `value: &any`".to_string()),
    }
}

/// Checks that `ty` is core's plain enum `name` with a variant named each
/// of `names`, and an integer backing type.
fn check_enum(db: &mut Db, ty: TyId, name: &str, names: &[&str]) -> Result<(), String> {
    let TyKind::Named { def, .. } = db.types.kind(ty) else {
        return Err(format!(
            "a description holds a `{}` where core's `{name}` is expected",
            crate::sema::display::show(db, ty)
        ));
    };
    let named = db.def(def).name.is_some_and(|symbol| db.name(symbol) == name);
    let AdtKind::Enum { backing, variants } = db.adt(def).kind.clone() else {
        return Err(format!("core's `{name}` is not a plain enum"));
    };
    if !named || !is_int(db, backing) {
        return Err(format!("core's `{name}` is not a plain enum backed by an integer"));
    }
    for wanted in names {
        if !variants.iter().any(|(variant, _)| db.name(*variant) == *wanted) {
            return Err(format!("core's `{name}` has no variant `{wanted}`"));
        }
    }
    Ok(())
}

/// Whether `ty` is the struct or union of `kind` that core declares as
/// `name`, taking no arguments.
fn is_core_adt(db: &mut Db, ty: TyId, name: &str, kind: DefKind) -> bool {
    match db.types.kind(ty) {
        TyKind::Named { def, args } => {
            args.is_empty()
                && (db.def(def).kind == kind)
                && db.def(def).name.is_some_and(|symbol| db.name(symbol) == name)
        }
        _ => false,
    }
}

fn is_int(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Prim(prim) if prim.is_int())
}

/// Whether `ty` is `type`, without bounds.
fn is_type_ty(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Type(bounds) if bounds.is_empty())
}

fn is_str_ref(db: &Db, ty: TyId) -> bool {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } => db.types.kind(to) == TyKind::Prim(Prim::Str),
        _ => false,
    }
}

fn is_adt(db: &mut Db, ty: TyId, test: impl FnOnce(&AdtKind) -> bool) -> bool {
    match db.types.kind(ty) {
        TyKind::Named { def, .. } => test(&db.adt(def).kind),
        _ => false,
    }
}

/// The core `TypeInfo` union.
pub fn type_info_ty(db: &mut Db) -> TyId {
    let def = db.lang.type_info;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The core `Field` struct, which `@offsetof` takes.
pub fn field_ty(db: &mut Db) -> TyId {
    let def = db.lang.reflect_field;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The core `Decl` struct, which `@decls` lists.
pub fn decl_ty(db: &mut Db) -> TyId {
    let def = db.lang.decl;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The `&[Decl]` `@decls` gives.
pub fn decls_ty(db: &mut Db) -> TyId {
    let decl = decl_ty(db);
    let slice = db.types.intern(TyKind::Slice(decl));
    db.types.intern(TyKind::Ref { mutable: false, to: slice })
}

/// The core `Layout` struct, which `@layout` gives.
pub fn layout_ty(db: &mut Db) -> TyId {
    let def = db.lang.layout;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The core `TypeId` struct, which `@typeid` gives.
pub fn type_id_ty(db: &mut Db) -> TyId {
    let def = db.lang.type_id;
    db.types.intern(TyKind::Named { def, args: List::EMPTY })
}

/// The names and types of the fields of a core struct or union, which
/// take no arguments, in declaration order; none for any other type.
pub fn declared_fields(db: &mut Db, ty: TyId) -> Vec<(String, TyId)> {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return Vec::new() };
    let fields = match db.adt(def).kind.clone() {
        AdtKind::Struct(fields) | AdtKind::Union(fields) => fields,
        AdtKind::Enum { .. } => return Vec::new(),
    };
    fields
        .into_iter()
        .map(|(field, field_ty)| (tables::facts::field_name(db, field), field_ty))
        .collect()
}

/// A `Field` value computed at compile time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldValue {
    pub name: String,
    pub ty: TyId,
    /// The type it belongs to; `None` for one `Field::def` made.
    pub owner: Option<TyId>,
    /// Its position in `owner`, counting every field.
    pub index: i64,
}

/// The `Field` `value` holds; `None` for a value that is not a `Field`.
pub fn field_value(db: &mut Db, value: &Static) -> Option<FieldValue> {
    let field_ty = field_ty(db);
    if value.ty != field_ty {
        return None;
    }
    read_field(db, value, 0, 0)
}

/// The `Field`s a `&[Field]` value holds, in order; `None` for a value of
/// any other type.
pub fn field_values(db: &mut Db, value: &Static) -> Option<Vec<FieldValue>> {
    let field_ty = field_ty(db);
    let TyKind::Ref { to, .. } = db.types.kind(value.ty) else { return None };
    if db.types.kind(to) != TyKind::Slice(field_ty) {
        return None;
    }
    let len = value.word_in(0, 8, 8)?;
    if len == 0 {
        return Some(Vec::new());
    }
    let (object, start) = value.target_in(0, 0)?;
    let stride = db.layout(field_ty).size;
    (0..len)
        .map(|index| read_field(db, value, object, start.checked_add(index.checked_mul(stride)?)?))
        .collect()
}

/// The `Field` at byte `at` of object `object` of `value`, read with the
/// layout of core's `Field`.
fn read_field(db: &mut Db, value: &Static, object: usize, at: u64) -> Option<FieldValue> {
    let field_ty = field_ty(db);
    let names = declared_fields(db, field_ty);
    let layout = db.layout(field_ty);
    let LayoutKind::Fields(offsets) = &layout.kind else { return None };
    let offset_of = |name: &str| -> Option<u64> {
        let index = names.iter().position(|(field, _)| field == name)?;
        at.checked_add(*offsets.get(index)?)
    };
    let name = value.str_in(object, offset_of("name")?)?;
    let ty = type_at(db, value, object, offset_of("ty")?)?;
    let owner_at = offset_of("owner")?;
    let owner_ty = names.iter().find(|(field, _)| field == "owner")?.1;
    let owner = match &db.layout(owner_ty).kind {
        LayoutKind::Optional(crate::layout::OptionalRepr::Tagged(union)) => {
            match value.word_in(object, owner_at.checked_add(union.tag)?, 4)? {
                0 => None,
                _ => Some(type_at(db, value, object, owner_at.checked_add(union.payload)?)?),
            }
        }
        _ => return None,
    };
    let index = value.word_in(object, offset_of("index")?, 8)? as i64;
    Some(FieldValue { name, ty, owner, index })
}

/// A `Decl` value computed at compile time: its name, what it was listed
/// from, and its item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclValue {
    pub name: String,
    pub from: Source,
    pub item: DefId,
}

/// The `Decl` `value` holds; `None` for a value that is not a `Decl`.
pub fn decl_value(db: &mut Db, value: &Static) -> Option<DeclValue> {
    let decl_ty = decl_ty(db);
    if value.ty != decl_ty {
        return None;
    }
    let names = declared_fields(db, decl_ty);
    let layout = db.layout(decl_ty);
    let LayoutKind::Fields(offsets) = &layout.kind else { return None };
    let offset_of = |name: &str| -> Option<u64> {
        let index = names.iter().position(|(field, _)| field == name)?;
        offsets.get(index).copied()
    };
    let name = value.str_in(0, offset_of("name")?)?;
    let item = db.def_at(value.word_in(0, offset_of("item")?, 8)?)?;
    let from_at = offset_of("from")?;
    let from_ty = names.iter().find(|(field, _)| field == "from")?.1;
    let variants = declared_fields(db, from_ty);
    let LayoutKind::Union(union) = db.layout(from_ty).kind.clone() else { return None };
    let tag = value.word_in(0, from_at.checked_add(union.tag)?, 4)? as usize;
    let word = value.word_in(0, from_at.checked_add(union.payload)?, 8)?;
    let from = match variants.get(tag)?.0.as_str() {
        "module_decls" => Source::Module(db.def_at(word)?),
        "type_decls" => Source::Type(db.types.ty_at(u32::try_from(word).ok()?)?),
        _ => return None,
    };
    Some(DeclValue { name, from, item })
}

/// The `type` value at byte `at` of object `object` of `value`: the index
/// of the type it names (see `comptime::type_value`).
fn type_at(db: &Db, value: &Static, object: usize, at: u64) -> Option<TyId> {
    let index = u32::try_from(value.word_in(object, at, 8)?).ok()?;
    db.types.ty_at(index)
}

/// `value` as the bits of an integer of type `prim`: two's complement cut
/// to its width, then zero-extended to 64; `None` for a type that is not
/// an integer.
fn truncate(value: i128, prim: Prim) -> Option<u64> {
    let size = prims::prim(prim)?.0.layout.size;
    Some(crate::comptime::arith::truncate(value as u64, size))
}
