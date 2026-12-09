//! Reflection: the `TypeInfo` values `@typeinfo` returns, built from the
//! type system and from layouts.
//!
//! `core/reflect.hxl` alone decides what a `TypeInfo` holds: its variants, the
//! structs they carry, and those structs' fields. The compiler never lists
//! them itself. It reads the declarations and fills each part by its name
//! from two tables:
//!
//! - `tables::variants` says which variant describes each kind of type and
//!   what its payload is;
//! - `tables::facts` says what fills each field of each core struct.
//!
//! A row's `Fill` says what kind of fact it gives, such as an integer, a
//! name or another type, and reads it. `Reflection` turns facts into
//! `Value`s shaped by the declared field types: a struct is built field by
//! field, a list becomes a slice, and another type becomes a reference to
//! that type's own `TypeInfo`.
//!
//! `validate` checks the tables against the declarations when the database
//! is made (`Db::new`): a declared field with no row, a row with no field,
//! or a row whose kind of fact does not fit its field stops the compiler
//! before it compiles anything, naming the struct and field. Building a
//! description relies on that check, and a step it rules out gives a
//! `Mismatch`, which its callers report as an internal error.
//!
//! Which fields a description lists depends on where it is used (see
//! `Viewer`), so a description is stored per type and viewer.
//!
//! The comptime interpreter reads the values directly. The hex back end
//! lays them out as static data with the layouts of the core types, each
//! `Value::Info` becoming the address of that description.
//!
//! # How to change what `TypeInfo` holds
//!
//! Edit the declarations in `core/reflect.hxl`, then the rows: a new or renamed
//! field needs its row in `tables::facts`, and a new variant needs its row
//! in `tables::variants` and a case in `tables::variants::variant_of`.

pub mod tables;

#[cfg(test)]
mod tests;

use crate::fx::HashMap;

use crate::{
    db::Db,
    layout::{is_unsized, tables::prims},
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        ty::{List, Prim, TyId, TyKind},
    },
    syntax::symbol::Symbol,
};
use tables::{
    facts::{Fill, Of},
    variants::Payload,
};

/// Where a description is used, which decides the fields it lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Viewer {
    /// `@typeinfo` written in this module: it lists the fields that can be
    /// named there.
    Module(DefId),
    /// The run-time description behind a vtable, which any code can reach:
    /// it lists the fields visible wherever the type itself is, so a field
    /// is left out when it is private and its type is `pub`.
    Everywhere,
}

/// An interned description; its position in `Reflection::list`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InfoId(pub u32);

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
    /// A `&TypeInfo`: the address of another description.
    Info(InfoId),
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
}

/// One description: the type, who sees it, and the `TypeInfo` value.
#[derive(Clone, Debug)]
pub struct Info {
    pub ty: TyId,
    pub viewer: Viewer,
    pub value: Value,
}

/// How much deeper than the described type the types a description
/// reaches may nest (spec 12.8).
pub const DEPTH_LIMIT: usize = 64;

/// How many descriptions long a chain of descriptions, each pointing at
/// the next, may be (spec 12.8).
pub const PATH_LIMIT: usize = 512;

/// Why a description goes past the limits (spec 12.8). A type of a
/// generic family that grows with each step, as `P(T)` whose field points
/// at a `P([T; 2])` does, has a description with no end, which one of the
/// first two stops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PastLimit {
    /// It reaches a type nested more than `DEPTH_LIMIT` levels deeper.
    Deeper,
    /// It reaches a chain more than `PATH_LIMIT` descriptions long.
    Longer,
    /// It reaches this type, whose size is past `layout::MAX_SIZE`.
    Larger(TyId),
}

impl PastLimit {
    /// The error for the description of `ty` going past this limit.
    pub fn error(self, db: &mut Db, ty: TyId) -> SemaErrorKind {
        let ty = crate::sema::display::show(db, ty);
        match self {
            PastLimit::Deeper => SemaErrorKind::DescriptionTooDeep { ty, limit: DEPTH_LIMIT },
            PastLimit::Longer => SemaErrorKind::DescriptionTooLong { ty, limit: PATH_LIMIT },
            PastLimit::Larger(part) => {
                let part = crate::sema::display::show(db, part);
                SemaErrorKind::DescriptionTooLarge { ty, part }
            }
        }
    }
}

/// Whether the description of `ty` that `viewer` sees goes past the
/// limits, worked out once for each.
pub fn past_limit(db: &mut Db, ty: TyId, viewer: Viewer) -> Option<PastLimit> {
    if let Some(&known) = db.past_limits.get(&(ty, viewer)) {
        return known;
    }
    let mut scratch = Reflection { bounded: true, ..Reflection::default() };
    scratch.deepest = db.types.nesting(ty) + DEPTH_LIMIT;
    // A description that cannot be built reports that when it is built for
    // use; here only the limits are asked about.
    if scratch.describe(db, ty, viewer).is_err() {
        return None;
    }
    let answer = scratch.broken;
    db.past_limits.insert((ty, viewer), answer);
    answer
}

/// Every description a program needs, each built once.
#[derive(Default)]
pub struct Reflection {
    list: Vec<Info>,
    ids: HashMap<(TyId, Viewer), InfoId>,
    /// Whether the limits are checked, as `endless` does on a scratch
    /// `Reflection`, and then while a description is built: how deeply the
    /// types it reaches may nest, how long the chain of descriptions being
    /// built is, and the limit it went past, if any.
    bounded: bool,
    deepest: usize,
    path: usize,
    broken: Option<PastLimit>,
}

impl Reflection {
    /// The descriptions in id order.
    pub fn list(&self) -> &[Info] {
        &self.list
    }

    /// The description of `ty` as `viewer` sees it, and of every type it
    /// mentions. A type that mentions itself, through a reference in a
    /// field, refers to its own description. Only a description within the
    /// limits has an end, so `past_limit` is asked first; `Ok(None)` when it
    /// goes past them.
    pub fn info(&mut self, db: &mut Db, ty: TyId, viewer: Viewer) -> Result<Option<InfoId>, Mismatch> {
        match past_limit(db, ty, viewer) {
            Some(_) => Ok(None),
            None => self.describe(db, ty, viewer).map(Some),
        }
    }

    /// `info`, for each description built for the one asked for. On a
    /// bounded scratch, nothing more is built past the limits, and the id
    /// given is a stand-in, since the scratch is dropped.
    fn describe(&mut self, db: &mut Db, ty: TyId, viewer: Viewer) -> Result<InfoId, Mismatch> {
        if let Some(&id) = self.ids.get(&(ty, viewer)) {
            return Ok(id);
        }
        if self.bounded && self.broken.is_none() {
            if self.path >= PATH_LIMIT {
                self.broken = Some(PastLimit::Longer);
            } else if db.types.nesting(ty) > self.deepest {
                self.broken = Some(PastLimit::Deeper);
            } else if db.types.is_concrete(ty) && !is_unsized(db, ty) && (db.layout(ty).size > crate::layout::MAX_SIZE)
            {
                self.broken = Some(PastLimit::Larger(ty));
            }
        }
        if self.broken.is_some() {
            return Ok(InfoId(0));
        }
        // The id is reserved before the value is built, so a description
        // that reaches its own type finds this id instead of recursing.
        // There are fewer descriptions than types, which number fewer than
        // 2^32.
        let id = InfoId(self.list.len() as u32);
        self.ids.insert((ty, viewer), id);
        self.list.push(Info { ty, viewer, value: Value::Void });
        self.path += 1;
        let value = self.type_info(db, ty, viewer);
        self.path -= 1;
        self.list[id.0 as usize].value = value?;
        Ok(id)
    }

    /// The `TypeInfo` union value for `ty`.
    fn type_info(&mut self, db: &mut Db, ty: TyId, viewer: Viewer) -> Result<Value, Mismatch> {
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
            Payload::Record(name) => self.record(db, name, Subject::Type(ty), payload_ty, viewer)?,
        };
        Ok(Value::Union { ty: info_ty, tag, payload: Box::new(payload) })
    }

    /// The core struct `name`, of type `ty`, describing `subject`: each
    /// field filled by its row.
    fn record(
        &mut self,
        db: &mut Db,
        name: &str,
        subject: Subject,
        ty: TyId,
        viewer: Viewer,
    ) -> Result<Value, Mismatch> {
        crate::stack::deep(|| {
            let mut fields = Vec::new();
            for (field, field_ty) in declared_fields(db, ty) {
                let (_, fill) = tables::facts::row(name, &field).ok_or(Mismatch::TABLES)?;
                fields.push(self.fill(db, fill, subject, field_ty, viewer)?);
            }
            Ok(Value::Struct { ty, fields: fields.into() })
        })
    }

    /// The value `fill` reads from `subject`, for a field of declared type
    /// `ty`.
    fn fill(&mut self, db: &mut Db, fill: Fill, subject: Subject, ty: TyId, viewer: Viewer) -> Result<Value, Mismatch> {
        Ok(match fill {
            Fill::Int(read) => {
                let value = read(db, subject).ok_or(Mismatch::READER)?;
                let TyKind::Prim(prim) = db.types.kind(ty) else { return Err(Mismatch::TABLES) };
                Value::Scalar {
                    ty,
                    bits: truncate(value, prim).ok_or(Mismatch::TABLES)?,
                }
            }
            Fill::Bool(read) => Value::Scalar {
                ty,
                bits: u64::from(read(db, subject).ok_or(Mismatch::READER)?),
            },
            Fill::Str(read) => {
                let text = read(db, subject).ok_or(Mismatch::READER)?;
                Value::Str(db.interner.intern(&text))
            }
            Fill::Info(read) => {
                let of = read(db, subject).ok_or(Mismatch::READER)?;
                Value::Info(self.describe(db, of, viewer)?)
            }
            Fill::Variant { names, read, .. } => {
                let index = read(db, subject).ok_or(Mismatch::READER)?;
                let name = names.get(index).ok_or(Mismatch::READER)?;
                enum_value(db, ty, name)?
            }
            Fill::Infos(read) => {
                let elem = slice_elem(db, ty)?;
                let mut items = Vec::new();
                for of in read(db, subject).ok_or(Mismatch::READER)? {
                    items.push(Value::Info(self.describe(db, of, viewer)?));
                }
                Value::Slice { elem, items: items.into() }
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
            Fill::Records { name, read, .. } => {
                let elem = slice_elem(db, ty)?;
                let mut items = Vec::new();
                for item in read(db, subject, viewer).ok_or(Mismatch::READER)? {
                    items.push(self.record(db, name, item, elem, viewer)?);
                }
                Value::Slice { elem, items: items.into() }
            }
        })
    }
}

/// Why a description could not be built: a state `validate`, run when the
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
/// struct a description can hold has a row and every row a field; each
/// row fills its struct for what the struct describes; and each row's kind
/// of fact fits its field's declared type. Passing this is what makes each
/// `Mismatch::TABLES` above unreachable. The error names what disagrees.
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
            Payload::Primitive => {
                let names: Vec<&str> = tables::variants::PRIMITIVES.iter().map(|(_, name)| *name).collect();
                check_enum(db, *payload_ty, "Primitive", &names)?;
            }
            Payload::Record(record) => check_struct(db, record, *payload_ty, Of::Type, &mut checked)?,
        }
    }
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
    let is_named = match db.types.kind(ty) {
        TyKind::Named { def, args } => {
            args.is_empty()
                && (db.def(def).kind == DefKind::Struct)
                && db.def(def).name.is_some_and(|symbol| db.name(symbol) == name)
        }
        _ => false,
    };
    if !is_named {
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
            Fill::Int(_) => {
                let ok = matches!(db.types.kind(field_ty), TyKind::Prim(prim) if prim.is_int());
                fits(db, "an integer", ok)?;
            }
            Fill::Bool(_) => fits(db, "a `bool`", db.types.kind(field_ty) == TyKind::Prim(Prim::Bool))?,
            Fill::Str(_) => {
                let ok = is_ref_to(db, field_ty, |db, to| db.types.kind(to) == TyKind::Prim(Prim::Str));
                fits(db, "a `&str`", ok)?;
            }
            Fill::Info(_) => {
                let info = type_info_ty(db);
                let ok = is_ref_to(db, field_ty, |_, to| to == info);
                fits(db, "a `&TypeInfo`", ok)?;
            }
            Fill::Variant { enum_name, names, .. } => check_enum(db, field_ty, enum_name, names)?,
            Fill::Infos(_) => {
                let info = type_info_ty(db);
                let ok = slice_elem(db, field_ty).is_ok_and(|elem| is_ref_to(db, elem, |_, to| to == info));
                fits(db, "a `&[&TypeInfo]`", ok)?;
            }
            Fill::Strs(_) => {
                let ok = slice_elem(db, field_ty)
                    .is_ok_and(|elem| is_ref_to(db, elem, |db, to| db.types.kind(to) == TyKind::Prim(Prim::Str)));
                fits(db, "a `&[&str]`", ok)?;
            }
            Fill::Records { name: record, of: inner, .. } => match slice_elem(db, field_ty) {
                Ok(elem) => check_struct(db, record, elem, inner, checked)?,
                Err(_) => fits(db, "a slice of records", false)?,
            },
        }
    }
    Ok(())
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
    if !named || !matches!(db.types.kind(backing), TyKind::Prim(prim) if prim.is_int()) {
        return Err(format!("core's `{name}` is not a plain enum backed by an integer"));
    }
    for wanted in names {
        if !variants.iter().any(|(variant, _)| db.name(*variant) == *wanted) {
            return Err(format!("core's `{name}` has no variant `{wanted}`"));
        }
    }
    Ok(())
}

fn is_ref_to(db: &mut Db, ty: TyId, test: impl FnOnce(&mut Db, TyId) -> bool) -> bool {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } => test(db, to),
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

/// `value` as the bits of an integer of type `prim`: two's complement cut
/// to its width, then zero-extended to 64; `None` for a type that is not
/// an integer.
fn truncate(value: i128, prim: Prim) -> Option<u64> {
    let size = prims::prim(prim)?.0.layout.size;
    Some(crate::comptime::arith::truncate(value as u64, size))
}
