//! Reflection: the `TypeInfo` values `@typeinfo` returns, built from the
//! type system and from layouts.
//!
//! `core.hxl` alone decides what a `TypeInfo` holds: its variants, the
//! structs they carry, and those structs' fields. The compiler never lists
//! them itself. It reads the declarations and fills each part by its name
//! from two tables:
//!
//! - `tables::variants` says which variant describes each kind of type and
//!   what its payload is;
//! - `tables::facts` says what fills each field of each core struct.
//!
//! A table row produces a `Fact`, something the compiler knows such as an
//! integer, a name or another type. `Reflection` turns facts into `Value`s
//! shaped by the declared field types: a struct is built field by field,
//! a list becomes a slice, and another type becomes a reference to that
//! type's own `TypeInfo`. A declared field with no row, or a row whose fact
//! does not fit the field's type, is a compiler bug, reported with the
//! struct and field it concerns; the tests reflect every kind of type, so
//! such a mismatch fails them.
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
//! Edit the declarations in `core.hxl`, then the rows: a new or renamed
//! field needs its row in `tables::facts`, and a new variant needs its row
//! in `tables::variants` and a case in `tables::variants::variant_of`.

pub mod tables;

#[cfg(test)]
mod tests;

use std::collections::HashMap;

use crate::{
    db::Db,
    layout::tables::prims,
    resolve::{DefId, DefKind},
    sema::{
        items::AdtKind,
        ty::{Prim, TyId, TyKind},
    },
    syntax::symbol::Symbol,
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

/// What a table row says a field holds, before it is shaped by the
/// field's declared type.
#[derive(Clone, Debug)]
pub enum Fact {
    Int(i64),
    Bool(bool),
    Str(String),
    /// The description of this type, seen by the same viewer.
    Info(TyId),
    /// The variant of a plain enum with this name.
    Variant(&'static str),
    /// A slice; each item is shaped by the slice's element type.
    List(Vec<Fact>),
    /// A struct whose fields are filled from their rows for this subject.
    Record(Subject),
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

/// Every description a program needs, each built once.
#[derive(Default)]
pub struct Reflection {
    list: Vec<Info>,
    ids: HashMap<(TyId, Viewer), InfoId>,
}

impl Reflection {
    /// The descriptions in id order.
    pub fn list(&self) -> &[Info] {
        &self.list
    }

    /// The description of `ty` as `viewer` sees it, and of every type it
    /// mentions. A type that mentions itself, through a reference in a
    /// field, refers to its own description.
    pub fn info(&mut self, db: &mut Db, ty: TyId, viewer: Viewer) -> InfoId {
        if let Some(&id) = self.ids.get(&(ty, viewer)) {
            return id;
        }
        // The id is reserved before the value is built, so a description
        // that reaches its own type finds this id instead of recursing.
        let id = InfoId(u32::try_from(self.list.len()).expect("fewer than 2^32 descriptions"));
        self.ids.insert((ty, viewer), id);
        self.list.push(Info { ty, viewer, value: Value::Void });
        let value = self.type_info(db, ty, viewer);
        self.list[id.0 as usize].value = value;
        id
    }

    /// The `TypeInfo` union value for `ty`.
    fn type_info(&mut self, db: &mut Db, ty: TyId, viewer: Viewer) -> Value {
        let info_ty = type_info_ty(db);
        let variant = tables::variants::variant_of(db, ty);
        let (tag, payload_ty) = declared_fields(db, info_ty)
            .into_iter()
            .enumerate()
            .find(|(_, (name, _))| name == variant)
            .map(|(tag, (_, field_ty))| (tag as u32, field_ty))
            .unwrap_or_else(|| panic!("core's `TypeInfo` has no variant `{variant}`"));
        let fill = tables::variants::payload(variant);
        let fact = fill(db, ty);
        let payload = self.shape(db, fact, payload_ty, viewer, ("TypeInfo", variant));
        Value::Union { ty: info_ty, tag, payload: Box::new(payload) }
    }

    /// `fact` as a value of the declared type `ty`. `at` names the core
    /// struct and field being filled, for the message when they disagree.
    fn shape(&mut self, db: &mut Db, fact: Fact, ty: TyId, viewer: Viewer, at: (&str, &str)) -> Value {
        let kind = db.types.kind(ty).clone();
        match (fact, kind) {
            (Fact::Int(value), TyKind::Prim(prim)) if is_integer(prim) => {
                Value::Scalar { ty, bits: truncate(value, prim) }
            }
            (Fact::Bool(value), TyKind::Prim(Prim::Bool)) => Value::Scalar { ty, bits: u64::from(value) },
            (Fact::Void, TyKind::Prim(Prim::Void)) => Value::Void,
            (Fact::Str(text), TyKind::Ref { to, .. }) if is_prim(db, to, Prim::Str) => {
                Value::Str(db.interner.intern(&text))
            }
            (Fact::Info(of), TyKind::Ref { to, .. }) if to == type_info_ty(db) => {
                Value::Info(self.info(db, of, viewer))
            }
            (Fact::List(items), TyKind::Ref { to, .. }) if matches!(db.types.kind(to), TyKind::Slice(_)) => {
                let TyKind::Slice(elem) = db.types.kind(to).clone() else { unreachable!("matched as a slice") };
                let items = items
                    .into_iter()
                    .map(|item| self.shape(db, item, elem, viewer, at))
                    .collect();
                Value::Slice { elem, items }
            }
            (Fact::Variant(name), TyKind::Named { def, .. }) if db.def(def).kind == DefKind::Enum => {
                let AdtKind::Enum { backing, variants } = db.adt(def).kind.clone() else {
                    unreachable!("an enum's ADT is an enum")
                };
                let value = variants
                    .iter()
                    .find(|(variant, _)| db.name(*variant) == name)
                    .map(|&(_, value)| value)
                    .unwrap_or_else(|| panic!("core's `{}.{}` has no variant `{name}`", at.0, at.1));
                let TyKind::Prim(backing) = db.types.kind(backing).clone() else {
                    unreachable!("an enum is backed by an integer")
                };
                Value::Scalar { ty, bits: truncate(value, backing) }
            }
            (Fact::Record(subject), TyKind::Named { def, .. }) if db.def(def).kind == DefKind::Struct => {
                let struct_name = db.name(db.def(def).name.expect("structs are named")).to_string();
                let mut fields = Vec::new();
                for (field, field_ty) in declared_fields(db, ty) {
                    let fill = tables::facts::fill(&struct_name, &field).unwrap_or_else(|| {
                        panic!("core's `{struct_name}.{field}` has no row in `reflect::tables::facts`")
                    });
                    let fact = fill(db, subject, viewer);
                    fields.push(self.shape(db, fact, field_ty, viewer, (&struct_name, &field)));
                }
                Value::Struct { ty, fields: fields.into() }
            }
            (fact, _) => {
                let declared = crate::sema::display::show(db, ty);
                panic!("core's `{}.{}` is `{declared}`, which cannot hold {fact:?}", at.0, at.1)
            }
        }
    }
}

/// The core `TypeInfo` union.
pub fn type_info_ty(db: &mut Db) -> TyId {
    let def = core_item(db, "TypeInfo");
    db.types.intern(TyKind::Named { def, args: Box::new([]) })
}

/// The item `name` at the root of `core`.
pub fn core_item(db: &mut Db, name: &str) -> DefId {
    let core = db.core_package();
    let items = db.package_items(core);
    let symbol = db.interner.intern(name);
    *items.modules[&items.root]
        .items
        .get(&symbol)
        .unwrap_or_else(|| panic!("core declares `{name}`"))
}

/// The names and types of the fields of a core struct or union, which
/// take no arguments, in declaration order.
pub fn declared_fields(db: &mut Db, ty: TyId) -> Vec<(String, TyId)> {
    let TyKind::Named { def, .. } = db.types.kind(ty).clone() else {
        unreachable!("core reflection types are declared")
    };
    let fields = match db.adt(def).kind.clone() {
        AdtKind::Struct(fields) | AdtKind::Union(fields) => fields,
        AdtKind::Enum { .. } => unreachable!("an enum has no fields"),
    };
    fields
        .into_iter()
        .map(|(field, field_ty)| (tables::facts::field_name(db, field), field_ty))
        .collect()
}

fn is_prim(db: &Db, ty: TyId, prim: Prim) -> bool {
    *db.types.kind(ty) == TyKind::Prim(prim)
}

fn is_integer(prim: Prim) -> bool {
    matches!(
        prim,
        Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 | Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64
    )
}

/// `value` as the bits of an integer of type `prim`: two's complement cut
/// to its width, then zero-extended to 64.
fn truncate(value: i64, prim: Prim) -> u64 {
    let (size, _, _) = prims::prim(prim).expect("integers have a layout");
    match size {
        8 => value as u64,
        _ => (value as u64) & ((1u64 << (size * 8)) - 1),
    }
}
