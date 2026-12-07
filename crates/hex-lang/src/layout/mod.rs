//! Value layout: where every byte of a value of each monomorphic type goes,
//! and how many registers it is passed in. Reflection's field offsets, the
//! comptime interpreter and every back end read the same `Layout`, from the
//! `Db::layout` query.
//!
//! The arithmetic is the VM's ABI (`hex_vm::abi`); this module says what
//! each Hexlang type is made of:
//!
//! - primitives are the ABI's integers and floats (`tables::prims`); `bool`
//!   is a `u8` and `char` a `u32`; a plain enum is its backing type;
//! - a reference or raw pointer to a sized type is one address. A reference
//!   to a slice or `str` adds the length, and a reference to `any(..)` adds
//!   a vtable address per listed trait, or one for the bare `any`
//!   (`mir::vtable`). A function value is the 8-byte packed `FREF`
//!   reference;
//! - a struct, tuple or closure is an ABI struct of its fields in
//!   declaration order;
//! - `[T; N]` is an ABI array;
//! - a union is an ABI union of its variants' payloads;
//! - `?T` is a reference's own address with 0 meaning `null` when `T` is a
//!   reference, a slice or `str` reference, or an `&any`, since a reference
//!   is never 0. Any other `?T` is a union of `null` (tag 0) and the value
//!   (tag 1);
//! - `List(T)` and `String` are the structs `core` declares: a `&mut [T]`
//!   buffer, whose length is the capacity, then the number of elements in
//!   use;
//! - a `type` value exists only at compile time, as the type's number in
//!   one 8-byte word.
//!
//! Each layout also lists what the garbage collector traces inside it: the
//! offsets of the words that hold heap addresses (`pointers`), and the
//! unions and tagged optionals whose payload decides what else is traced
//! (`unions`). Raw pointers keep nothing alive and are not listed.
//!
//! Layouts exist for sized types only: `[T]`, `str` and `any(..)` exist
//! behind references.
//!
//! `shape` turns layouts into the collector's object shapes.

pub mod shape;
pub mod tables;

#[cfg(test)]
mod shape_tests;
#[cfg(test)]
mod tests;

use hex_vm::abi::{Fields, Form, Int, Variants};

use crate::{
    db::Db,
    resolve::DefKind,
    sema::{
        items::AdtKind,
        ty::{List, Prim, TraitRefId, TyId, TyKind},
    },
};

/// The layout of one type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// In bytes; always a multiple of `align`.
    pub size: u64,
    pub align: u64,
    /// How many registers the value is passed in, or `None` when it is
    /// passed in memory.
    pub words: Option<u8>,
    pub kind: LayoutKind,
    /// Offsets of the words holding heap addresses the collector traces,
    /// outside any union payload, in increasing order.
    pub pointers: Box<[u64]>,
    /// Unions and tagged optionals inside the value, outside any other
    /// union's payload, in increasing order of offset.
    pub unions: Box<[UnionAt]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutKind {
    /// One value of a primitive, enum, pointer or function type.
    Scalar(Scalar),
    /// A struct, tuple or closure, or a fat reference or a `List`: the offset
    /// of each field or word, in order.
    Fields(Box<[u64]>),
    Array {
        elem: TyId,
        stride: u64,
        count: u64,
    },
    Union(UnionAt),
    Optional(OptionalRepr),
    /// No bytes: `void`, `never`, an empty struct or array.
    Zero,
}

/// What kind of value a scalar is, for loads, stores and comparisons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Int {
        bytes: u8,
        signed: bool,
    },
    Float {
        bytes: u8,
    },
    Bool,
    /// A code point, as a `u32`.
    Char,
    /// An 8-byte address: a reference or raw pointer to a sized type.
    Address,
    /// An 8-byte packed function reference.
    Function,
    /// A `type` value, which exists only at compile time: the type's
    /// number (`TyId::index`) in 8 bytes.
    Type,
}

/// How an optional tells `null` from a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionalRepr {
    /// The value is a reference; an address of 0 is `null`.
    Null,
    /// A union of `null` and the value.
    Tagged(UnionAt),
}

/// A union, or a tagged optional, inside a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnionAt {
    /// Offset of the `u32` tag.
    pub tag: u64,
    /// Offset of the payload.
    pub payload: u64,
    /// The payload type of each tag value; `void` for a variant without
    /// one, and for an optional's `null`.
    pub variants: Box<[TyId]>,
}

impl UnionAt {
    /// This union `by` bytes further into a containing value.
    fn shifted(&self, by: u64) -> UnionAt {
        UnionAt {
            tag: self.tag + by,
            payload: self.payload + by,
            variants: self.variants.clone(),
        }
    }
}

/// Whether `ty` exists only behind a reference.
pub fn is_unsized(db: &Db, ty: TyId) -> bool {
    matches!(
        db.types.kind(ty),
        TyKind::Slice(_) | TyKind::Prim(Prim::Str) | TyKind::Any(_)
    )
}

/// How many vtables a reference to `any(traits)` carries: one per listed
/// trait, or one for the bare `any`.
pub fn vtable_count(traits: List<TraitRefId>) -> usize {
    traits.len().max(1)
}

/// The words a reference to the unsized `ty` carries after the data
/// address: the length of a slice or `str`, or the vtables of an `any`.
pub fn meta_words(db: &Db, ty: TyId) -> usize {
    match db.types.kind(ty) {
        TyKind::Any(traits) => vtable_count(traits),
        _ => 1,
    }
}

/// Whether `ty` is a reference with no 0 address, so `?ty` can use 0 for
/// `null`.
pub fn has_null_niche(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Ref { .. })
}

/// The layout of `ty`, which must be sized and monomorphic. Computed by
/// `Db::layout`.
pub fn compute(db: &mut Db, ty: TyId) -> Layout {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => {
            let (form, scalar) = tables::prims::prim(prim).expect("`str` has no layout of its own");
            leaf(form, scalar.map_or(LayoutKind::Zero, LayoutKind::Scalar))
        }
        TyKind::Ref { to, .. } if is_unsized(db, to) => Layout {
            pointers: Box::new([0]),
            ..words(1 + meta_words(db, to))
        },
        TyKind::Ref { .. } => Layout {
            pointers: Box::new([0]),
            ..leaf(Form::ADDR, LayoutKind::Scalar(Scalar::Address))
        },
        TyKind::Raw(to) if is_unsized(db, to) => words(1 + meta_words(db, to)),
        TyKind::Raw(_) => leaf(Form::ADDR, LayoutKind::Scalar(Scalar::Address)),
        TyKind::Fn { .. } => leaf(Form::int(Int::U64), LayoutKind::Scalar(Scalar::Function)),
        TyKind::Enum { backing, .. } => db.layout(backing).as_ref().clone(),
        TyKind::Optional(inner) => optional(db, inner),
        TyKind::Array(elem, len) => {
            let count = db
                .types
                .poly(len)
                .as_constant()
                .expect("array lengths are concrete in MIR") as u64;
            array(db, elem, count)
        }
        TyKind::Record { union, fields } => {
            let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
            if union { union_of(db, fields) } else { fields_of(db, &fields) }
        }
        TyKind::Closure { captures, .. } => {
            let captures = db.types.list(captures).to_vec();
            fields_of(db, &captures)
        }
        TyKind::Named { def, .. } => named(db, ty, def),
        TyKind::Slice(_) | TyKind::Any(_) => unreachable!("unsized types exist only behind references"),
        // A type with an error was reported where it was written. Code
        // that mentions it may still be laid out while a constant is
        // computed, before diagnostics stop the compilation, so it gets
        // a layout with no bytes rather than none.
        TyKind::Error => leaf(Form::VOID, LayoutKind::Zero),
        TyKind::Type(_) => leaf(Form::int(Int::U64), LayoutKind::Scalar(Scalar::Type)),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
            unreachable!("layouts are made for monomorphic value types")
        }
    }
}

/// A layout of `form` the collector finds nothing in.
fn leaf(form: Form, kind: LayoutKind) -> Layout {
    Layout {
        size: form.layout.size,
        align: form.layout.align,
        words: form.words,
        kind,
        pointers: Box::new([]),
        unions: Box::new([]),
    }
}

/// The ABI form `layout` was made from.
fn form(layout: &Layout) -> Form {
    Form {
        layout: hex_vm::abi::Layout { size: layout.size, align: layout.align },
        words: layout.words,
    }
}

/// `count` 8-byte words: a reference to an unsized type.
fn words(count: usize) -> Layout {
    let mut fields = Fields::new();
    let offsets = (0..count).map(|_| fields.add(Form::ADDR).0).collect();
    leaf(fields.finish(), LayoutKind::Fields(offsets))
}

/// A named struct, union or enum.
fn named(db: &mut Db, ty: TyId, def: crate::resolve::DefId) -> Layout {
    if db.def(def).kind == DefKind::Enum {
        let AdtKind::Enum { backing, .. } = db.adt(def).kind.clone() else {
            unreachable!("an enum's ADT is an enum")
        };
        return db.layout(backing).as_ref().clone();
    }
    let (fields, union) = db.fields(ty).expect("a struct or union has fields");
    if union { union_of(db, fields) } else { fields_of(db, &fields) }
}

/// An ABI struct of `fields`.
fn fields_of(db: &mut Db, fields: &[TyId]) -> Layout {
    let mut built = Fields::new();
    let (mut offsets, mut pointers, mut unions) = (Vec::new(), Vec::new(), Vec::new());
    for &field in fields {
        let layout = db.layout(field);
        let (offset, _) = built.add(form(&layout));
        offsets.push(offset);
        pointers.extend(layout.pointers.iter().map(|&p| p + offset));
        unions.extend(layout.unions.iter().map(|u| u.shifted(offset)));
    }
    let form = built.finish();
    let kind = if form.layout.size == 0 { LayoutKind::Zero } else { LayoutKind::Fields(offsets.into()) };
    Layout {
        pointers: pointers.into(),
        unions: unions.into(),
        ..leaf(form, kind)
    }
}

/// An ABI array of `count` values of `elem`.
fn array(db: &mut Db, elem: TyId, count: u64) -> Layout {
    let layout = db.layout(elem);
    let stride = layout.size;
    let (mut pointers, mut unions) = (Vec::new(), Vec::new());
    for index in 0..count {
        let start = index * stride;
        pointers.extend(layout.pointers.iter().map(|&p| p + start));
        unions.extend(layout.unions.iter().map(|u| u.shifted(start)));
    }
    let form = form(&layout).array(count);
    let kind = if form.layout.size == 0 { LayoutKind::Zero } else { LayoutKind::Array { elem, stride, count } };
    Layout {
        pointers: pointers.into(),
        unions: unions.into(),
        ..leaf(form, kind)
    }
}

/// An ABI union of `variants`' payloads.
fn union_of(db: &mut Db, variants: Vec<TyId>) -> Layout {
    let mut built = Variants::new();
    for &variant in &variants {
        built.add(form(&db.layout(variant)));
    }
    let (form, payload) = built.finish();
    let at = UnionAt { tag: 0, payload, variants: variants.into() };
    Layout {
        unions: Box::new([at.clone()]),
        ..leaf(form, LayoutKind::Union(at))
    }
}

/// `?inner`: the reference itself, or a union of `null` and the value.
fn optional(db: &mut Db, inner: TyId) -> Layout {
    if has_null_niche(db, inner) {
        let layout = db.layout(inner);
        return Layout {
            kind: LayoutKind::Optional(OptionalRepr::Null),
            ..layout.as_ref().clone()
        };
    }
    let void = db.types.prim(Prim::Void);
    let union = union_of(db, vec![void, inner]);
    let LayoutKind::Union(at) = union.kind.clone() else { unreachable!("a union lays out as a union") };
    Layout {
        kind: LayoutKind::Optional(OptionalRepr::Tagged(at)),
        ..union
    }
}
