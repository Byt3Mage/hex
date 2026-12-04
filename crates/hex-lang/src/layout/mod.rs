//! Value layout: where every byte of a value of each monomorphic type goes.
//! Reflection's field offsets, the comptime interpreter and every back end
//! read the same `Layout`, from the `Db::layout` query.
//!
//! The rules:
//!
//! - primitives have their natural size and alignment (`tables::prims`);
//!   a plain enum is laid out as its backing type;
//! - a reference or raw pointer to a sized type is one 8-byte address. A
//!   reference to a slice or `str` adds the length, and a reference to
//!   `any(..)` adds the vtable address: 16 bytes each. A function value is
//!   the 8-byte packed `FREF` reference;
//! - a struct, tuple or closure keeps its fields in declaration order, each
//!   at the next offset aligned for it, and its size is rounded up to its
//!   alignment, the largest of its fields';
//! - `[T; N]` is `N` values of `T` back to back;
//! - a union is a `u32` tag, the position of the active variant, at offset
//!   0, then the payload at the first offset aligned for every variant;
//! - `?T` is a reference's own address with 0 meaning `null` when `T` is a
//!   reference, a slice or `str` reference, or an `&any`, since a reference
//!   is never 0. Any other `?T` is laid out as a union of `null` (tag 0) and
//!   the value (tag 1);
//! - `Vec(T)` and `String` are `{ buf, len, cap }`, three words; `buf` is the
//!   address of a heap array object, or 0 when there is no buffer;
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

use crate::{
    db::Db,
    resolve::DefKind,
    sema::{
        items::AdtKind,
        tables::intrinsics::Intrinsic,
        ty::{Prim, TyId, TyKind},
    },
};

/// The layout of one type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// In bytes; always a multiple of `align`.
    pub size: u64,
    pub align: u64,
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
    /// A struct, tuple or closure, or a fat reference or a `Vec`: the offset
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

/// `offset` rounded up to a multiple of `align`.
pub fn align_to(offset: u64, align: u64) -> u64 {
    (offset.div_ceil(align)) * align
}

/// Whether `ty` exists only behind a reference.
pub fn is_unsized(db: &Db, ty: TyId) -> bool {
    matches!(
        db.types.kind(ty),
        TyKind::Slice(_) | TyKind::Prim(Prim::Str) | TyKind::Any(_)
    )
}

/// Whether `ty` is a reference with no 0 address, so `?ty` can use 0 for
/// `null`.
pub fn has_null_niche(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Ref { .. })
}

/// The layout of `ty`, which must be sized and monomorphic. Computed by
/// `Db::layout`.
pub fn compute(db: &mut Db, ty: TyId) -> Layout {
    match db.types.kind(ty).clone() {
        TyKind::Prim(prim) => {
            let (size, align, scalar) = tables::prims::prim(prim).expect("`str` has no layout of its own");
            let kind = scalar.map_or(LayoutKind::Zero, LayoutKind::Scalar);
            leaf(size, align, kind)
        }
        TyKind::Ref { to, .. } if is_unsized(db, to) => {
            let pointers = Box::new([0]);
            Layout {
                size: 16,
                align: 8,
                kind: LayoutKind::Fields(Box::new([0, 8])),
                pointers,
                unions: Box::new([]),
            }
        }
        TyKind::Ref { .. } => Layout {
            pointers: Box::new([0]),
            ..leaf(8, 8, LayoutKind::Scalar(Scalar::Address))
        },
        TyKind::Raw(to) if is_unsized(db, to) => leaf(16, 8, LayoutKind::Fields(Box::new([0, 8]))),
        TyKind::Raw(_) => leaf(8, 8, LayoutKind::Scalar(Scalar::Address)),
        TyKind::Fn { .. } => leaf(8, 8, LayoutKind::Scalar(Scalar::Function)),
        TyKind::Enum { backing, .. } => db.layout(backing).as_ref().clone(),
        TyKind::Optional(inner) => optional(db, inner),
        TyKind::Array(elem, len) => {
            let count = len.as_constant().expect("array lengths are concrete in MIR") as u64;
            array(db, elem, count)
        }
        TyKind::Record { union, fields } => {
            let fields: Vec<TyId> = fields.iter().map(|&(_, ty)| ty).collect();
            if union { union_of(db, fields) } else { fields_of(db, &fields) }
        }
        TyKind::Closure { captures, .. } => fields_of(db, &captures),
        TyKind::Named { def, .. } => named(db, ty, def),
        TyKind::Slice(_) | TyKind::Any(_) => unreachable!("unsized types exist only behind references"),
        // A type with an error was reported where it was written. Code
        // that mentions it may still be laid out while a constant is
        // computed, before diagnostics stop the compilation, so it gets
        // a layout with no bytes rather than none.
        TyKind::Error => leaf(0, 1, LayoutKind::Zero),
        TyKind::Type(_) => leaf(8, 8, LayoutKind::Scalar(Scalar::Type)),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
            unreachable!("layouts are made for monomorphic value types")
        }
    }
}

/// A layout the collector finds nothing in.
fn leaf(size: u64, align: u64, kind: LayoutKind) -> Layout {
    Layout {
        size,
        align,
        kind,
        pointers: Box::new([]),
        unions: Box::new([]),
    }
}

/// A named struct, union, enum, `Vec` or `String`.
fn named(db: &mut Db, ty: TyId, def: crate::resolve::DefId) -> Layout {
    if matches!(db.adt(def).attrs.intrinsic, Some(Intrinsic::Vec | Intrinsic::String)) {
        let pointers = Box::new([0]);
        return Layout {
            size: 24,
            align: 8,
            kind: LayoutKind::Fields(Box::new([0, 8, 16])),
            pointers,
            unions: Box::new([]),
        };
    }
    if db.def(def).kind == DefKind::Enum {
        let AdtKind::Enum { backing, .. } = db.adt(def).kind.clone() else {
            unreachable!("an enum's ADT is an enum")
        };
        return db.layout(backing).as_ref().clone();
    }
    let (fields, union) = crate::mir::types::fields(db, ty).expect("a struct or union has fields");
    if union { union_of(db, fields) } else { fields_of(db, &fields) }
}

/// Fields in declaration order, each aligned for itself.
fn fields_of(db: &mut Db, fields: &[TyId]) -> Layout {
    let (mut offset, mut align) = (0, 1);
    let (mut offsets, mut pointers, mut unions) = (Vec::new(), Vec::new(), Vec::new());
    for &field in fields {
        let layout = db.layout(field);
        offset = align_to(offset, layout.align);
        offsets.push(offset);
        pointers.extend(layout.pointers.iter().map(|&p| p + offset));
        unions.extend(layout.unions.iter().map(|u| u.shifted(offset)));
        offset += layout.size;
        align = align.max(layout.align);
    }
    let size = align_to(offset, align);
    let kind = if size == 0 { LayoutKind::Zero } else { LayoutKind::Fields(offsets.into()) };
    Layout {
        size,
        align,
        kind,
        pointers: pointers.into(),
        unions: unions.into(),
    }
}

/// `count` values of `elem` back to back.
fn array(db: &mut Db, elem: TyId, count: u64) -> Layout {
    let layout = db.layout(elem);
    let stride = layout.size;
    let (mut pointers, mut unions) = (Vec::new(), Vec::new());
    for index in 0..count {
        let start = index * stride;
        pointers.extend(layout.pointers.iter().map(|&p| p + start));
        unions.extend(layout.unions.iter().map(|u| u.shifted(start)));
    }
    let size = count * stride;
    let kind = if size == 0 { LayoutKind::Zero } else { LayoutKind::Array { elem, stride, count } };
    Layout {
        size,
        align: layout.align,
        kind,
        pointers: pointers.into(),
        unions: unions.into(),
    }
}

/// A `u32` tag, then the payload aligned for every variant.
fn union_of(db: &mut Db, variants: Vec<TyId>) -> Layout {
    let (mut payload_size, mut payload_align) = (0, 1);
    for &variant in &variants {
        let layout = db.layout(variant);
        payload_size = payload_size.max(layout.size);
        payload_align = payload_align.max(layout.align);
    }
    let payload = align_to(4, payload_align);
    let align = payload_align.max(4);
    let size = align_to(payload + payload_size, align);
    let at = UnionAt { tag: 0, payload, variants: variants.into() };
    Layout {
        size,
        align,
        kind: LayoutKind::Union(at.clone()),
        pointers: Box::new([]),
        unions: Box::new([at]),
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
