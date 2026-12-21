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
//! Each layout also says what the garbage collector traces inside it
//! (`Trace`): the offsets of the words that hold heap addresses, the unions
//! and tagged optionals whose payload decides what else is traced, and the
//! arrays whose elements hold either, each given once with its count. So a
//! trace grows with how a type is written, never with how many elements
//! its arrays have. Raw pointers keep nothing alive and are not listed.
//!
//! Layouts exist for sized, monomorphic types only: `[T]`, `str` and
//! `any(..)` exist behind references. Every caller asks only for such a
//! type: MIR, the interpreter and the back ends take their types from
//! bodies `mir::verify` passed, which checks that each local's type is
//! concrete and sized; sema's `@sizeof`, `@alignof` and `@layout`
//! refuse an unsized type first; reflection asks only of concrete, sized
//! types. A request for any other type is a compiler bug, kept as an
//! internal error that stops the compile (`refused`).
//!
//! `shape` turns layouts into the collector's object shapes.

pub mod shape;
pub mod tables;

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
    /// What the collector traces inside the value.
    pub trace: Trace,
    /// Whether the value holds an address or a function value anywhere,
    /// in any union variant too: what static data holding it must relocate
    /// (`comptime::statics`). Raw pointers never reach static data.
    pub relocated: bool,
}

/// What the collector traces inside a value, outside any union's payload
/// and any array's elements, each list in increasing order of offset.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    /// Offsets of the words holding heap addresses.
    pub pointers: Box<[u64]>,
    /// Unions and tagged optionals.
    pub unions: Box<[UnionAt]>,
    /// Arrays whose elements trace something.
    pub arrays: Box<[ArrayAt]>,
}

impl Trace {
    /// Whether the value holds nothing to trace.
    pub fn is_empty(&self) -> bool {
        self.pointers.is_empty() && self.unions.is_empty() && self.arrays.is_empty()
    }

    /// The trace of a value holding one heap address, at offset 0.
    fn address() -> Trace {
        Trace { pointers: Box::new([0]), ..Trace::default() }
    }
}

/// An array inside a value whose elements trace something: `count`
/// elements of type `elem` from `offset`, `stride` bytes apart, each traced
/// as `elem`'s layout says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrayAt {
    pub offset: u64,
    pub count: u64,
    pub stride: u64,
    pub elem: TyId,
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
    /// A `module` value, which exists only at compile time: the module's
    /// number (`DefId::index`) in 8 bytes.
    Module,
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

/// The largest size a type may have, so that `@sizeof` gives an `int`
/// (spec 12.8). Past it, sizes are only known to be past it: the ABI's
/// arithmetic saturates.
pub const MAX_SIZE: u64 = i64::MAX as u64;

/// Whether `ty` is a reference with no 0 address, so `?ty` can use 0 for
/// `null`.
pub fn has_null_niche(db: &Db, ty: TyId) -> bool {
    matches!(db.types.kind(ty), TyKind::Ref { .. })
}

/// The layout of `ty`, which must be sized and monomorphic, computed from
/// its parts by `Db::layout`. Each level of a deeply nested type runs
/// through `stack::deep`.
pub fn compute(db: &mut Db, ty: TyId) -> Layout {
    crate::stack::deep(|| compute_kind(db, ty))
}

fn compute_kind(db: &mut Db, ty: TyId) -> Layout {
    match db.types.kind(ty) {
        TyKind::Prim(prim) => match tables::prims::prim(prim) {
            Some((form, scalar)) => leaf(form, scalar.map_or(LayoutKind::Zero, LayoutKind::Scalar)),
            // `str`, which exists behind references.
            None => refused(db, "a layout is asked for `str`"),
        },
        TyKind::Ref { to, .. } if is_unsized(db, to) => Layout {
            trace: Trace::address(),
            relocated: true,
            ..words(1 + meta_words(db, to))
        },
        TyKind::Ref { .. } => Layout {
            trace: Trace::address(),
            relocated: true,
            ..leaf(Form::ADDR, LayoutKind::Scalar(Scalar::Address))
        },
        TyKind::Raw(to) if is_unsized(db, to) => words(1 + meta_words(db, to)),
        TyKind::Raw(_) => leaf(Form::ADDR, LayoutKind::Scalar(Scalar::Address)),
        TyKind::Fn { .. } => Layout {
            relocated: true,
            ..leaf(Form::int(Int::U64), LayoutKind::Scalar(Scalar::Function))
        },
        TyKind::Enum { backing, .. } => db.layout(backing).as_ref().clone(),
        TyKind::Optional(inner) => optional(db, inner),
        TyKind::Array(elem, len) => match db.types.poly(len).as_constant().and_then(|len| u64::try_from(len).ok()) {
            Some(count) => array(db, elem, count),
            // A concrete array type has a constant, valid length (`sema`'s
            // value checks).
            None => refused(db, "a layout is asked for an array whose length is not known"),
        },
        TyKind::Record { union, fields } => {
            let fields: Vec<TyId> = db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
            if union { union_of(db, fields).0 } else { fields_of(db, &fields) }
        }
        TyKind::Closure { captures, .. } => {
            let captures = db.types.list(captures).to_vec();
            fields_of(db, &captures)
        }
        TyKind::Named { def, .. } => named(db, ty, def),
        TyKind::Slice(_) | TyKind::Any(_) => refused(db, "a layout is asked for an unsized type"),
        // A type with an error was reported where it was written. Code
        // that mentions it may still be laid out while a constant is
        // computed, before diagnostics stop the compilation, so it gets
        // a layout with no bytes rather than none.
        TyKind::Error(_) => leaf(Form::VOID, LayoutKind::Zero),
        TyKind::Type(_) => leaf(Form::int(Int::U64), LayoutKind::Scalar(Scalar::Type)),
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) => {
            refused(db, "a layout is asked for a type that is not monomorphic")
        }
    }
}

/// The layout given for a type no layout is made for (see the module
/// documentation): the request is kept as an internal error, which stops
/// the compile, and the layout with no bytes stands in for the code that
/// follows, which is never written.
fn refused(db: &mut Db, what: &'static str) -> Layout {
    let _ = db.internal_error(crate::diagnostics::Diagnostic::internal(None, what));
    zero()
}

/// The layout of a type that holds nothing: what stands for one that
/// could not be laid out, whose error is reported.
pub fn zero() -> Layout {
    leaf(Form::VOID, LayoutKind::Zero)
}

fn leaf(form: Form, kind: LayoutKind) -> Layout {
    Layout {
        size: form.layout.size,
        align: form.layout.align,
        words: form.words,
        kind,
        trace: Trace::default(),
        relocated: false,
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
        // `sema::items` gives an enum definition an enum's ADT.
        let AdtKind::Enum { backing, .. } = db.adt(def).kind.clone() else {
            return refused(db, "an enum's definition has no enum in it");
        };
        return db.layout(backing).as_ref().clone();
    }
    // A struct or union holding itself by value has no size. A constant
    // computed while checking may ask for its layout before the item's own
    // diagnostics are gathered, so the error is kept here as well, and the
    // layout holds nothing.
    if crate::sema::sized::contains_itself(db, def) {
        let error = crate::sema::sized::contains_itself_error(db, def);
        let _ = db.late_diagnostic(error);
        return zero();
    }
    let Some((fields, union)) = db.fields(ty) else {
        return refused(db, "a struct or union has no fields to lay out");
    };
    if union { union_of(db, fields).0 } else { fields_of(db, &fields) }
}

/// An ABI struct of `fields`.
fn fields_of(db: &mut Db, fields: &[TyId]) -> Layout {
    let mut built = Fields::new();
    let mut offsets = Vec::new();
    let (mut pointers, mut unions, mut arrays) = (Vec::new(), Vec::new(), Vec::new());
    let mut relocated = false;
    for &field in fields {
        let layout = db.layout(field);
        let (offset, _) = built.add(form(&layout));
        offsets.push(offset);
        relocated |= layout.relocated;
        let trace = &layout.trace;
        pointers.extend(trace.pointers.iter().map(|&p| p + offset));
        unions.extend(trace.unions.iter().map(|u| u.shifted(offset)));
        arrays.extend(
            trace
                .arrays
                .iter()
                .map(|a| ArrayAt { offset: a.offset + offset, ..a.clone() }),
        );
    }
    let form = built.finish();
    let kind = if form.layout.size == 0 { LayoutKind::Zero } else { LayoutKind::Fields(offsets.into()) };
    Layout {
        trace: Trace {
            pointers: pointers.into(),
            unions: unions.into(),
            arrays: arrays.into(),
        },
        relocated,
        ..leaf(form, kind)
    }
}

/// An ABI array of `count` values of `elem`. Its trace names the element
/// type once, however many elements there are.
fn array(db: &mut Db, elem: TyId, count: u64) -> Layout {
    let layout = db.layout(elem);
    let stride = layout.size;
    let form = form(&layout).array(count);
    let kind = if form.layout.size == 0 { LayoutKind::Zero } else { LayoutKind::Array { elem, stride, count } };
    let trace = match layout.trace.is_empty() || (count == 0) {
        true => Trace::default(),
        false => Trace {
            arrays: Box::new([ArrayAt { offset: 0, count, stride, elem }]),
            ..Trace::default()
        },
    };
    Layout {
        trace,
        relocated: layout.relocated && (count > 0),
        ..leaf(form, kind)
    }
}

/// An ABI union of `variants`' payloads, and where its tag and payload
/// are.
fn union_of(db: &mut Db, variants: Vec<TyId>) -> (Layout, UnionAt) {
    let mut built = Variants::new();
    let mut relocated = false;
    for &variant in &variants {
        let layout = db.layout(variant);
        built.add(form(&layout));
        relocated |= layout.relocated;
    }
    let (form, payload) = built.finish();
    let at = UnionAt { tag: 0, payload, variants: variants.into() };
    let layout = Layout {
        trace: Trace { unions: Box::new([at.clone()]), ..Trace::default() },
        relocated,
        ..leaf(form, LayoutKind::Union(at.clone()))
    };
    (layout, at)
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
    let (union, at) = union_of(db, vec![void, inner]);
    Layout {
        kind: LayoutKind::Optional(OptionalRepr::Tagged(at)),
        ..union
    }
}
