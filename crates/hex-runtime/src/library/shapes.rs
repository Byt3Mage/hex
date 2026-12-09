//! The collector's shapes for the objects syscall handlers and natives
//! allocate.
//!
//! The compiler gives every type its program allocates a shape. A handler
//! or a native may allocate any type in its signatures, or reachable from
//! them (`HexType::reach`), and any type its library names with
//! `allocates`. Each gets a shape built from its ABI type, added after the
//! program's: an object holding one value of the type, and, for the
//! elements of a slice, `List(T)` or `String`, the array object of them. The
//! collector reads only the shape an object's header names, so an object a
//! library made and a compiled one may use different shapes for the same type.
//!
//! Every address in a library's type keeps its object alive: the runtime has no
//! raw-pointer handle.
//!
//! A resource (spec 12.3) gets a `FINAL` shape for its cells, naming its
//! finalizer, under the key of its path, and its entry carries `RESOURCE`, so
//! `Memory::alloc` refuses it and `Memory::alloc_resource` takes only it.
//!
//! The runtime writes a table from each type's key, its ABI tag
//! (`hex_vm::abi::tag`), to its shape into VM memory, below the collector's
//! area, and its address to the reserved word `ADDR_LIBRARY_SHAPES`, so every
//! call, syscall or native, finds shapes the same way: `[count][(key, shape) *
//! count]`, sorted by key.

use std::collections::BTreeMap;

use hex_vm::{
    Trap,
    abi::{self, Fields, Ty},
    word,
};

use super::resource::{self, Resource};
use crate::{
    HOST_NO_SHAPE,
    gc::{ArrayShape, ShapeId, ShapeTable, UnionShape},
    types::HexType,
};

/// The reserved word holding the address of the libraries' shape table.
pub const ADDR_LIBRARY_SHAPES: usize = 40;

/// Set in a table entry's shape word when the type is a resource.
pub(crate) const RESOURCE: u64 = 1 << 32;

/// The types syscall handlers and natives may allocate, by tag: objects of
/// sized types, and buffers of elements; and the resources, by the key of
/// their paths, with the index of each one's finalizer.
#[derive(Default)]
pub struct LibraryTypes {
    /// By key, so shapes are numbered in the same order on every run.
    allocs: BTreeMap<u64, Alloc>,
    resources: Vec<(u64, u32)>,
}

/// What a handler or a native may allocate.
#[derive(Clone, Copy)]
enum Alloc {
    /// An object holding one value of the type.
    Object(&'static Ty<'static>),
    /// An array object of values of the type, a `List`'s or a slice's buffer.
    Buffer(&'static Ty<'static>),
}

impl LibraryTypes {
    /// Adds objects of `T`; whether they are new, so `T`'s parts are added
    /// once and a type that refers to itself is added in finite time.
    pub fn object<T: HexType>(&mut self) -> bool {
        self.allocs
            .insert(const { abi::tag(T::TY) }, Alloc::Object(T::TY))
            .is_none()
    }

    /// Adds buffers of `T`.
    pub fn buffer<T: HexType>(&mut self) {
        self.allocs
            .insert(const { abi::tag(&Ty::Unsized(T::TY)) }, Alloc::Buffer(T::TY));
    }

    /// Adds the cells of the resource `P`, finalized by finalizer `finalizer`.
    pub(crate) fn resource<P: Resource>(&mut self, finalizer: u32) {
        self.resources.push((const { resource::key::<P>() }, finalizer));
    }
}

/// Adds a shape to `table` for each of `types`. Gives the lookup entries,
/// sorted by key.
pub(crate) fn add(table: &mut ShapeTable, types: &LibraryTypes) -> Vec<(u64, u64)> {
    let mut entries: Vec<(u64, u64)> = types
        .allocs
        .iter()
        .map(|(&key, &alloc)| {
            let shape = match alloc {
                Alloc::Object(ty) => shape_of(table, ty),
                Alloc::Buffer(elem) => {
                    let elem_shape = shape_of(table, elem);
                    table.add_array(elem_shape, abi::size(elem) as u32)
                }
            };
            (key, u64::from(shape.0))
        })
        .collect();
    for &(key, finalizer) in &types.resources {
        entries.push((key, u64::from(table.add_final(finalizer).0) | RESOURCE));
    }
    entries.sort_unstable();
    entries
}

/// Where the collector looks inside a value.
#[derive(Debug, Default)]
pub struct Traced<'t> {
    /// Offsets of the words holding heap addresses, outside any union's
    /// payload and any array, in increasing order.
    pub pointers: Vec<u64>,
    /// Each union's tag offset, payload offset and variants, outside any
    /// other union's payload and any array, in increasing order of offset.
    pub unions: Vec<(u64, u64, &'t [Ty<'t>])>,
    /// Each array whose elements trace something: its offset, count,
    /// stride and element type, kept whole as the compiler keeps it.
    pub arrays: Vec<(u64, u64, u64, &'t Ty<'t>)>,
}

/// Where the collector looks inside a value of `ty`, by the compiler's
/// rules (`hex-lang`'s `layout`).
pub fn traced<'t>(ty: &'t Ty<'t>) -> Traced<'t> {
    let mut out = Traced::default();
    trace(ty, 0, &mut out);
    out
}

fn trace<'t>(ty: &'t Ty<'t>, at: u64, out: &mut Traced<'t>) {
    match abi::unnamed(ty) {
        Ty::Int(_) | Ty::Float(_) => {}
        Ty::Addr(_) => out.pointers.push(at),
        Ty::Struct(fields) => {
            let mut built = Fields::new();
            for field in fields.iter() {
                let (offset, _) = built.add(abi::form(field));
                trace(field, at + offset, out);
            }
        }
        Ty::Union(variants) => out.unions.push((at, at + abi::payload_offset(ty), variants)),
        Ty::Array(elem, len) => {
            let inner = traced(elem);
            let empty = inner.pointers.is_empty() && inner.unions.is_empty() && inner.arrays.is_empty();
            if !empty && (*len > 0) {
                out.arrays.push((at, *len, abi::size(elem), elem));
            }
        }
        Ty::Unsized(_) | Ty::Named(..) => unreachable!("only sized, unnamed types are traced"),
    }
}

/// Whether a value of `ty` may hold a heap address, in any union variant
/// or array element too.
pub fn holds_addresses(ty: &Ty) -> bool {
    let Traced { pointers, unions, arrays } = traced(ty);
    !pointers.is_empty()
        || unions
            .iter()
            .any(|&(_, _, variants)| variants.iter().any(holds_addresses))
        || arrays.iter().any(|&(_, _, _, elem)| holds_addresses(elem))
}

/// The shape of an object holding one value of `ty`, as the compiler
/// builds it.
fn shape_of(table: &mut ShapeTable, ty: &Ty) -> ShapeId {
    let Traced { pointers, unions, arrays } = traced(ty);
    if pointers.is_empty() && unions.is_empty() && arrays.is_empty() {
        return ShapeId::LEAF;
    }
    let pointers: Vec<u32> = pointers.iter().map(|&offset| offset as u32).collect();
    let unions: Vec<UnionShape> = unions
        .iter()
        .map(|&(tag, payload, variants)| UnionShape {
            tag_offset: tag as u32,
            payload_offset: payload as u32,
            variants: variants.iter().map(|variant| shape_of(table, variant)).collect(),
        })
        .collect();
    let arrays: Vec<ArrayShape> = arrays
        .iter()
        .map(|&(offset, count, stride, elem)| ArrayShape {
            offset: offset as u32,
            count: count as u32,
            stride: stride as u32,
            elem: shape_of(table, elem),
        })
        .collect();
    table.add_struct(abi::size(ty) as u32, &pointers, &unions, &arrays)
}

/// The table's bytes.
pub(crate) fn encode(entries: &[(u64, u64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + (16 * entries.len()));
    out.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for &(key, shape) in entries {
        out.extend_from_slice(&key.to_le_bytes());
        out.extend_from_slice(&shape.to_le_bytes());
    }
    out
}

/// The shape for `key`, from the table in `memory`, with `RESOURCE` set when
/// the type is a resource.
pub(crate) fn find(memory: &[u8], key: u64) -> Result<word, Trap> {
    let read = |at: usize| -> Result<u64, Trap> {
        let bytes = memory.get(at..).and_then(|rest| rest.first_chunk::<8>());
        bytes.map(|bytes| u64::from_le_bytes(*bytes)).ok_or(Trap::MemoryOOB)
    };
    let table = usize::try_from(read(ADDR_LIBRARY_SHAPES)?).map_err(|_| Trap::MemoryOOB)?;
    if table == 0 {
        return Err(Trap::Host(HOST_NO_SHAPE));
    }
    // The table's place and count are in memory unsafe code can write, so
    // its entries are checked to lie inside memory: every address and sum
    // below is then less than memory's length.
    let count = usize::try_from(read(table)?).map_err(|_| Trap::MemoryOOB)?;
    let end = count
        .checked_mul(16)
        .and_then(|entries| table.checked_add(8)?.checked_add(entries));
    if end.is_none_or(|end| end > memory.len()) {
        return Err(Trap::MemoryOOB);
    }
    let (mut lo, mut hi) = (0, count);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let entry = table + 8 + (mid * 16);
        match read(entry)?.cmp(&key) {
            core::cmp::Ordering::Equal => return read(entry + 8),
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    Err(Trap::Host(HOST_NO_SHAPE))
}
