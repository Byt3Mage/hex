//! The collector's shapes for the objects host and native functions
//! allocate.
//!
//! The compiler gives every type its program allocates a shape. A host or
//! native function may allocate any type in its signatures, or reachable
//! from them (`HexType::reach`), and any type the host module names with
//! `allocates`. Each gets a shape built from its ABI type, added after the
//! program's: an object holding one value of the type, and, for the
//! elements of a slice, `vec(T)` or `string`, the array object of them. The
//! collector reads only the shape an object's header names, so a host-made
//! object and a compiled one may use different shapes for the same type.
//!
//! Every address in a host type keeps its object alive: the runtime has no
//! raw-pointer handle.
//!
//! The runtime writes a table from each type's key, its ABI tag
//! (`hex_vm::abi::tag`), to its shape into VM memory, below the collector's
//! area, and its address to the reserved word `ADDR_HOST_SHAPES`, so every
//! call, host or native, finds shapes the same way: `[count][(key, shape) *
//! count]`, sorted by key.

use std::collections::HashMap;

use hex_vm::{
    Trap,
    abi::{self, Fields, Ty},
    word,
};

use crate::{
    ABORT_NO_SHAPE,
    gc::{ShapeId, ShapeTable, UnionShape},
    types::HexType,
};

/// The reserved word holding the address of the host's shape table.
pub const ADDR_HOST_SHAPES: usize = 40;

/// The types host and native functions may allocate, by tag: objects of
/// sized types, and buffers of elements.
#[derive(Default)]
pub struct HostTypes(HashMap<u64, Alloc>);

/// What a host function may allocate.
#[derive(Clone, Copy)]
enum Alloc {
    /// An object holding one value of the type.
    Object(&'static Ty<'static>),
    /// An array object of values of the type, a `vec`'s or a slice's buffer.
    Buffer(&'static Ty<'static>),
}

impl HostTypes {
    /// Adds objects of `T`; whether they are new, so `T`'s parts are added
    /// once and a type that refers to itself is added in finite time.
    pub fn object<T: HexType>(&mut self) -> bool {
        self.0.insert(const { abi::tag(T::TY) }, Alloc::Object(T::TY)).is_none()
    }

    /// Adds buffers of `T`.
    pub fn buffer<T: HexType>(&mut self) {
        self.0
            .insert(const { abi::tag(&Ty::Unsized(T::TY)) }, Alloc::Buffer(T::TY));
    }
}

/// Adds a shape to `table` for each of `types`. Gives the lookup entries,
/// sorted by key.
pub(crate) fn add(table: &mut ShapeTable, types: &HostTypes) -> Vec<(u64, u64)> {
    let mut entries: Vec<(u64, u64)> = types
        .0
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
    entries.sort_unstable();
    entries
}

/// Where the collector looks inside a value.
#[derive(Debug, Default)]
pub struct Traced<'t> {
    /// Offsets of the words holding heap addresses, outside any union's
    /// payload, in increasing order.
    pub pointers: Vec<u64>,
    /// Each union's tag offset, payload offset and variants, outside any
    /// other union's payload, in increasing order of offset.
    pub unions: Vec<(u64, u64, &'t [Ty<'t>])>,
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
            let stride = abi::size(elem);
            for index in 0..*len {
                trace(elem, at + (index * stride), out);
            }
        }
        Ty::Unsized(_) | Ty::Named(..) => unreachable!("only sized, unnamed types are traced"),
    }
}

/// The shape of an object holding one value of `ty`, as the compiler
/// builds it.
fn shape_of(table: &mut ShapeTable, ty: &Ty) -> ShapeId {
    let Traced { pointers, unions } = traced(ty);
    if pointers.is_empty() && unions.is_empty() {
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
    table.add_struct(abi::size(ty) as u32, &pointers, &unions)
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

/// The shape for `key`, from the table in `memory`.
pub(crate) fn find(memory: &[u8], key: u64) -> Result<word, Trap> {
    let read = |at: usize| -> Result<u64, Trap> {
        let bytes = memory.get(at..(at + 8)).ok_or(Trap::MemoryOOB)?;
        Ok(u64::from_le_bytes(bytes.try_into().expect("8 bytes")))
    };
    let table = read(ADDR_HOST_SHAPES)? as usize;
    if table == 0 {
        return Err(Trap::Abort(ABORT_NO_SHAPE));
    }
    let (mut lo, mut hi) = (0, read(table)? as usize);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let entry = table + 8 + (mid * 16);
        match read(entry)?.cmp(&key) {
            core::cmp::Ordering::Equal => return read(entry + 8),
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    Err(Trap::Abort(ABORT_NO_SHAPE))
}
