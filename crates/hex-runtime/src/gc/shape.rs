//! Object shapes: where the pointers are inside each kind of heap object.
//!
//! The runtime builds a [`ShapeTable`] from the program's shapes, as the linker merged them
//! ([`ShapeTable::of`]), adds the libraries' shapes after them, and copies its encoding into
//! linear memory, where the tracer reads it. Every allocation names its shape, so heap tracing
//! is precise.
//!
//! - `LEAF`: no pointers. Tracing stops at the object.
//! - `STRUCT`: the offsets of its pointer words, the inline unions whose payload layout
//!   depends on a tag, and the inline arrays whose elements hold either. A union's variants
//!   and an array's elements are themselves `STRUCT` or `LEAF` shapes, applied at the payload
//!   offset and at each element. Nested structs are flattened into the offsets; an array is
//!   kept whole, so a record's size follows the type, not its element counts.
//! - `ARRAY`: a whole object laid out as `[count: u64][count elements of stride bytes]`,
//!   each element traced with the element shape. Allocated with `gc_alloc_array`.
//! - `FINAL`: a library's resource cell (spec 12.3): no pointers, and finalizer `finalizer`
//!   of the libraries runs once the cell is found dead while open (see the collector's
//!   documentation). Only [`Gc::alloc_resource`] allocates with it.
//!
//! Encoding, all little-endian:
//!
//! ```text
//! table:   [n: u32][pad: u32][record offset: u32 * n][pad to 8][records]
//! LEAF:    [0: u8][pad: 7]
//! STRUCT:  [1: u8][pad: 3][npointers: u32][nunions: u32][narrays: u32]
//!          [pointer offset: u32 * npointers]
//!          [unions: (tag_off: u32, payload_off: u32, nvariants: u32, variant: u32 * nvariants)]
//!          [arrays: (offset: u32, count: u32, stride: u32, elem: u32)]
//! ARRAY:   [2: u8][pad: 3][elem: u32][stride: u32][pad: u32]
//! FINAL:   [3: u8][pad: 3][finalizer: u32]
//! ```
//!
//! Each pointer offset is a multiple of 8. A union tag is a `u32`; a tag outside the variant
//! list traces nothing.

pub const LEAF: u8 = 0;
pub const STRUCT: u8 = 1;
pub const ARRAY: u8 = 2;
pub const FINAL: u8 = 3;

/// Index of a shape in its table. Shape 0 is always `LEAF`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShapeId(pub u16);

impl ShapeId {
    pub const LEAF: ShapeId = ShapeId(0);
}

/// A union stored inline in a struct.
pub struct UnionShape {
    pub tag_offset: u32,
    pub payload_offset: u32,
    pub variants: Vec<ShapeId>,
}

/// An array stored inline in a struct: `count` elements from `offset`, `stride` bytes apart,
/// each traced with `elem`.
pub struct ArrayShape {
    pub offset: u32,
    pub count: u32,
    pub stride: u32,
    pub elem: ShapeId,
}

/// Why a program's shapes cannot be loaded: a compiler's bug, or an object too large for this
/// runtime's 32-bit offsets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeError {
    /// Shape 0 is not `Leaf`.
    FirstNotLeaf,
    /// A size, offset or count does not fit 32 bits.
    TooLarge,
    /// A pointer is not word-aligned or lies outside its struct, or a shape names one that is
    /// not a `LEAF` or `STRUCT` shape before it.
    Malformed,
}

#[derive(Clone)]
pub struct ShapeTable {
    records: Vec<Vec<u8>>,
    kinds: Vec<u8>,
}

impl Default for ShapeTable {
    fn default() -> Self {
        Self::new()
    }
}

impl ShapeTable {
    pub fn new() -> Self {
        let mut table = Self { records: Vec::new(), kinds: Vec::new() };
        table.push(LEAF, vec![LEAF, 0, 0, 0, 0, 0, 0, 0]);
        table
    }

    /// The table of `shapes`, each keeping its id: shape `i` of `shapes` is shape `i` of the
    /// table. Shape 0 is `Leaf`, and an empty list is the table of `Leaf` alone.
    pub fn of(shapes: &[hex_link::Shape]) -> Result<ShapeTable, ShapeError> {
        use hex_link::Shape;
        if shapes.first().is_some_and(|first| *first != Shape::Leaf) {
            return Err(ShapeError::FirstNotLeaf);
        }
        let narrow = |value: u64| u32::try_from(value).map_err(|_| ShapeError::TooLarge);
        let mut table = ShapeTable::new();
        for shape in shapes.iter().skip(1) {
            match shape {
                // A struct with nothing to trace is a `LEAF` record of its own, so the ids
                // after it stay the linker's.
                Shape::Leaf => {
                    table.push(LEAF, vec![LEAF, 0, 0, 0, 0, 0, 0, 0]);
                }
                Shape::Struct { pointers, unions, arrays, .. }
                    if pointers.is_empty() && unions.is_empty() && arrays.is_empty() =>
                {
                    table.push(LEAF, vec![LEAF, 0, 0, 0, 0, 0, 0, 0]);
                }
                Shape::Struct { size, pointers, unions, arrays } => {
                    let pointers: Vec<u32> = pointers
                        .iter()
                        .map(|&offset| narrow(offset))
                        .collect::<Result<_, _>>()?;
                    let unions: Vec<UnionShape> = unions
                        .iter()
                        .map(|union| {
                            Ok(UnionShape {
                                tag_offset: narrow(union.tag)?,
                                payload_offset: narrow(union.payload)?,
                                variants: union.variants.iter().map(|variant| ShapeId(variant.0)).collect(),
                            })
                        })
                        .collect::<Result<_, ShapeError>>()?;
                    let arrays: Vec<ArrayShape> = arrays
                        .iter()
                        .map(|array| {
                            Ok(ArrayShape {
                                offset: narrow(array.offset)?,
                                count: narrow(array.count)?,
                                stride: narrow(array.stride)?,
                                elem: ShapeId(array.elem.0),
                            })
                        })
                        .collect::<Result<_, ShapeError>>()?;
                    let record = table.struct_record(narrow(*size)?, &pointers, &unions, &arrays)?;
                    table.push(STRUCT, record);
                }
                Shape::Array { elem, stride } => {
                    if !table.traceable(ShapeId(elem.0)) {
                        return Err(ShapeError::Malformed);
                    }
                    table.add_array(ShapeId(elem.0), narrow(*stride)?);
                }
            }
        }
        Ok(table)
    }

    /// A struct of `size` bytes. `pointers` are the byte offsets of its pointer words, each
    /// a multiple of 8. A struct with no pointers, unions or arrays is `LEAF`.
    ///
    /// Panics on an invalid layout, which is a bug in the runtime's own shapes.
    pub fn add_struct(&mut self, size: u32, pointers: &[u32], unions: &[UnionShape], arrays: &[ArrayShape]) -> ShapeId {
        if pointers.is_empty() && unions.is_empty() && arrays.is_empty() {
            return ShapeId::LEAF;
        }
        let record = self
            .struct_record(size, pointers, unions, arrays)
            .expect("the runtime's own shapes are well formed");
        self.push(STRUCT, record)
    }

    /// Whether `id` names a `LEAF` or `STRUCT` shape already in the table: what a union
    /// variant and an array element are traced with.
    fn traceable(&self, id: ShapeId) -> bool {
        matches!(self.kinds.get(id.0 as usize), Some(&(LEAF | STRUCT)))
    }

    /// The `STRUCT` record of a struct of `size` bytes with pointer words at `pointers`,
    /// unions `unions` and arrays `arrays`.
    fn struct_record(
        &self,
        size: u32,
        pointers: &[u32],
        unions: &[UnionShape],
        arrays: &[ArrayShape],
    ) -> Result<Vec<u8>, ShapeError> {
        let count = |n: usize| u32::try_from(n).map_err(|_| ShapeError::TooLarge);
        let mut rec = vec![STRUCT, 0, 0, 0];
        rec.extend_from_slice(&count(pointers.len())?.to_le_bytes());
        rec.extend_from_slice(&count(unions.len())?.to_le_bytes());
        rec.extend_from_slice(&count(arrays.len())?.to_le_bytes());
        for &offset in pointers {
            let inside = offset.checked_add(8).is_some_and(|end| end <= size);
            if ((offset % 8) != 0) || !inside {
                return Err(ShapeError::Malformed);
            }
            rec.extend_from_slice(&offset.to_le_bytes());
        }
        for u in unions {
            rec.extend_from_slice(&u.tag_offset.to_le_bytes());
            rec.extend_from_slice(&u.payload_offset.to_le_bytes());
            rec.extend_from_slice(&count(u.variants.len())?.to_le_bytes());
            for v in &u.variants {
                if !self.traceable(*v) {
                    return Err(ShapeError::Malformed);
                }
                rec.extend_from_slice(&(v.0 as u32).to_le_bytes());
            }
        }
        for a in arrays {
            let end = u64::from(a.count)
                .checked_mul(u64::from(a.stride))
                .and_then(|bytes| bytes.checked_add(u64::from(a.offset)));
            if !self.traceable(a.elem) || end.is_none_or(|end| end > u64::from(size)) {
                return Err(ShapeError::Malformed);
            }
            rec.extend_from_slice(&a.offset.to_le_bytes());
            rec.extend_from_slice(&a.count.to_le_bytes());
            rec.extend_from_slice(&a.stride.to_le_bytes());
            rec.extend_from_slice(&(a.elem.0 as u32).to_le_bytes());
        }
        Ok(rec)
    }

    /// An array object whose elements have shape `elem` and are `stride` bytes apart.
    pub fn add_array(&mut self, elem: ShapeId, stride: u32) -> ShapeId {
        assert!(
            matches!(self.kinds[elem.0 as usize], LEAF | STRUCT),
            "an array element is a LEAF or STRUCT shape"
        );
        let mut rec = vec![ARRAY, 0, 0, 0];
        rec.extend_from_slice(&(elem.0 as u32).to_le_bytes());
        rec.extend_from_slice(&stride.to_le_bytes());
        rec.extend_from_slice(&0u32.to_le_bytes());
        self.push(ARRAY, rec)
    }

    /// A resource cell, finalized by finalizer `finalizer` of the libraries once it is found
    /// dead while open. It holds no pointers.
    pub fn add_final(&mut self, finalizer: u32) -> ShapeId {
        let mut rec = vec![FINAL, 0, 0, 0];
        rec.extend_from_slice(&finalizer.to_le_bytes());
        self.push(FINAL, rec)
    }

    pub fn encode(&self) -> Vec<u8> {
        let n = self.records.len();
        let mut out = Vec::new();
        out.extend_from_slice(&(n as u32).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.resize((8 + (4 * n)).next_multiple_of(8), 0);

        for (i, rec) in self.records.iter().enumerate() {
            let at = out.len() as u32;
            out[(8 + (4 * i))..(12 + (4 * i))].copy_from_slice(&at.to_le_bytes());
            out.extend_from_slice(rec);
            out.resize(out.len().next_multiple_of(8), 0);
        }
        out
    }

    fn push(&mut self, kind: u8, rec: Vec<u8>) -> ShapeId {
        let id = u16::try_from(self.records.len()).expect("more than 65535 shapes");
        self.records.push(rec);
        self.kinds.push(kind);
        ShapeId(id)
    }
}
