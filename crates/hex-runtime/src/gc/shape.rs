//! Object shapes: where the pointers are inside each kind of heap object.
//!
//! The compiler builds a [`ShapeTable`] and the runtime copies its encoding into linear
//! memory, where the tracer reads it. Every allocation names its shape, so heap tracing is
//! precise.
//!
//! - `LEAF`: no pointers. Tracing stops at the object.
//! - `STRUCT`: a bitmap of pointer words, plus inline unions whose payload layout depends on
//!   a tag. A union's variants are themselves `STRUCT` or `LEAF` shapes, applied at the
//!   payload offset. Nested structs and fixed-size arrays are flattened into the bitmap.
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
//! STRUCT:  [1: u8][pad: 3][nwords: u32][nunions: u32][pad: u32]
//!          [bitmap: u64 * ceil(nwords / 64)]
//!          [unions: (tag_off: u32, payload_off: u32, nvariants: u32, variant: u32 * nvariants)]
//! ARRAY:   [2: u8][pad: 3][elem: u32][stride: u32][pad: u32]
//! FINAL:   [3: u8][pad: 3][finalizer: u32]
//! ```
//!
//! Bit `i` of the bitmap marks the word at byte offset `8 * i` as a pointer. A union tag is a
//! `u32`; a tag outside the variant list traces nothing.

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

    /// A struct of `size` bytes. `pointers` are the byte offsets of its pointer words, each
    /// a multiple of 8. A struct with no pointers and no unions is `LEAF`.
    ///
    /// Panics on an invalid layout, which is a compiler bug.
    pub fn add_struct(&mut self, size: u32, pointers: &[u32], unions: &[UnionShape]) -> ShapeId {
        if pointers.is_empty() && unions.is_empty() {
            return ShapeId::LEAF;
        }
        let nwords = size.div_ceil(8);
        let mut bitmap = vec![0u64; nwords.div_ceil(64) as usize];
        for &offset in pointers {
            assert!((offset % 8) == 0, "pointer offset {offset} is not word-aligned");
            assert!(offset < size, "pointer offset {offset} is outside a {size}-byte struct");
            let word = (offset / 8) as usize;
            bitmap[word / 64] |= 1 << (word % 64);
        }

        let mut rec = vec![STRUCT, 0, 0, 0];
        rec.extend_from_slice(&nwords.to_le_bytes());
        rec.extend_from_slice(&(unions.len() as u32).to_le_bytes());
        rec.extend_from_slice(&0u32.to_le_bytes());
        for bits in bitmap {
            rec.extend_from_slice(&bits.to_le_bytes());
        }
        for u in unions {
            rec.extend_from_slice(&u.tag_offset.to_le_bytes());
            rec.extend_from_slice(&u.payload_offset.to_le_bytes());
            rec.extend_from_slice(&(u.variants.len() as u32).to_le_bytes());
            for v in &u.variants {
                assert!(
                    matches!(self.kinds[v.0 as usize], LEAF | STRUCT),
                    "a union variant is a LEAF or STRUCT shape"
                );
                rec.extend_from_slice(&(v.0 as u32).to_le_bytes());
            }
        }
        self.push(STRUCT, rec)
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
