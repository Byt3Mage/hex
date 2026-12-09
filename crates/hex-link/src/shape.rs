//! Heap object shapes, as a compiler describes them: where the collector
//! finds the pointers inside each kind of object. A runtime encodes them in
//! its own format, in the order of their ids.
//!
//! - `Leaf`: nothing to trace. Every table holds it as id 0.
//! - `Struct`: the offsets of the pointer words, the unions and tagged
//!   optionals whose active variant decides what their payload holds, and
//!   the arrays inside the object whose elements hold either. A variant's
//!   payload is traced with that variant's own shape, and each element of
//!   an array with the element's shape, so a shape's size follows how a
//!   type is written, not how many elements its arrays have.
//! - `Array`: a heap array object, `[count: u64]` then `count` elements
//!   `stride` bytes apart, each traced with the element's shape.
//!
//! A shape names others only by smaller ids, so a table can be read, and
//! merged, in id order.

use alloc::boxed::Box;

/// A shape's position in its table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ShapeId(pub u16);

impl ShapeId {
    pub const LEAF: ShapeId = ShapeId(0);
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Shape {
    Leaf,
    Struct {
        /// The object's size in bytes; the tracer reads whole words.
        size: u64,
        /// Offsets of the pointer words outside the arrays, each a
        /// multiple of 8.
        pointers: Box<[u64]>,
        unions: Box<[UnionShape]>,
        arrays: Box<[ArrayShape]>,
    },
    Array {
        elem: ShapeId,
        stride: u64,
    },
}

/// A union or tagged optional inside a struct shape.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UnionShape {
    pub tag: u64,
    pub payload: u64,
    /// The shape of each variant's payload, by tag value.
    pub variants: Box<[ShapeId]>,
}

/// An array inside a struct shape: `count` elements from `offset`,
/// `stride` bytes apart, each traced with the shape `elem`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ArrayShape {
    pub offset: u64,
    pub count: u64,
    pub stride: u64,
    pub elem: ShapeId,
}

impl Shape {
    /// The shape with every id it names replaced by `map(id)`, or `None`
    /// when `map` gives none for one of them.
    pub fn remap(&self, mut map: impl FnMut(ShapeId) -> Option<ShapeId>) -> Option<Shape> {
        Some(match self {
            Shape::Leaf => Shape::Leaf,
            Shape::Struct { size, pointers, unions, arrays } => Shape::Struct {
                size: *size,
                pointers: pointers.clone(),
                arrays: arrays
                    .iter()
                    .map(|array| Some(ArrayShape { elem: map(array.elem)?, ..array.clone() }))
                    .collect::<Option<_>>()?,
                unions: unions
                    .iter()
                    .map(|union| {
                        Some(UnionShape {
                            tag: union.tag,
                            payload: union.payload,
                            variants: union
                                .variants
                                .iter()
                                .map(|&variant| map(variant))
                                .collect::<Option<_>>()?,
                        })
                    })
                    .collect::<Option<_>>()?,
            },
            Shape::Array { elem, stride } => Shape::Array { elem: map(*elem)?, stride: *stride },
        })
    }
}
