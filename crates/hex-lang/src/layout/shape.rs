//! Object shapes: where the collector finds the pointers inside each kind
//! of heap object. Shapes are built here from layouts, interned, and handed
//! to the hex back end, which encodes them in `hex-runtime`'s `ShapeTable`
//! format in the order of their ids, so the ids here are the runtime's.
//!
//! - `Leaf`: nothing to trace. Every pointer-free type shares it, as id 0.
//! - `Struct`: the offsets of the pointer words, and the unions and tagged
//!   optionals whose active variant decides what their payload holds. A
//!   variant's payload is traced with that variant's own shape.
//! - `Array`: a heap array object, `[count: u64]` then `count` elements
//!   `stride` bytes apart, each traced with the element's shape. `List` and
//!   `String` buffers are these.
//!
//! A struct shape does not record the object's size in bytes, which is why
//! `@alloc` passes `gc_alloc` the size from the layout, while an array shape
//! records its stride, so `gc_alloc_array` needs only the element count.
//!
//! # How to add a kind of shape
//!
//! Add the variant to `Shape`, build it in `Shapes`, and encode it in the
//! back end with the matching `ShapeTable` method; `hex-runtime`'s tracer
//! must understand it first.

use std::collections::HashMap;

use crate::{db::Db, index::IdMap, sema::ty::TyId};

/// An interned shape; its position in `Shapes::list`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ShapeId(pub u16);

impl ShapeId {
    pub const LEAF: ShapeId = ShapeId(0);
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    Leaf,
    Struct {
        /// The object's size in bytes; the tracer reads whole words.
        size: u64,
        /// Offsets of the pointer words, each a multiple of 8.
        pointers: Box<[u64]>,
        unions: Box<[UnionShape]>,
    },
    Array {
        elem: ShapeId,
        stride: u64,
    },
}

/// A union or tagged optional inside a struct shape.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UnionShape {
    pub tag: u64,
    pub payload: u64,
    /// The shape of each variant's payload, by tag value.
    pub variants: Box<[ShapeId]>,
}

/// Every shape a program needs, each stored once.
pub struct Shapes {
    list: Vec<Shape>,
    ids: HashMap<Shape, ShapeId>,
    /// The shape already found for each value type.
    of_type: IdMap<TyId, ShapeId>,
}

impl Default for Shapes {
    fn default() -> Shapes {
        let mut shapes = Shapes {
            list: Vec::new(),
            ids: HashMap::new(),
            of_type: IdMap::new(),
        };
        shapes.intern(Shape::Leaf);
        shapes
    }
}

impl Shapes {
    /// The shapes in id order, for the back end to encode.
    pub fn list(&self) -> &[Shape] {
        &self.list
    }

    /// The shape of a heap object holding one value of `ty`, as `@alloc`
    /// makes.
    pub fn of(&mut self, db: &mut Db, ty: TyId) -> ShapeId {
        if let Some(&id) = self.of_type.get(&ty) {
            return id;
        }
        let layout = db.layout(ty);
        let shape = match layout.pointers.is_empty() && layout.unions.is_empty() {
            true => Shape::Leaf,
            false => {
                let mut unions = Vec::with_capacity(layout.unions.len());
                for at in layout.unions.iter() {
                    let variants = at.variants.iter().map(|&variant| self.of(db, variant)).collect();
                    unions.push(UnionShape { tag: at.tag, payload: at.payload, variants });
                }
                Shape::Struct {
                    size: layout.size,
                    pointers: layout.pointers.clone(),
                    unions: unions.into(),
                }
            }
        };
        let id = self.intern(shape);
        self.of_type.insert(ty, id);
        id
    }

    /// The shape of a heap array object whose elements are values of
    /// `elem`, as `List` buffers are.
    pub fn array_of(&mut self, db: &mut Db, elem: TyId) -> ShapeId {
        let elem_shape = self.of(db, elem);
        let stride = db.layout(elem).size;
        self.intern(Shape::Array { elem: elem_shape, stride })
    }

    fn intern(&mut self, shape: Shape) -> ShapeId {
        if let Some(&id) = self.ids.get(&shape) {
            return id;
        }
        let id = ShapeId(u16::try_from(self.list.len()).expect("a program has at most 65536 shapes"));
        self.list.push(shape.clone());
        self.ids.insert(shape, id);
        id
    }
}
