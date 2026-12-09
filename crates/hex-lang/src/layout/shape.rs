//! Object shapes: where the collector finds the pointers inside each kind
//! of heap object. Shapes are built here from layouts and interned, one
//! table per unit, in the form the linker merges (`hex_link::Shape`): the
//! ids here are the unit's own.
//!
//! - `Leaf`: nothing to trace. Every pointer-free type shares it, as id 0.
//! - `Struct`: the offsets of the pointer words, the unions and tagged
//!   optionals whose active variant decides what their payload holds, and
//!   the arrays whose elements hold either. A variant's payload is traced
//!   with that variant's own shape, and an array's elements with the
//!   element's.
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
//! Add the variant to `hex_link::Shape`, build it in `Shapes`, and encode it
//! in `hex-runtime`'s `ShapeTable::of`; the runtime's tracer must
//! understand it first.

use crate::fx::HashMap;

pub use hex_link::{ArrayShape, Shape, ShapeId, UnionShape};

use crate::{db::Db, index::IdMap, sema::ty::TyId};

/// A unit needs more shapes than an id holds: `ShapeId` is 16 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooManyShapes;

/// The most shapes one unit's table holds.
pub const SHAPE_LIMIT: usize = 1 << 16;

/// Every shape a unit needs, each stored once.
pub struct Shapes {
    list: Vec<Shape>,
    ids: HashMap<Shape, ShapeId>,
    /// The shape already found for each value type.
    of_type: IdMap<TyId, ShapeId>,
}

impl Default for Shapes {
    /// The table holding `Leaf` alone, as id 0.
    fn default() -> Shapes {
        let mut ids = HashMap::default();
        ids.insert(Shape::Leaf, ShapeId::LEAF);
        Shapes {
            list: vec![Shape::Leaf],
            ids,
            of_type: IdMap::new(),
        }
    }
}

impl Shapes {
    /// The shapes in id order.
    pub fn list(&self) -> &[Shape] {
        &self.list
    }

    /// The shapes in id order, for the unit.
    pub fn into_list(self) -> Vec<Shape> {
        self.list
    }

    /// The shape of a heap object holding one value of `ty`, as `@alloc`
    /// makes.
    pub fn of(&mut self, db: &mut Db, ty: TyId) -> Result<ShapeId, TooManyShapes> {
        crate::stack::deep(|| {
            if let Some(&id) = self.of_type.get(&ty) {
                return Ok(id);
            }
            let layout = db.layout(ty);
            let trace = &layout.trace;
            let shape = match trace.is_empty() {
                true => Shape::Leaf,
                false => {
                    let mut unions = Vec::with_capacity(trace.unions.len());
                    for at in trace.unions.iter() {
                        let variants = at
                            .variants
                            .iter()
                            .map(|&variant| self.of(db, variant))
                            .collect::<Result<_, _>>()?;
                        unions.push(UnionShape { tag: at.tag, payload: at.payload, variants });
                    }
                    let mut arrays = Vec::with_capacity(trace.arrays.len());
                    for at in trace.arrays.iter() {
                        let elem = self.of(db, at.elem)?;
                        arrays.push(ArrayShape {
                            offset: at.offset,
                            count: at.count,
                            stride: at.stride,
                            elem,
                        });
                    }
                    Shape::Struct {
                        size: layout.size,
                        pointers: trace.pointers.clone(),
                        unions: unions.into(),
                        arrays: arrays.into(),
                    }
                }
            };
            let id = self.intern(shape)?;
            self.of_type.insert(ty, id);
            Ok(id)
        })
    }

    /// The shape of a heap array object whose elements are values of
    /// `elem`, as `List` buffers are.
    pub fn array_of(&mut self, db: &mut Db, elem: TyId) -> Result<ShapeId, TooManyShapes> {
        let elem_shape = self.of(db, elem)?;
        let stride = db.layout(elem).size;
        self.intern(Shape::Array { elem: elem_shape, stride })
    }

    fn intern(&mut self, shape: Shape) -> Result<ShapeId, TooManyShapes> {
        if let Some(&id) = self.ids.get(&shape) {
            return Ok(id);
        }
        let id = ShapeId(u16::try_from(self.list.len()).map_err(|_| TooManyShapes)?);
        self.list.push(shape.clone());
        self.ids.insert(shape, id);
        Ok(id)
    }
}
