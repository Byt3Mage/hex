//! The compiler's shapes as the runtime's shape table, in id order, so
//! the shape ids compiled code allocates with name the same layouts.

use hex_runtime::gc::{ShapeId, ShapeTable, UnionShape};

use crate::layout::shape::{Shape, Shapes};

pub fn table(shapes: &Shapes) -> ShapeTable {
    let mut table = ShapeTable::new();
    for (index, shape) in shapes.list().iter().enumerate() {
        let id = match shape {
            // `ShapeTable::new` already holds shape 0, which is `Leaf`, and
            // the compiler interns `Leaf` once, as shape 0.
            Shape::Leaf => {
                assert_eq!(index, 0, "only shape 0 is `Leaf`");
                continue;
            }
            Shape::Struct { size, pointers, unions } => {
                let pointers: Vec<u32> = pointers.iter().map(|&offset| offset as u32).collect();
                let unions: Vec<UnionShape> = unions
                    .iter()
                    .map(|union| UnionShape {
                        tag_offset: union.tag as u32,
                        payload_offset: union.payload as u32,
                        variants: union.variants.iter().map(|variant| ShapeId(variant.0)).collect(),
                    })
                    .collect();
                table.add_struct(*size as u32, &pointers, &unions)
            }
            Shape::Array { elem, stride } => table.add_array(ShapeId(elem.0), *stride as u32),
        };
        // The runtime turns a struct with no pointers into `LEAF` without
        // adding a record; the compiler interns those as `Leaf`, so every
        // shape after 0 adds one.
        assert_eq!(usize::from(id.0), index, "shape {index} keeps its id");
    }
    table
}
