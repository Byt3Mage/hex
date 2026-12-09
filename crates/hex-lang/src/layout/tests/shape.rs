//! Tests of object shapes, encoded with `hex-runtime`'s own `ShapeTable`
//! as the runtime will, so the records are the runtime's.

use hex_runtime::gc::ShapeTable;

use super::super::shape::{Shape, ShapeId, Shapes};
use crate::sema::test_support::probe;

/// The runtime's table of `shapes`, in id order.
fn encode(shapes: &Shapes) -> ShapeTable {
    ShapeTable::of(shapes.list()).expect("the compiler's shapes load")
}

/// The bytes of record `index` in an encoded table, `len` of them.
fn record(encoded: &[u8], index: usize, len: usize) -> &[u8] {
    let at = 8 + (4 * index);
    let offset = u32::from_le_bytes(encoded[at..(at + 4)].try_into().unwrap()) as usize;
    &encoded[offset..(offset + len)]
}

#[test]
fn pointer_free_types_share_the_leaf() {
    let (mut db, _, tys) = probe("struct P { x: f64, y: f64 } fn probe(a: int, b: [u8; 100], c: P) {}");
    let mut shapes = Shapes::default();
    let ids: Vec<ShapeId> = tys
        .iter()
        .map(|&ty| shapes.of(&mut db, ty).expect("the table has room"))
        .collect();
    assert_eq!(ids, [ShapeId::LEAF; 3]);
    assert_eq!(shapes.list(), [Shape::Leaf]);
}

#[test]
fn structs_mark_their_pointer_words() {
    let (mut db, _, tys) = probe(
        "struct R { x: u8, r: &int, y: u32 }
         struct Same { a: u64, b: &bool, c: u64 }
         fn probe(r: R, same: Same) {}",
    );
    let mut shapes = Shapes::default();
    let (r, same) = (
        shapes.of(&mut db, tys[0]).expect("room"),
        shapes.of(&mut db, tys[1]).expect("room"),
    );
    // The same pointer words in the same size of object is one shape.
    assert_eq!((r, same), (ShapeId(1), ShapeId(1)));
    let encoded = encode(&shapes).encode();
    // STRUCT, one pointer, no unions, no arrays, then the pointer at 8.
    let mut expected = vec![1, 0, 0, 0];
    for word in [1u32, 0, 0, 8] {
        expected.extend_from_slice(&word.to_le_bytes());
    }
    assert_eq!(record(&encoded, 1, expected.len()), expected);
}

#[test]
fn unions_and_optionals_name_each_variants_shape() {
    let (mut db, _, tys) = probe(
        "union U { r: &int, n: int }
         fn probe(u: U, o: ?List(int), p: ?&int) {}",
    );
    let mut shapes = Shapes::default();
    let ids: Vec<ShapeId> = tys
        .iter()
        .map(|&ty| shapes.of(&mut db, ty).expect("the table has room"))
        .collect();
    let reference = Shape::Struct {
        size: 8,
        pointers: Box::new([0]),
        unions: Box::new([]),
        arrays: Box::new([]),
    };
    let vec = Shape::Struct {
        size: 24,
        pointers: Box::new([0]),
        unions: Box::new([]),
        arrays: Box::new([]),
    };
    let list = shapes.list();
    let shape_of = |id: ShapeId| &list[id.0 as usize];
    let Shape::Struct { unions, pointers, .. } = shape_of(ids[0]) else {
        panic!("a union is a struct shape")
    };
    assert!(pointers.is_empty());
    assert_eq!((unions[0].tag, unions[0].payload), (0, 8));
    assert_eq!(*shape_of(unions[0].variants[0]), reference);
    assert_eq!(unions[0].variants[1], ShapeId::LEAF);
    // `?List(int)` is a tagged union of `null` and the vector.
    let Shape::Struct { unions, .. } = shape_of(ids[1]) else {
        panic!("a tagged optional is a struct shape")
    };
    assert_eq!(unions[0].variants[0], ShapeId::LEAF);
    assert_eq!(*shape_of(unions[0].variants[1]), vec);
    // `?&int` is the reference itself.
    assert_eq!(*shape_of(ids[2]), reference);
    encode(&shapes);
}

#[test]
fn vec_buffers_are_array_shapes() {
    let (mut db, _, tys) = probe("fn probe(a: &int, b: u16) {}");
    let mut shapes = Shapes::default();
    let refs = shapes.array_of(&mut db, tys[0]).expect("room");
    let shorts = shapes.array_of(&mut db, tys[1]).expect("room");
    let list = shapes.list();
    assert_eq!(list[refs.0 as usize], Shape::Array { elem: ShapeId(1), stride: 8 });
    assert_eq!(list[shorts.0 as usize], Shape::Array { elem: ShapeId::LEAF, stride: 2 });
    let encoded = encode(&shapes).encode();
    let mut expected = vec![2, 0, 0, 0];
    for word in [1u32, 8, 0] {
        expected.extend_from_slice(&word.to_le_bytes());
    }
    assert_eq!(record(&encoded, refs.0 as usize, expected.len()), expected);
}

#[test]
fn arrays_inside_structs_name_their_element_shape_once() {
    let (mut db, _, tys) = probe("struct Big { n: int, a: [&int; 1000000000] } fn probe(b: Big) {}");
    let mut shapes = Shapes::default();
    let big = shapes.of(&mut db, tys[0]).expect("room");
    let list = shapes.list();
    let Shape::Struct { pointers, arrays, .. } = &list[big.0 as usize] else {
        panic!("a struct shape")
    };
    assert!(pointers.is_empty());
    assert_eq!(
        (arrays[0].offset, arrays[0].count, arrays[0].stride),
        (8, 1000000000, 8)
    );
    // One element's shape: a single reference.
    let Shape::Struct { size: 8, pointers, .. } = &list[arrays[0].elem.0 as usize] else {
        panic!("an element shape")
    };
    assert_eq!(&**pointers, [0]);
    // The object is past this runtime's 32-bit offsets, which it refuses
    // rather than loading wrong.
    assert_eq!(
        ShapeTable::of(shapes.list()).err(),
        Some(hex_runtime::gc::ShapeError::TooLarge)
    );
}
