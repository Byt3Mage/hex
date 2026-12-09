//! Tests pinning the layout of every kind of type.
//!
//! - `shape`: object shapes, encoded as the runtime's `ShapeTable`.

mod shape;

use super::{ArrayAt, Layout, LayoutKind, OptionalRepr, Scalar, UnionAt};
use crate::{db::Db, sema::test_support::probe};

/// The layouts of `probe`'s parameter types in `src`.
fn layouts(src: &str) -> (Db, Vec<Layout>) {
    let (mut db, _, tys) = probe(src);
    let layouts = tys.iter().map(|&ty| db.layout(ty).as_ref().clone()).collect();
    (db, layouts)
}

/// `(size, align)` of each layout.
fn sizes(layouts: &[Layout]) -> Vec<(u64, u64)> {
    layouts.iter().map(|l| (l.size, l.align)).collect()
}

#[test]
fn primitives_have_their_natural_size() {
    let (_, found) = layouts("fn probe(a: bool, b: char, c: i8, d: u16, e: i32, f: u64, g: f32, h: f64, i: void) {}");
    assert_eq!(
        sizes(&found),
        [(1, 1), (4, 4), (1, 1), (2, 2), (4, 4), (8, 8), (4, 4), (8, 8), (0, 1)]
    );
    assert_eq!(found[0].kind, LayoutKind::Scalar(Scalar::Bool));
    assert_eq!(
        found[2].kind,
        LayoutKind::Scalar(Scalar::Int { bytes: 1, signed: true })
    );
    assert_eq!(found[8].kind, LayoutKind::Zero);
}

#[test]
fn references_are_addresses_and_fat_references_add_a_word() {
    let (_, found) = layouts(
        "trait Show { fn show(s: &Self): int; }
         fn probe(a: &int, b: &[int], c: &str, d: &any(Show), e: fn(int): int, f: *raw int) {}",
    );
    assert_eq!(sizes(&found), [(8, 8), (16, 8), (16, 8), (16, 8), (8, 8), (8, 8)]);
    let pointers: Vec<&[u64]> = found.iter().map(|l| &*l.trace.pointers).collect();
    // Function values and raw pointers keep nothing alive.
    assert_eq!(pointers, [&[0][..], &[0], &[0], &[0], &[], &[]]);
}

#[test]
fn structs_keep_declaration_order_with_padding() {
    let (_, found) = layouts(
        "struct S { a: u8, b: i64, c: u16 }
         struct R { x: u8, r: &int, y: u32 }
         fn probe(s: S, r: R, t: struct { bool, f32 }, e: struct {}) {}",
    );
    assert_eq!(sizes(&found), [(24, 8), (24, 8), (8, 4), (0, 1)]);
    assert_eq!(found[0].kind, LayoutKind::Fields(Box::new([0, 8, 16])));
    assert_eq!(&*found[1].trace.pointers, [8]);
    assert_eq!(found[2].kind, LayoutKind::Fields(Box::new([0, 4])));
    assert_eq!(found[3].kind, LayoutKind::Zero);
}

#[test]
fn arrays_repeat_their_element() {
    let (mut db, found) = layouts("fn probe(a: [u16; 3], b: [&int; 2], c: [int; 0]) {}");
    assert_eq!(sizes(&found), [(6, 2), (16, 8), (0, 8)]);
    let u16_ty = db.types.prim(crate::sema::ty::Prim::U16);
    assert_eq!(found[0].kind, LayoutKind::Array { elem: u16_ty, stride: 2, count: 3 });
    assert!(found[0].trace.is_empty());
    // An array of references is traced as one array of its element, not
    // as one pointer per element.
    let LayoutKind::Array { elem: ref_ty, .. } = found[1].kind else {
        panic!("an array lays out as one")
    };
    assert!(found[1].trace.pointers.is_empty());
    assert_eq!(
        *found[1].trace.arrays,
        [ArrayAt { offset: 0, count: 2, stride: 8, elem: ref_ty }]
    );
}

#[test]
fn a_huge_array_of_references_has_a_small_trace() {
    // Once a trace listed every pointer: this took more than 4 GB.
    let (_, found) = layouts("struct S { n: int, a: [&int; 1000000000] } fn probe(s: S, t: [S; 1000]) {}");
    assert_eq!(found[0].trace.arrays.len(), 1);
    assert_eq!(
        (found[0].trace.arrays[0].offset, found[0].trace.arrays[0].count),
        (8, 1000000000)
    );
    assert_eq!(found[1].trace.arrays.len(), 1);
}

#[test]
fn unions_put_a_u32_tag_before_the_payload() {
    let (mut db, found) = layouts(
        "union U { a: u8, b: i64, none }
         union Small { a: u8, b: bool }
         struct Holder { x: u8, u: U }
         fn probe(u: U, s: Small, h: Holder) {}",
    );
    assert_eq!(sizes(&found), [(16, 8), (8, 4), (24, 8)]);
    let [u8_ty, i64_ty, void] = [
        crate::sema::ty::Prim::U8,
        crate::sema::ty::Prim::I64,
        crate::sema::ty::Prim::Void,
    ]
    .map(|p| db.types.prim(p));
    let at = UnionAt {
        tag: 0,
        payload: 8,
        variants: Box::new([u8_ty, i64_ty, void]),
    };
    assert_eq!(found[0].kind, LayoutKind::Union(at.clone()));
    // A union inside a struct is listed at its offset there.
    assert_eq!(&*found[2].trace.unions, [UnionAt { tag: 8, payload: 16, ..at }]);
}

#[test]
fn optionals_use_the_null_address_or_a_tag() {
    let (mut db, found) = layouts("fn probe(a: ?&int, b: ?&[u8], c: ?i32, d: ?u8, e: ?List(int)) {}");
    assert_eq!(sizes(&found), [(8, 8), (16, 8), (8, 4), (8, 4), (32, 8)]);
    assert_eq!(found[0].kind, LayoutKind::Optional(OptionalRepr::Null));
    assert_eq!(&*found[0].trace.pointers, [0]);
    let [void, i32_ty] = [crate::sema::ty::Prim::Void, crate::sema::ty::Prim::I32].map(|p| db.types.prim(p));
    let at = UnionAt {
        tag: 0,
        payload: 4,
        variants: Box::new([void, i32_ty]),
    };
    assert_eq!(found[2].kind, LayoutKind::Optional(OptionalRepr::Tagged(at)));
    // A `List` may have no buffer, so its optional needs a tag.
    assert!(matches!(
        found[4].kind,
        LayoutKind::Optional(OptionalRepr::Tagged(UnionAt { payload: 8, .. }))
    ));
}

#[test]
fn vecs_strings_and_enums() {
    let (_, found) = layouts(
        "enum(u8) Small { A, B }
         enum Wide { A, B }
         fn probe(v: List(int), s: String, a: Small, b: Wide) {}",
    );
    assert_eq!(sizes(&found[..2]), [(24, 8), (24, 8)]);
    // `{ buf: &mut [T], len: int }`.
    assert_eq!(found[0].kind, LayoutKind::Fields(Box::new([0, 16])));
    assert_eq!(&*found[0].trace.pointers, [0]);
    // An enum is its backing type: `u8` when written, `int` otherwise.
    assert_eq!((found[2].size, found[3].size), (1, 8));
}
