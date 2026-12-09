//! Tests of constants: the `const_eval` query and its static data, the
//! errors reported for constants, and constants and opaque terms in types.

use super::super::statics::Target;
use crate::{
    db::Db,
    mir::instance::Instance,
    resolve::PackageId,
    sema::{
        display,
        test_support::{app, item, probe},
    },
};

/// The error messages of `src`.
fn errors(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
}

/// The static data of the constant `name` in `src`, which must compile.
fn computed(src: &str, name: &str) -> (Db, super::super::statics::Static) {
    let (mut db, package) = app(src);
    assert_eq!(errors_of(&mut db, package), Vec::<String>::new(), "{src}");
    let def = item(&mut db, package, name);
    let id = db.instances.intern(Instance::plain(def));
    let value = db.const_eval(id).as_ref().clone().expect("the constant has a value");
    (db, value)
}

fn errors_of(db: &mut Db, package: PackageId) -> Vec<String> {
    db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
}

#[test]
fn constants_become_static_data_with_relocations() {
    let (_, value) = computed("const N: int = 6 * 7;", "N");
    assert_eq!(value.objects().len(), 1);
    assert_eq!(&*value.objects()[0].bytes, &42i64.to_le_bytes());

    // A `&str` points at its bytes; the length needs no relocation.
    let (_, value) = computed("const S: &str = \"hi\";", "S");
    assert_eq!(value.objects().len(), 2);
    assert_eq!(&*value.objects()[1].bytes, b"hi");
    assert_eq!(value.objects()[0].relocations.len(), 1);
    assert_eq!(
        value.objects()[0].relocations[0].target,
        Target::Object { index: 1, offset: 0 }
    );

    // A slice of a `List`'s buffer reaches the buffer, and the buffer the
    // strings in it.
    let (_, value) = computed(
        "fn build(): &[&str] { var v: List(&str) = List::new(); v.push(\"a\"); v.push(\"b\"); v.into_slice() }
         const V: &[&str] = build();",
        "V",
    );
    assert_eq!(value.objects().len(), 4);
    assert_eq!(value.objects()[1].relocations.len(), 2);

    // A function value and a self-referencing structure.
    let (_, value) = computed("fn twice(x: int): int { x * 2 } const F: fn(int): int = twice;", "F");
    assert!(matches!(
        value.objects()[0].relocations[0].target,
        Target::Function { closure: false, .. }
    ));
    let (_, value) = computed(
        "struct Node { v: int, next: ?&Node }
         fn ring(): &Node {
             let a = @alloc(Node { v: 1, next: null });
             let b = @alloc(Node { v: 2, next: null });
             let to_a: &Node = a;
             let to_b: &Node = b;
             b.next = to_a;
             a.next = to_b;
             a
         }
         const R: &Node = ring();",
        "R",
    );
    assert_eq!(value.objects().len(), 3);
    assert_eq!(
        value.objects()[2].relocations[0].target,
        Target::Object { index: 1, offset: 0 }
    );
}

#[test]
fn constants_read_other_constants() {
    let (_, value) = computed(
        "const A: int = 5; const B: [int; 2] = [A, A * 2]; const C: int = B[1] + 1;",
        "C",
    );
    assert_eq!(&*value.objects()[0].bytes, &11i64.to_le_bytes());
    let (_, value) = computed(
        "const S: &str = \"abc\"; const T: &str = S; const N: int = T.len();",
        "N",
    );
    assert_eq!(&*value.objects()[0].bytes, &3i64.to_le_bytes());
}

#[test]
fn failures_are_reported_with_the_constant() {
    assert_eq!(errors("const D: int = 1 / 0;"), ["division by zero at compile time"]);
    assert_eq!(
        errors("const A: int = B + 1; const B: int = A;"),
        ["this constant's value depends on itself"]
    );
    let (mut db, lib) = crate::sema::test_support::library("#[native] fn now(): int; const T: int = now();");
    assert_eq!(
        errors_of(&mut db, lib),
        ["the native `lib::now` is not available at compile time"]
    );
    assert_eq!(
        errors("const P: &mut int = @alloc(1);"),
        ["a constant's value cannot hold a `&mut`, and a `&mut i64` does: constants are never written"]
    );
    // A `List` holds its buffer as a `&mut [T]`.
    assert_eq!(
        errors("const V: List(int) = List::new();"),
        ["a constant's value cannot hold a `&mut`, and a `List(i64)` does: constants are never written"]
    );
    // An error in the code the constant runs is reported once, where it is.
    assert_eq!(errors("fn f(): int { true } const X: int = f();").len(), 1);
}

#[test]
fn constants_size_types() {
    let (mut db, _, tys) = probe(
        "const N: int = 4;
         mod m { pub const W: int = 3; }
         enum E { A = N, B }
         fn probe(a: [u8; N * 2], b: [u8; m::W], c: [u8; N / 3], d: [u8; N << 2]) {}",
    );
    let shown: Vec<String> = tys.iter().map(|&ty| display::show(&mut db, ty)).collect();
    assert_eq!(shown, ["[u8; 8]", "[u8; 3]", "[u8; 1]", "[u8; 16]"]);
    assert_eq!(
        errors("const N: int = 4; enum E { A = N, B = 4 }"),
        ["enum variant value 4 is used more than once"]
    );
    assert_eq!(
        errors("const S: &str = \"x\"; fn f(a: [u8; S]) {}"),
        ["`S` is not a value"]
    );
    // A constant that fails is reported once, with the constant.
    assert_eq!(
        errors("const N: int = 1 / 0; fn f(a: [u8; N]) {}"),
        ["division by zero at compile time"]
    );
}

#[test]
fn opaque_terms_match_by_structure_and_compute_when_known() {
    let src = "fn half<N: int>(a: [int; N]): [int; N / 2] { [a[0]; N / 2] }
               fn probe(): int { let h: [int; 3] = half([7, 1, 2, 3, 4, 5]); h[2] }";
    assert_eq!(errors(src), Vec::<String>::new());
    let (mut db, package) = app(src);
    let def = item(&mut db, package, "probe");
    let id = db.instances.intern(Instance::plain(def));
    let bytes = super::super::Machine::new(&mut db)
        .call(id, Vec::new())
        .expect("it runs");
    assert_eq!(bytes, 7i64.to_le_bytes());
    let (mut db, _, tys) = probe("fn probe<N: int>(a: [u8; N / 2], b: [u8; (N + 1) % 4]) {}");
    let shown: Vec<String> = tys.iter().map(|&ty| display::show(&mut db, ty)).collect();
    assert_eq!(shown, ["[u8; (N / 2)]", "[u8; ((1 + N) % 4)]"]);
}

/// A constant whose body names something that does not exist is not
/// computed where it is used, as a type here: its error is reported once,
/// where it is written.
#[test]
fn a_constant_with_an_unresolved_name_is_not_computed() {
    assert_eq!(
        errors("const C: type = Missing; fn f(c: C): int { 1 } fn g(): int { f(3) }"),
        ["cannot find `Missing` in this scope"]
    );
}

/// A constant whose value failed to parse is not computed where it is
/// used, as an array length here: its error is reported once, by the
/// parser. Found by the fuzzer.
#[test]
fn a_constant_that_failed_to_parse_is_not_computed() {
    assert_eq!(
        errors("const W: int = ;; fn f(): int { let a = [false; W]; 0 }"),
        ["expected expression, found `;`"]
    );
}

#[test]
fn locals_of_finished_calls_make_room_for_later_ones() {
    // Each call's 16 KiB locals are given back when it returns, so
    // 20,000 calls fit in far less than `MEMORY_LIMIT`.
    let (_, value) = computed(
        "struct G { cells: [bool; 16384] }
         fn make(): G { var g = G { cells: [false; 16384] }; g.cells[3] = true; g }
         fn count(): int {
             var n = 0;
             for _ in 0..20000 { let g = make(); if g.cells[3] { n += 1; } }
             n
         }
         const N: int = count();",
        "N",
    );
    assert_eq!(&*value.objects()[0].bytes, &20000i64.to_le_bytes());
}
