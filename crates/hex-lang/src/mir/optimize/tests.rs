//! Tests of the optimizer: what folds and what is kept. Whether optimized
//! bodies still compute what the interpreter does is checked by the
//! conformance suite and the fuzzer, which run every program both ways.

use crate::{
    mir::{fmt, instance::Instance},
    sema::test_support::{app, item},
};

/// The optimized body of the function `name` in `src`, as text.
fn optimized(src: &str, name: &str) -> String {
    let (mut db, package) = app(src);
    assert!(db.diagnostics(package).is_empty(), "{src}");
    let def = item(&mut db, package, name);
    let id = db.instances.intern(Instance::plain(def));
    let body = db.inlined_body(id);
    fmt::body(&mut db, &body)
}

#[test]
fn constants_fold_and_checks_their_ranges_prove_go() {
    // `row` is below `HEIGHT` and `col` below `WIDTH` in size, so the
    // index arithmetic cannot overflow; the sums with unknown `x` and `y`
    // keep their checks. The array's length is its type's.
    let text = optimized(
        "const WIDTH: int = 64; const HEIGHT: int = 32;
         struct Grid { cells: [bool; WIDTH * HEIGHT] }
         fn alive(g: &Grid, x: int, y: int): bool {
             let col = (x + WIDTH) % WIDTH;
             let row = (y + HEIGHT) % HEIGHT;
             g.cells[(row * WIDTH) + col]
         }",
        "alive",
    );
    assert!(
        !text.contains("const WIDTH") && !text.contains("const HEIGHT"),
        "{text}"
    );
    assert!(!text.contains("overflows Mul") && !text.contains("len "), "{text}");
    assert_eq!(text.matches("overflows Add").count(), 2, "{text}");
    assert_eq!(text.matches("check").count(), 3, "{text}");
}

#[test]
fn branches_on_constants_become_jumps() {
    let text = optimized(
        "const DEBUG: bool = false; fn f(x: int): int { if DEBUG { x * 2 } else { x } }",
        "f",
    );
    assert!(!text.contains("if ") && !text.contains("Mul"), "{text}");
}

#[test]
fn what_traps_stays() {
    // A constant that overflows keeps its check, which always traps.
    let text = optimized("fn f(): int { let a = 9223372036854775807; a + 1 }", "f");
    assert!(text.contains("check"), "{text}");
    // A division by a zero nothing reads still traps.
    let text = optimized("fn f(x: int): int { let d = 0; let q = x / d; 1 }", "f");
    assert!(text.contains("Div"), "{text}");
    // A division by a nonzero constant nothing reads goes.
    let text = optimized("fn f(x: int): int { let q = x / 3; 1 }", "f");
    assert!(!text.contains("Div"), "{text}");
}
