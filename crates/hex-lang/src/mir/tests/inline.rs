//! Tests of inlining and reference forwarding: the bodies the VM back end
//! compiles.

use super::super::{escape::placement, fmt, instance::Instance};
use crate::sema::test_support::{app, item};

/// The inlined body of the function `name` in `src`, as text, and the
/// home of each of its locals that holds a value.
fn inlined(src: &str, name: &str) -> String {
    let (mut db, package) = app(src);
    assert!(db.diagnostics(package).is_empty(), "{src}");
    let def = item(&mut db, package, name);
    let id = db.instances.intern(Instance::plain(def));
    let body = db.inlined_body(id);
    let homes = placement(&mut db, &body);
    let mut text = fmt::body(&mut db, &body);
    for (index, home) in homes.iter().enumerate() {
        text.push_str(&format!("_{index}: {home:?}\n"));
    }
    text
}

// rule: 10.5.7, 10.10.1, 12.7.2, 12.7.4
#[test]
fn small_functions_are_inlined_and_their_references_forwarded() {
    // `get` reads through `&p`, which becomes a read of `p.1`, so `p`
    // never has its address taken and stays in registers.
    let text = inlined(
        "struct P { a: int, b: int } fn get(p: &P): int { p.b } fn f(): int { let p = P { a: 1, b: 2 }; get(&p) }",
        "f",
    );
    assert!(text.contains("_3 = copy _1.1;"), "{text}");
    assert!(!text.contains("call") && !text.contains("= &"), "{text}");
    assert!(text.contains("_1: Register"), "{text}");
    // `len` is a field read in `core`, and `new` is inlined as well.
    let text = inlined("fn f(): int { let v: List(int) = List::new(); v.len() }", "f");
    assert!(!text.contains("call") && !text.contains("= &"), "{text}");
    assert!(
        text.contains(".1;") && !text.contains(": Stack") && !text.contains(": Heap"),
        "{text}"
    );
    // `@swap` is `read` and assignment.
    let text = inlined("fn f(a: &mut int, b: &mut int) { @swap(a, b); }", "f");
    assert!(!text.contains("call") && text.contains("intrinsic Read"), "{text}");
}

#[test]
fn derefs_are_inlined() {
    // `v[1]` calls `List::deref`, a single range check, which is inlined.
    let text = inlined("fn f(v: &List(int)): int { v[1] }", "f");
    assert!(!text.contains("call"), "{text}");
}

#[test]
fn branches_are_inlined() {
    // `h` has two branches and no loop, so its blocks are spliced in, and
    // the rest of `f` runs in the block after them.
    let text = inlined(
        "fn h(x: int): int { if x > 0 { 1 } else { 2 } } fn f(a: int): int { h(a) + h(a + 1) }",
        "f",
    );
    assert!(!text.contains("call"), "{text}");
}

// rule: 12.7.2, 12.7.3
#[test]
fn loops_and_cycles_stay_calls() {
    let text = inlined(
        "fn h(n: int): int { var i = 0; while i < n { i += 1; } i } fn f(): int { h(3) }",
        "f",
    );
    assert!(text.contains("call h("), "{text}");
    let text = inlined(
        "fn f(n: int): int { g(n) } fn g(n: int): int { f(n) } fn k(): int { f(3) }",
        "k",
    );
    assert!(text.contains("call f("), "{text}");
}

// rule: 12.7.2
#[test]
fn bodies_past_the_limit_stay_calls() {
    // Each `+` is a check and an addition, so nine of them are 18 steps,
    // past the limit.
    let text = inlined(
        "fn h(x: int): int { x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 } fn f(): int { h(1) }",
        "f",
    );
    assert!(text.contains("call h("), "{text}");
}

// rule: 11.7.12
#[test]
fn for_loops_over_ranges_and_slices_inline() {
    // `next` of a range's and a slice's iterator has branches but no loop
    // or call, so it is inlined, and the iterator stays in registers.
    let text = inlined("fn f(n: int): int { var s = 0; for i in 0..n { s += i; } s }", "f");
    assert!(!text.contains("call") && text.contains("_4: Register"), "{text}");
    let text = inlined("fn f(v: &List(int)): int { var s = 0; for x in v { s += *x; } s }", "f");
    assert!(!text.contains("call") && text.contains("_4: Register"), "{text}");
}

// rule: 11.7.24
#[test]
fn adapters_inline_under_the_same_rule() {
    // `filter`'s `next` loops until an item passes, so it stays a call for
    // each item, as a loop in any function does.
    let text = inlined(
        "fn f(v: &List(int)): int { var s = 0; for x in v.iter().filter(|x| **x > 1) { s += *x; } s }",
        "f",
    );
    assert!(text.contains("call Filtered"), "{text}");
}

// rule: 12.7.5
#[test]
fn calls_through_values_and_trait_objects_stay_calls() {
    // `one` is as small as a body gets, but a call through a function value
    // or a trait object does not know its callee.
    let text = inlined("fn one(): int { 1 } fn f(): int { let g = one; g() }", "f");
    assert!(text.contains("call"), "{text}");
    let text = inlined(
        "trait T { fn v(s: &Self): int; } struct S {} impl T for S { fn v(s: &Self): int { 1 } }
         fn f(o: &any(T)): int { o.v() }",
        "f",
    );
    assert!(text.contains("call"), "{text}");
}
