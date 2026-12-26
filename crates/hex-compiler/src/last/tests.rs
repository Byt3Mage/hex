//! Each program here has a mistake that the checks before this one find. The tests keep
//! what those find to themselves, as if they had missed it, and see that the last check
//! stops the program.

use hex_syntax::list::List;

use crate::{
    bodies::{tests::file, tree::FnRef},
    mir::instance::{Code, Target},
    resolve::DefKind,
};

const HELPERS: &str = "
struct Pair { a: String, b: String, n: i32 }
union Many { pair: Pair, text: String, number: i32 }
fn make(): String { String::new() }
fn test(): bool { true }
fn see(s: &String) {}
fn keep(s: String) {}
fn two(a: String, b: String) {}
fn run<F: type(fn())>(f: F) { f(); }
";

/// What the last check finds in the functions of `text` and in all that they run.
fn found(text: &str, is_unchecked: bool) -> Vec<String> {
    let mut p = file(&format!("{text}{HELPERS}"));
    p.db.is_unchecked = is_unchecked;
    let mut waiting: Vec<Code> = Vec::new();
    for &def in &p.db.package_items(p.app).defs.clone() {
        if (p.db.def(def).kind == DefKind::Fn) && p.db.member_args(def).is_empty() {
            waiting.push(Code::Fn(FnRef { def, args: List::EMPTY }));
        }
    }
    let mut found = Vec::new();
    let mut next = 0;
    while let Some(&code) = waiting.get(next) {
        next += 1;
        let Some(instance) = p.db.instance(code) else { continue };
        let own = super::check(&mut p.db, &instance);
        found.extend(own.into_iter().map(|own| own.what));
        for &target in instance.targets() {
            if let Target::Code(code) = target
                && !waiting.contains(&code)
            {
                waiting.push(code);
            }
        }
    }
    found.dedup();
    found
}

/// Each text is stopped by the checks, and by the last one with this among what it finds.
#[track_caller]
fn each(cases: &[(&str, &str)]) {
    let mut wrong = String::new();
    for &(text, expected) in cases {
        let mut p = file(&format!("{text}{HELPERS}"));
        let app = p.app;
        let before = p.errors(app);
        let last = found(text, true);
        if before.is_empty() || !last.iter().any(|own| own.contains(expected)) {
            wrong.push_str(&format!("{text}\n    before: {before:?}\n    last: {last:?}\n"));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

const NOTHING: &str = "a place is used that holds no value";

#[test]
fn every_place_that_is_used_holds_a_value() {
    each(&[
        ("fn f(s: String) { keep(s); keep(s); }", NOTHING),
        ("fn f(s: String) { two(s, s); }", NOTHING),
        ("fn f(s: String) { if test() { keep(s); } see(&s); }", NOTHING),
        ("fn f(s: String) { loop { keep(s); } }", NOTHING),
        ("fn f() { n: i32; m := n; }", NOTHING),
        ("fn f(): i32 { n: i32; if test() { n = 1; } n }", NOTHING),
        ("fn f(p: Pair) { keep(p.a); q := p; }", NOTHING),
        ("fn f(p: Pair) { keep(p.a); see(&p.b); see(&p.a); }", NOTHING),
        ("fn f(p: *own Pair) { keep(p.a); q := p; }", NOTHING),
        (
            "fn f(m: Many) { match m { .{ text: s } => keep(s), _ => {} } q := m; }",
            NOTHING,
        ),
        ("fn f(xs: [String; 3]) { [a, ..] := xs; q := xs; }", NOTHING),
        ("fn f(s: String) { run(move || see(&s)); see(&s); }", NOTHING),
        (
            "fn f() { r: &mut i32; *r = 1; }",
            "reached through one that holds no value",
        ),
        ("fn f(xs: &[i32]) { i: usize; x := xs[i]; }", "an index has no value"),
    ]);
}

#[test]
fn only_what_is_copy_is_copied() {
    each(&[
        (
            "struct S { x: *own i32 } impl Copy for S {} fn f(s: S) { a := s; b := s; }",
            "a `S` is copied",
        ),
        (
            "struct S { x: i32 } impl Copy for S {} impl Drop for S { fn drop(s: &mut S) {} } fn f(s: S) { a := s; b := s; }",
            "a `S` is copied",
        ),
        (
            "fn twice<T: type(Copy)>(x: T) { a := x; b := x; } fn f(s: *own i32) { twice(s); }",
            "a `*own i32` is copied",
        ),
        ("fn f() { xs := [make() ** 2]; }", "a `String` is copied"),
    ]);
}

#[test]
fn everything_meets_its_bounds() {
    each(&[
        (
            "fn ask<T: type(Sync)>(x: T) {} struct S { p: *i32 } fn f(s: S) { ask(s); }",
            "`S` is not `Sync`",
        ),
        (
            "fn ask<T: type(Sync)>(x: T) {} struct A { b: ?*own B, p: *i32 } struct B { a: ?*own A } \
             fn f(b: B) { ask(b); }",
            "`B` is not `Sync`",
        ),
        (
            "fn ask<T: type(Sync)>(x: &T) {} struct A { b: ?*own B, p: *i32 } struct B { a: ?*own A } \
             fn f(a: &A, b: &B) { ask(a); ask(b); }",
            "`B` is not `Sync`",
        ),
        (
            "fn ask<T: type(Send)>(x: T) {} fn f(s: &core::cell::UnsafeCell(i32)) { ask(s); }",
            "is not `Send`",
        ),
        (
            "trait K { const F: fn(&Self): Self; } struct W(T: type) { t: T } \
             impl<T: type(Copy)> W(T) { const F: fn(&T): T = |x| *x; } fn f(a: *own i32): *own i32 { W(*own i32)::F(&a) }",
            "`*own i32` is not `Copy`",
        ),
        (
            "trait Has { const N: i32; } impl Has for i32 { const N: i32 = 5; } fn ask<T: type(Has(N = 3))>(x: T) {} \
             fn f() { ask(1i32); }",
            "`i32` is not `Has(N = 3)`",
        ),
        (
            "fn eat(x: *own i32) {} fn make_one(comptime N: i32): some(Copy) { x := @alloc(1); move || { comptime if N == 0 { y := &x; } } } \
             fn ask<T: type(Copy)>(x: T) { a := x; b := x; } fn f() { ask(make_one(0)); }",
            "is not `Copy`",
        ),
        (
            "fn f(p: &*i32): &any(Sync) { p }",
            "`*i32` is not `Sync`, and becomes a `any(Sync)`",
        ),
        (
            "struct S { p: *i32 } static ONE: S = S { p: @bitcast(*i32, 8usize) }; fn f() { x := &ONE; }",
            "the static `app::ONE`, which is not `Sync`",
        ),
        ("fn f(): u64 { @bitcast(u64, 1u8) }", "another size"),
        (
            "const N: u64 = @bitcast(u64, 1u8); fn f(): u64 { N }",
            "another size, in",
        ),
    ]);
}

#[test]
fn what_is_right_is_left_alone() {
    let texts = [
        "fn f(p: Pair) { keep(p.a); mut q := p.b; keep(q); q = make(); see(&q); }",
        "fn f(mut p: *own Pair) { keep(p.a); p.a = make(); q := p; }",
        "fn f(mut p: Pair) { loop { keep(p.a); p.a = make(); if test() { break; } } see(&p.a); }",
        "fn f(p: &mut Pair) { p.a = make(); *p = Pair { a: make(), b: make(), n: 1 }; }",
        "fn f(xs: [String; 4]) { [a, .., d] := xs; keep(d); }",
        "fn f(m: Many) { match m { .{ pair: p } => keep(p.a), .{ text } => keep(text), .{ number: n } => {} } }",
        "fn f(xs: &mut [String], i: usize) { xs[i] = make(); }",
        "extern \"C\" { static P: *i32; } fn f() { unsafe { x := P; } }",
        "fn f() { s: String; if test() { s = make(); } else { s = make(); } keep(s); }",
    ];
    for text in texts {
        let mut p = file(&format!("{text}{HELPERS}"));
        let app = p.app;
        assert_eq!(p.errors(app), Vec::<String>::new(), "{text}");
        assert_eq!(found(text, false), Vec::<String>::new(), "{text}");
    }
}
