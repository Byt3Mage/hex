//! Tests of borrows. A test names the rules it covers in a `// rule: <id>`
//! comment, after the language definition.

use crate::{
    bodies::tests::file,
    diagnostics::{Diagnostic, DiagnosticKind},
    mir::lower::tests::check_all,
};

/// What the tests use.
const HELPERS: &str = "
struct Pair { a: String, b: String, n: i32 }
struct Holds('o) { r: &'o i32 }
struct Loud('o) { r: &'o i32 }
impl<'o> Drop for Loud('o) { fn drop(l: &mut Self) {} }
struct Node { n: i32, next: ?*own Node }
fn make(): String { String::new() }
fn test(): bool { true }
fn see(s: &String) {}
fn look(n: &i32) {}
fn add(n: &mut i32) {}
fn keep_mut(s: &mut String) {}
";

/// Each text has the errors given beside it, as `message (source text)`. The
/// text starts on line 1.
#[track_caller]
fn each(cases: &[(&str, &[&str])]) {
    let mut wrong = String::new();
    for (text, errors) in cases {
        let mut p = file(&format!("{text}{HELPERS}"));
        let app = p.app;
        let found = p.errors(app);
        if errors.is_empty() {
            check_all(&mut p, app);
        }
        if found != *errors {
            wrong.push_str(&format!("{text}\n    {}\n", found.join("\n    ")));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

// rule: 10.11.4, 10.11.6
#[test]
fn a_loan_lasts_while_it_may_be_used() {
    each(&[
        ("fn f(n: i32) { mut n := n; r := &n; n = 2; }", &[]),
        (
            "fn f(n: i32) { mut n := n; r := &n; n = 2; look(r); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f(n: i32) { mut n := n; r := &mut n; m := n; *r = 1; }",
            &["`n` is read here, while the `&mut` borrow of `n` on line 1 is still used on line 1 (n)"],
        ),
        ("fn f(n: i32) { mut n := n; r := &mut n; *r = 1; m := n; }", &[]),
        ("fn f(n: i32) { mut n := n; a := &n; b := &n; look(a); look(b); }", &[]),
        (
            "fn f(n: i32) { mut n := n; a := &mut n; b := &mut n; *a = 1; }",
            &["`n` is borrowed `&mut` here, while the `&mut` borrow of `n` on line 1 is still used on line 1 (&mut n)"],
        ),
        (
            "fn f(s: String) { r := &s; t := s; see(r); }",
            &["`s` is moved here, while the borrow of `s` on line 1 is still used on line 1 (s)"],
        ),
        ("fn f(s: String) { r := &s; see(r); t := s; }", &[]),
        (
            "fn f() { r: &i32; { n := 1; r = &n; } look(r); }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f(n: i32) { mut n := n; r := &n; if test() { look(r); } else { n = 2; } }",
            &[],
        ),
        (
            "fn f(n: i32) { mut n := n; r := &n; loop { n = 2; look(r); } }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f(a: i32, b: i32) { mut a := a; mut r := &a; r = &b; a = 2; look(r); }",
            &[],
        ),
        (
            "fn f(b: *own i32) { r := &*b; discard(b); look(r); }",
            &["`b` is moved here, while the borrow of `*b` on line 1 is still used on line 1 (discard(b))"],
        ),
    ]);
}

// rule: 10.11.5
#[test]
fn fields_are_apart() {
    each(&[
        (
            "fn f(p: Pair) { mut p := p; a := &mut p.a; b := &mut p.b; keep_mut(a); keep_mut(b); }",
            &[],
        ),
        (
            "fn f(p: Pair) { mut p := p; a := &mut p.a; b := &p; keep_mut(a); }",
            &["`p` is borrowed here, while the `&mut` borrow of `p.a` on line 1 is still used on line 1 (&p)"],
        ),
        (
            "fn f(p: &mut Pair) { a := &mut p.a; b := &mut p.b; keep_mut(a); keep_mut(b); }",
            &[],
        ),
        (
            "fn f(xs: [i32; 3]) { mut xs := xs; a := &mut xs[0]; b := &mut xs[1]; *a = 1; *b = 1; }",
            &[],
        ),
        (
            "fn f(xs: [i32; 3], i: usize) { mut xs := xs; a := &mut xs[0]; b := &mut xs[i]; *a = 1; }",
            &[
                "`xs[i]` is borrowed `&mut` here, while the `&mut` borrow of `xs[0]` on line 1 is still used on line 1 (&mut xs[i])",
            ],
        ),
        (
            "fn f(xs: &mut [i32]) { if [a, .., b] := xs { *a = 1; *b = 2; *a = 3; } }",
            &[],
        ),
        (
            "fn f(xs: &mut [i32]) { if [a, ..] := &mut *xs { if [.., b] := &mut *xs { *b = 1; } *a = 1; } }",
            &[
                "`*xs` is borrowed `&mut` here, while the `&mut` borrow of `*xs` on line 1 is still used on line 1 (&mut *xs)",
            ],
        ),
        (
            "fn f(xs: &mut [i32]) { if [a, ..more] := xs { more[0] = 1; *a = 2; } }",
            &[],
        ),
        (
            "fn f(p: *own Pair) { mut p := p; a := &mut p.a; b := &p.b; keep_mut(a); see(b); }",
            &[],
        ),
        (
            "fn f(xs: &[i32]) { mut i: usize = 0; r := &mut i; x := xs[i]; *r = 1; }",
            &["`i` is read here, while the `&mut` borrow of `i` on line 1 is still used on line 1 (xs[i])"],
        ),
    ]);
}

// rule: 10.8.5, 10.11.7, 10.11.10
#[test]
fn results_borrow_what_the_signature_says() {
    each(&[
        (
            "fn first(s: &String): &String { s }\nfn f(s: String) { r := first(&s); t := s; see(r); }",
            &["`s` is moved here, while the borrow of `s` on line 2 is still used on line 2 (s)"],
        ),
        (
            "fn f(): &i32 { n := 1; &n }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "fn f(n: i32): &i32 { &n }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "fn f(a: &String, b: &String): &'a String { b }",
            &["what `'b` borrows goes to `'a` here, and nothing states that `'b: 'a` (})"],
        ),
        ("fn f(a: &String, b: &String): &'a String { a }", &[]),
        (
            "fn f<'o>(a: &'o String, b: &'o String): &'o String { if test() { a } else { b } }",
            &[],
        ),
        (
            "fn f(a: &String): &'static String { a }",
            &["what `'a` borrows must last for the whole program here, and nothing states that it does (})"],
        ),
        ("fn f(): &'static i32 { &1 }", &[]),
        ("fn f(w: &mut Pair): &mut 'w.a String { &mut w.a }", &[]),
        (
            "fn f(w: &mut Pair): &mut 'w.a String { &mut w.b }",
            &["what `'w` borrows goes to `'w.a` here, and nothing states that `'w: 'w.a` (})"],
        ),
        (
            "fn get(w: &mut Pair): &mut 'w.a String { &mut w.a }\nfn f(p: Pair) { mut p := p; a := get(&mut p); see(&p.b); keep_mut(a); }",
            &[],
        ),
        (
            "fn get(w: &mut Pair): &mut 'w.a String { &mut w.a }\nfn f(p: Pair) { mut p := p; a := get(&mut p); see(&p.a); keep_mut(a); }",
            &["`p.a` is borrowed here, while the `&mut` borrow of `p.a` on line 2 is still used on line 2 (&p.a)"],
        ),
        (
            "fn only(w: &mut Pair::{a}) {}\nfn f(p: Pair) { mut p := p; b := &p.b; only(&mut p); see(b); }",
            &[],
        ),
        (
            "fn only(w: &mut Pair::{a}) {}\nfn f(p: Pair) { mut p := p; a := &p.a; only(&mut p); see(a); }",
            &[
                "`p.a` is borrowed `&mut` here, while the borrow of `p.a` on line 2 is still used on line 2 (only(&mut p))",
            ],
        ),
        ("fn put<'o>(v: &mut List(&'o i32), x: &'o i32) { v.push(x); }", &[]),
        (
            "fn put(v: &mut List(&i32), x: &i32) { v.push(x); }",
            &["what `'x` borrows goes to `'v` here, and nothing states that `'x: 'v` (v)"],
        ),
    ]);
}

// rule: 10.10.2, 10.11.3
#[test]
fn loans_go_into_what_holds_them() {
    each(&[
        (
            "fn f() { mut v: List(&i32) = List::new(); { n := 1; v.push(&n); } v.len(); }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f() { mut v: List(&i32) = List::new(); { n := 1; v.push(&n); } }",
            &[],
        ),
        (
            "fn f() { mut v: List(&i32) = List::new(); r := &mut v; { n := 1; r.push(&n); } v.len(); }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f() { mut n := 1; mut v: List(&i32) = List::new(); v.push(&n); n = 2; v.len(); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f() { mut n := 1; o: ?&i32 = &n; n = 2; if r! := o { look(r); } }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f() { mut n := 1; p := .{ &n, 2 }; n = 2; look(p.0); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f(n: i32) { mut n := n; s: Holds = .{ r: &n }; n = 2; look(s.r); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
    ]);
}

// rule: 10.11.6, 10.11.9
#[test]
fn a_reborrow_ends_before_what_it_is_from() {
    each(&[
        (
            "fn f(p: &mut i32) { r := &mut *p; *p = 1; *r = 2; }",
            &["`*p` is assigned here, while the `&mut` borrow of `*p` on line 1 is still used on line 1 (1)"],
        ),
        ("fn f(p: &mut i32) { r := &mut *p; *r = 2; *p = 1; }", &[]),
        ("fn f(p: &mut i32) { add(p); add(p); }", &[]),
        (
            "fn f(n: &mut Node) { mut cur := n; loop { if next! := &mut cur.next { cur = &mut **next; } else { break; } } cur.n = 1; }",
            &[],
        ),
        (
            "fn f(n: &Node): &Node { mut cur := n; while next! := &cur.next { cur = &**next; } cur }",
            &[],
        ),
        ("fn f(p: &mut Pair): &mut String { q := p; &mut q.a }", &[]),
    ]);
}

// rule: 10.11.11
#[test]
fn problem_case_three() {
    each(&[(
        "fn get(m: &mut List(i32)): ?&i32 { .none }\nfn f(m: &mut List(i32)): &'m i32 { if v! := get(m) { return v; } m.push(1); (get(m) catch @panic(\"no value\")) }",
        &[],
    )]);
}

// rule: 9.1.5, 10.11.8
#[test]
fn calls_borrow_last() {
    each(&[
        ("fn f() { mut v: List(usize) = List::new(); v.push(v.len()); }", &[]),
        (
            "fn two_of(a: &mut List(i32), b: &List(i32)) {}\nfn f(v: List(i32)) { mut v := v; two_of(&mut v, &v); }",
            &["`v` is borrowed here, while the `&mut` borrow of `v` on line 2 is still used on line 2 (&v)"],
        ),
    ]);
}

// rule: 10.14.3, 10.14.8
#[test]
fn closures_borrow_what_they_capture() {
    each(&[
        (
            "fn f() { mut n := 1; g := || n; n = 2; g(); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        ("fn f() { mut n := 1; g := || n; g(); n = 2; }", &[]),
        (
            "fn f() { mut n := 1; mut g := || { n += 1; }; g(); m := n; g(); }",
            &["`n` is read here, while the `&mut` borrow of `n` on line 1 is still used on line 1 (n)"],
        ),
        ("fn f() { mut n := 1; g := move || n; n = 2; g(); }", &[]),
        ("fn f() { s := make(); g := |x: &String| see(x); g(&s); t := s; }", &[]),
        ("fn f() { g := |x: &i32| *x; mut n := 1; g(&n); n = 2; g(&n); }", &[]),
        (
            "fn f() { g := |x: &i32| x; mut n := 1; r := g(&n); n = 2; look(r); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f() { mut v: List(&i32) = List::new(); { n := 1; mut g := |x: &i32| v.push(x); g(&n); } v.len(); }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f() { mut buf := make(); mut next := || &mut buf; a := next(); b := next(); keep_mut(a); }",
            &[
                "`next` is borrowed `&mut` here, while the `&mut` borrow of `next` on line 1 is still used on line 1 (next())",
            ],
        ),
        (
            "fn f() { mut buf := make(); mut next := || &mut buf; a := next(); keep_mut(a); b := next(); }",
            &[],
        ),
        ("fn call(g: fn(&i32): &i32) {}\nfn f(n: i32) { call(|x| x); }", &[]),
        (
            "fn call<F: type(fn(x: &i32): &'x i32)>(g: F) {}\nfn f(n: i32) { call(|x| &n); }",
            &[
                "what this gives borrows `n`, where a function has to give what is right for every call of it (call(|x| &n))",
            ],
        ),
        (
            "fn call<F: type(mut fn(&i32))>(g: F) {}\nfn f() { mut v: List(&i32) = List::new(); call(|x| v.push(x)); }",
            &["this keeps what it is called with, which lasts only as long as the call (call(|x| v.push(x)))"],
        ),
        ("fn f(n: i32): some(fn(): i32) { move || n }", &[]),
        ("fn f(n: &i32): some(fn(): i32, 'n) { move || *n }", &[]),
    ]);
}

// rule: 10.13.6, 10.9.6
#[test]
fn trait_objects_and_iterators_keep_their_borrows() {
    each(&[
        (
            "fn f() { mut v: List(i32) = List::new(); it := v.iter(); v.push(1); for x in it { look(x); } }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 1 is still used on line 1 (v)"],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); for x in v.iter() { v.push(*x); } }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 1 is still used on line 1 (v)"],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); it := v.iter().map(|x| *x); v.push(1); for x in it {} }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 1 is still used on line 1 (v)"],
        ),
        (
            "fn f() { mut n := 1; d: &any(fn(): i32) = &|| n; n = 2; d(); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn evens(v: &List(i32)): some(Iterator(Item = &'v i32), 'v) { v.iter() }\nfn f() { mut v: List(i32) = List::new(); it := evens(&v); v.push(1); for x in it {} }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 2 is still used on line 2 (v)"],
        ),
        (
            "fn stay<T: type('static)>(x: T) {}\nfn f(n: i32) { stay(&n); }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "fn stay<T: type('static)>(x: T) {}\nfn f<T>(x: T) { stay(x); }",
            &["what `T` borrows must last for the whole program here, and nothing states that it does (stay(x))"],
        ),
        (
            "fn stay<T: type('static)>(x: T) {}\nfn f<T: type('static)>(x: T) { stay(x); }",
            &[],
        ),
    ]);
}

// rule: 10.11.18, 10.16.2, 10.16.3
#[test]
fn drops_use_what_they_may_look_at() {
    each(&[
        ("fn f() { mut v: List(&i32) = List::new(); n := 1; v.push(&n); }", &[]),
        (
            "fn f() { mut l: Loud; n := 1; l = Loud { r: &n }; }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        ("fn f() { n := 1; l := Loud { r: &n }; }", &[]),
        (
            "fn f() { mut v: List(Loud) = List::new(); n := 1; v.push(Loud { r: &n }); }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f() { mut n := 1; l := Loud { r: &n }; n = 2; }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
    ]);
}

// rule: 10.11.12
#[test]
fn guards_change_nothing() {
    each(&[
        (
            "fn f(o: ?i32) { mut o := o; match o { x! if { o = .none; true } => {} _ => {} } }",
            &["`o` is assigned here, while the borrow of `o` on line 1 is still used on line 1 (.none)"],
        ),
        (
            "fn f(o: ?i32) { mut o := o; match o { x! if x > 1 => {} _ => {} } }",
            &[],
        ),
    ]);
}

// rule: 10.8.5, 10.9.1, 10.9.5, 10.9.6, 10.13.3
#[test]
fn what_flows_between_origins_is_stated() {
    each(&[
        ("fn f(n: &i32): some(fn(): i32) { move || *n }", &[]),
        (
            "fn f(n: &i32): some(fn(): i32, 'n) { move || *n }\nfn g(n: i32) { mut n := n; c := f(&n); n = 2; c(); }",
            &["`n` is assigned here, while the borrow of `n` on line 2 is still used on line 2 (2)"],
        ),
        (
            "fn f<T: type(Clone)>(n: &T): some(fn(): T, 'n) { move || n.clone() }",
            &[],
        ),
        (
            "fn f(): some(fn(): i32) { n := 1; || n }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (|| n)"],
        ),
        (
            "fn f(r: &mut &i32) { n := 1; *r = &n; }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f(r: &mut &i32, x: &i32) { *r = x; }",
            &["what `'x` borrows goes to `'r` here, and nothing states that `'x: 'r` (*r = x)"],
        ),
        ("fn f<'o>(r: &mut &'o i32, x: &'o i32) { *r = x; }", &[]),
        ("fn f(a: &mut &mut i32) { b := &mut **a; *b = 1; **a = 2; }", &[]),
        ("fn f(a: &'static i32): &i32 { a }", &[]),
        (
            "fn f(o: ?String) { mut o := o; if s! := &mut o { o = .none; keep_mut(s); } }",
            &["`o` is dropped here, while the `&mut` borrow of `o` on line 1 is still used on line 1 (o = .none)"],
        ),
        (
            "fn f(o: ?String) { mut o := o; if s! := &mut o { keep_mut(s); } o = .none; }",
            &[],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); mut it := v.iter(); while x! := it.next() { look(x); } v.push(1); }",
            &[],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); defer v.push(1); look(&v[0]); }",
            &[],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); r := &v[0]; v[0] = 2; look(r); }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 1 is still used on line 1 (v)"],
        ),
        (
            "fn f(n: i32) { mut n := n; p: *mut i32 = &mut n; n = 2; unsafe { *p = 3; } }",
            &[],
        ),
        ("fn weird(a: &'static &'b i32, b: &i32): &'static i32 { *a }", &[]),
        ("fn bad(x: &&'b i32, b: &i32): &'x i32 { *x }", &[]),
        ("fn bad(x: &&'b i32, b: &i32): &'b i32 { *x }", &[]),
        (
            "struct It('o) { r: &'o i32 }\nimpl<'o> Iterator for It('o) { const Item: type = &'o i32; fn next(it: &mut Self): ?Self::Item { it.r } }\nfn f() { mut n := 1; mut it := It { r: &n }; x := it.next() catch @panic(\"no value\"); y := it.next() catch @panic(\"no value\"); look(x); look(y); }",
            &[],
        ),
        (
            "struct It('o) { r: &'o i32 }\nimpl<'o> Iterator for It('o) { const Item: type = &'o i32; fn next(it: &mut Self): ?Self::Item { it.r } }\nfn f() { mut n := 1; mut it := It { r: &n }; x := it.next() catch @panic(\"no value\"); n = 2; look(x); }",
            &["`n` is assigned here, while the borrow of `n` on line 3 is still used on line 3 (2)"],
        ),
        (
            "struct It('o) { r: &mut 'o i32 }\nimpl<'o> It('o) { fn get(it: &mut Self): &mut 'o i32 { &mut *it.r } }",
            &["what `'it` borrows goes to `'o` here, and nothing states that `'it: 'o` (})"],
        ),
        (
            "struct It('o) { r: &'o i32 }\nimpl<'o> It('o) { fn get(it: &mut Self): &'o i32 { &*it.r } }",
            &[],
        ),
        (
            "trait Res { fn go(x: &Self) {} }\nstruct Rs(T: type) { t: T }\nimpl<T: type('static)> Res for Rs(T) {}\nfn need<T: type(Res)>(x: &T) {}\nfn f(n: i32) { need(&Rs { t: &n }); }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "trait Res { fn go(x: &Self) {} }\nstruct Rs(T: type) { t: T }\nimpl<T: type('static)> Res for Rs(T) {}\nfn f(n: i32) { Rs { t: &n }.go(); }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "struct Two(T: type) { a: T, b: T }\nimpl<T> Two(T) { fn sw(t: &mut Self) {} fn first(t: Self): T { t.a } }\nfn f() { mut n := 1; m := 2; t := Two { a: &m, b: &n }; r := t.first(); n = 2; look(r); }",
            &["`n` is assigned here, while the borrow of `n` on line 3 is still used on line 3 (2)"],
        ),
        (
            "fn swap<T>(a: &mut T, b: &mut T) {}\nfn f() { mut a := &1; { n := 1; mut b := &n; swap(&mut a, &mut b); } look(a); }",
            &["`n` does not live long enough: it ends on line 2, and this borrow of it is used on line 2 (&n)"],
        ),
        ("fn f(xs: &mut [i32]): &mut i32 { &mut xs[0] }", &[]),
        (
            "fn f(p: *own Pair): &String { &p.a }",
            &["`p.a` does not live long enough: this borrow of it goes to what lasts longer (&p.a)"],
        ),
        ("fn f() { r: &String = &make(); see(r); }", &[]),
        ("fn f() { r := &make(); see(r); }", &[]),
        (
            "fn id(s: &String): &String { s }\nfn f() { r := id(&make()); see(r); }",
            &[
                "this borrows a value that has no name, and is used after that value ends; give it a name first (&make())",
            ],
        ),
        ("fn f<T>(x: &T): &T { x }", &[]),
        (
            "trait Show { fn show(x: &Self); }\nfn f<T: type(Show)>(x: T): *own any(Show, 'static) { alloc(x) }",
            &["what `T` borrows must last for the whole program here, and nothing states that it does (})"],
        ),
        (
            "trait Show { fn show(x: &Self); }\nfn f<T: type(Show, 'static)>(x: T): *own any(Show, 'static) { alloc(x) }",
            &[],
        ),
        (
            "fn f(w: &mut Pair): struct { &mut 'w.a String, &mut 'w.b String } { .{ &mut w.a, &mut w.b } }",
            &[],
        ),
        (
            "fn pick<'o>(w: &mut Pair): &mut 'o String where 'w.a: 'o, 'w.b: 'o { if test() { &mut w.a } else { &mut w.b } }",
            &[],
        ),
        (
            "fn pick<'o>(w: &mut Pair): &mut 'o String where 'w.a: 'o { if test() { &mut w.a } else { &mut w.b } }",
            &["what `'w` borrows goes to `'o` here, and nothing states that `'w: 'o` (})"],
        ),
        (
            "fn pick<'o>(w: &mut Pair): &mut 'o String where 'w.a: 'o { &mut w.a }\nfn f(p: Pair) { mut p := p; r := pick(&mut p); see(&p.b); keep_mut(r); }",
            &[],
        ),
        (
            "fn pick<'o>(w: &mut Pair): &mut 'o String where 'w.a: 'o { &mut w.a }\nfn f(p: Pair) { mut p := p; r := pick(&mut p); see(&p.a); keep_mut(r); }",
            &["`p.a` is borrowed here, while the `&mut` borrow of `p.a` on line 2 is still used on line 2 (&p.a)"],
        ),
        (
            "fn f() { mut n := 1; g := || { h := || n; h() }; n = 2; g(); }",
            &["`n` is assigned here, while the borrow of `n` on line 1 is still used on line 1 (2)"],
        ),
        (
            "fn f() { mut a := make(); mut set := |s: String| { a = s; }; set(make()); see(&a); set(make()); }",
            &["`a` is borrowed here, while the `&mut` borrow of `a` on line 1 is still used on line 1 (&a)"],
        ),
        (
            "fn f() { mut v: List(i32) = List::new(); v.iter().for_each(|x| v.push(*x)); }",
            &[
                "`v` is borrowed `&mut` here, while the borrow of `v` on line 1 is still used on line 1 (|x| v.push(*x))",
            ],
        ),
        (
            "fn f(v: &mut List(i32)) { t := v.iter().map(|x| *x + 1).filter(|x| *x > 1).fold(0, |a, b| a + b); v.push(t); }",
            &[],
        ),
        (
            "fn apply(f: fn(x: &Node): &'x i32, n: &Node): &'n i32 { f(n) }\nfn f(n: Node) { r := apply(|x| &x.n, &n); look(r); }",
            &[],
        ),
        (
            "fn apply(f: fn(x: &Node): &'x i32, n: &Node): &'n i32 { f(n) }\nfn f(n: Node) { r := apply(|x| &x.n, &n); m := n; look(r); }",
            &["`n` is moved here, while the borrow of `n` on line 2 is still used on line 2 (n)"],
        ),
    ]);
}

// rule: 10.10.3, 10.14.9, 10.14.11
#[test]
fn function_types_say_what_a_result_borrows() {
    each(&[
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(a: &i32): &'a i32 { n := 1; g: fn(x: &i32, y: &i32): &'x i32 = first; g(a, &n) }",
            &[],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(): fn(x: &i32, y: &i32): &'x i32 { other }",
            &["this keeps what it is called with, which lasts only as long as the call (other)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(): ?fn(x: &i32, y: &i32): &'x i32 { g := other; g }",
            &["this keeps what it is called with, which lasts only as long as the call (g)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(g: fn(x: &i32, y: &i32): &'y i32): fn(x: &i32, y: &i32): &'x i32 { g }",
            &["this keeps what it is called with, which lasts only as long as the call (g)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(g: Two(fn(x: &i32, y: &i32): &'y i32)): Two(fn(x: &i32, y: &i32): &'y i32) { g }",
            &[],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(g: Two(fn(x: &i32, y: &i32): &'y i32)): Two(fn(x: &i32, y: &i32): &'x i32) { g }",
            &["this keeps what it is called with, which lasts only as long as the call (g)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(g: *own any(fn(x: &i32, y: &i32): &'y i32)): *own any(fn(x: &i32, y: &i32): &'x i32) { g }",
            &["this keeps what it is called with, which lasts only as long as the call (g)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(): fn(&'static i32) { takes }",
            &[],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(): fn(&i32) { stat }",
            &["this keeps what it is called with, which lasts only as long as the call (stat)"],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a } fn other(a: &i32, b: &i32): &'b i32 { b } fn takes(x: &i32) {} fn stat(x: &'static i32) {} struct Two(F: type) { f: F, g: F }\nfn f(g: fn(&i32)): fn(&'static i32) { g }",
            &["this keeps what it is called with, which lasts only as long as the call (g)"],
        ),
        (
            "fn same<'s, T>(x: &'s T): &'s T { x } fn f(): &'static i32 { n := 1; g := same<i32>; g(&n) }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
    ]);
}

/// Every kind of function goes to every kind of place, for a type that says that
/// the result borrows from `x`: one that borrows from `y` never fits.
// rule: 10.10.3, 10.14.9, 10.14.11
#[test]
fn no_place_takes_a_function_that_borrows_another_parameter() {
    let start = "fn at_x(x: &i32, y: &i32): &'x i32 { x } fn at_y(x: &i32, y: &i32): &'y i32 { y }\n\
                 struct Held { f: TYPE } struct Any(T: type) { f: T }\n\
                 fn take(f: TYPE) {} fn bound<F: type(TYPE)>(f: F) {} fn object(f: &any(TYPE)) {}\n";
    // The parameters of the function around it, and what goes to the place.
    let sources = [
        ("", "at_ORIGIN"),
        ("", "|x: &i32, y: &i32| ORIGIN"),
        ("p: fn(x: &i32, y: &i32): &'ORIGIN i32", "p"),
        ("p: &fn(x: &i32, y: &i32): &'ORIGIN i32", "*p"),
        ("p: Any(fn(x: &i32, y: &i32): &'ORIGIN i32)", "p.f"),
    ];
    let places = [
        "fn f(PARAMS) { take(VALUE); }",
        "fn f(PARAMS) { bound(VALUE); }",
        "fn f(PARAMS) { v := VALUE; object(&v); }",
        "fn f(PARAMS): TYPE { VALUE }",
        "fn f(PARAMS): TYPE { return VALUE; }",
        "fn f(PARAMS) { v: TYPE = VALUE; }",
        "fn f(PARAMS) { v := VALUE; w: TYPE = v; }",
        "fn f(PARAMS): Held { .{ f: VALUE } }",
        "fn f(PARAMS): Any(TYPE) { .{ f: VALUE } }",
        "fn f(PARAMS): [TYPE; 1] { [VALUE] }",
        "fn f(PARAMS): struct { i32, TYPE } { .{ 1, VALUE } }",
        "fn f(PARAMS): union { a: TYPE, b } { .{ a: VALUE } }",
        "fn g(h: &mut Held, PARAMS) { h.f = VALUE; }",
        "fn f(PARAMS) { g := |f: TYPE| {}; g(VALUE); }",
    ];
    let ty = "fn(x: &i32, y: &i32): &'x i32";
    let mut wrong = Vec::new();
    for (params, value) in sources {
        for place in places {
            for origin in ["x", "y"] {
                let text = place.replace("PARAMS", params).replace("VALUE", value);
                let text = text.replace("ORIGIN", origin).replace("TYPE", ty);
                let mut p = file(&format!("{}{text}", start.replace("TYPE", ty)));
                let app = p.app;
                let errors = p.errors(app);
                let fits = match origin {
                    "x" => errors.is_empty(),
                    _ => (errors.len() == 1) && errors[0].contains("this keeps what it is called with"),
                };
                if !fits {
                    wrong.push(format!("{text}\n    {}", errors.join("\n    ")));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The programs of a file of cases, each after a line `### ` and what it is.
// rule: 10.16.2, 10.16.3
#[test]
fn what_makes_a_parameter_plain() {
    let with = "
        trait Sink(X: type) { fn put(u: &mut Self, x: X); }
        impl<X> Sink(X) for i32 { fn put(u: &mut Self, x: X) {} }
        trait Has { const In: type; }
        impl Has for i32 { const In: type = i32; }
        trait Of(X: type) {}
        impl<X, T: type(Sized)> Of(X) for *T {}
        struct Pair(T: type) { a: T, b: T }
        struct Node(T: type(Sized)) { v: T, next: ?*own Node(T) }
        struct Slot(T: type(Sized)) { c: UnsafeCell(T) }
        struct Fun { f: fn(i32) }
        union Either(T: type) { a: T, b }
        fn P(T: type): type { T }
        extern struct File;
        struct Show('x) { n: ?&'x i32 }
        impl<'x> Has for Show('x) { const In: type = &'x i32; }
    ";
    // The parameters of `W`, its `where`, its fields, and arguments for the parameters.
    let plain = [
        ("T: type(Sized)", "", "t: *T, len: usize, cap: usize", "&'o i32"),
        ("T: type", "", "t: ?T", "&'o i32"),
        ("T: type(Copy, Send, Sync)", "", "t: ?T", "&'o i32"),
        (
            "T: type(Sized)",
            "",
            "t: ?*own Node(T), u: ?Pair(T), v: ?Slot(T), w: ?Either(T)",
            "&'o i32",
        ),
        (
            "T: type(Sized)",
            "",
            "t: struct { ?T, bool }, u: [char; 3], v: simd(f32, 4), w: ?&'static str",
            "&'o i32",
        ),
        ("T: type, A: type(Has)", "", "t: ?T, a: ?A", "&'o i32, i32"),
        ("T: type, N: usize", "", "t: ?T, a: [i32; N]", "&'o i32, 3"),
    ];
    let not_plain = [
        // A bound of its own, or of another parameter
        ("T: type(Eq)", "", "t: ?T", "&'o i32"),
        ("T: type(Reflect)", "", "t: ?T", "&'o i32"),
        ("T: type, U: type(Sink(T))", "", "t: ?T, u: ?U", "&'o i32, i32"),
        ("T: type, F: type(fn(&T))", "", "t: ?T, f: ?F", "&'o i32, fn(&&'o i32)"),
        ("T: type(Sized), U: type(Of(Self))", "", "t: *T, u: ?U", "&'o i32, *i32"),
        // A `where`
        (
            "T: type, U: type(Has)",
            "where U::In == T",
            "t: ?T, u: ?U",
            "&'o i32, Show('o)",
        ),
        // Code in a field, wherever it is
        ("T: type", "", "t: ?T, f: ?fn(&T)", "&'o i32"),
        ("T: type", "", "t: ?T, f: ?fn(i32)", "&'o i32"),
        ("T: type", "", "t: ?T, f: ?Fun", "&'o i32"),
        ("T: type", "", "t: ?T, f: [*Fun; 2]", "&'o i32"),
        ("T: type", "", "t: ?T, f: ?*own any(Has(In = i32))", "&'o i32"),
        // What is not known, or not data of this language
        ("T: type, U: type(Has)", "", "t: ?T, u: ?*U::In", "&'o i32, i32"),
        ("T: type", "", "t: ?T, f: *File", "&'o i32"),
    ];
    let mut wrong = String::new();
    let cases = plain
        .iter()
        .map(|case| (case, true))
        .chain(not_plain.iter().map(|case| (case, false)));
    for (&(params, facts, fields, args), is_plain) in cases {
        // `n` ends before `w`, whose `drop` then has a borrow that is dead.
        let names: Vec<&str> = params
            .split(", ")
            .filter_map(|param| Some(param.split_once(": ")?.0))
            .collect();
        let own = names.join(", ");
        let text = format!(
            "{with}\nstruct W({params}) {facts} {{ {fields} }}\n\
             impl<{params}> Drop for W({own}) {facts} {{ fn drop(w: &mut Self) {{}} }}\n\
             fn mk<'o>(x: &'o i32): W({args}) {{ loop {{}} }}\n\
             fn f() {{ mut w: ?W({}) = .none; n := 1; w = mk(&n); }}",
            args.replace("('o)", "").replace("'o ", "")
        );
        let mut p = file(&text);
        let found = p.errors(p.app);
        let is_right = match is_plain {
            true => found.is_empty(),
            false => found
                .iter()
                .any(|error| error.contains("`n` does not live long enough")),
        };
        if !is_right {
            wrong.push_str(&format!(
                "struct W({params}) {facts} {{ {fields} }}\n    {}\n",
                found.join("\n    ")
            ));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

fn cases(texts: &str) -> impl Iterator<Item = (&str, &str)> {
    texts
        .split("### ")
        .skip(1)
        .map(|case| case.split_once('\n').expect("a first line"))
}

/// Each program of `bad.txt` breaks a rule, and the borrow check says so: an
/// error of anything else means that the program is not what it should be. Each
/// of `refused.txt` stops earlier, with the message its first line has. Those
/// of `good.txt` break no rule.
#[test]
fn programs_that_are_wrong_and_right() {
    let mut wrong = Vec::new();
    let mut check = |name: &str, text: &str, fits: &dyn Fn(&[Diagnostic]) -> bool| {
        let mut p = file(text);
        let app = p.app;
        let found = p.db.diagnostics(app);
        if !fits(&found) {
            let found: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
            wrong.push(format!("{name}: {found:?}\n{text}"));
        }
    };
    for (name, text) in cases(include_str!("cases/bad.txt")) {
        let is_ours = |error: &Diagnostic| matches!(error.kind, DiagnosticKind::Mir(_));
        check(name, text, &|found| !found.is_empty() && found.iter().all(is_ours));
    }
    for (message, text) in cases(include_str!("cases/refused.txt")) {
        let says = |error: &Diagnostic| error.kind.to_string().contains(message);
        check(message, text, &|found| !found.is_empty() && found.iter().all(says));
    }
    for (name, text) in cases(include_str!("cases/good.txt")) {
        check(name, text, &|found| found.is_empty());
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// rule: 10.10.2, 10.10.4, 10.13.4, 10.14.7
#[test]
fn origins_go_through_types() {
    each(&[
        ("fn f(x: &i32): &'x i32 { y: &'x i32 = x; y }", &[]),
        ("fn f(x: &i32) { n := 1; y: &'x i32 = &n; look(y); }", &[]),
        (
            "struct Slot(T: type) { c: UnsafeCell(T) }\nimpl<T> Slot(T) { fn set(s: &Self, v: T) {} fn get(s: &Self) {} }\nfn mk<T>(v: T): Slot(T) { loop {} }\nfn f() { s := mk(&1); r := &s; { n := 1; r.set(&n); } s.get(); }",
            &["`n` does not live long enough: it ends on line 4, and this borrow of it is used on line 4 (&n)"],
        ),
        (
            "struct Slot(T: type) { c: T }\nimpl<T> Slot(T) { fn set(s: &Self, v: T) {} fn get(s: &Self) {} }\nfn mk<T>(v: T): Slot(T) { loop {} }\nfn f() { s := mk(&1); r := &s; { n := 1; r.set(&n); } s.get(); }",
            &[],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a }\nfn f() { g: fn(a: &i32, b: &i32): &'a i32 = first; n := 1; mut m := 2; r := g(&n, &m); m = 3; look(r); }",
            &[],
        ),
        (
            "fn first(a: &i32, b: &i32): &'a i32 { a }\nfn f() { g: fn(a: &i32, b: &i32): &'a i32 = first; mut n := 1; m := 2; r := g(&n, &m); n = 3; look(r); }",
            &["`n` is assigned here, while the borrow of `n` on line 2 is still used on line 2 (3)"],
        ),
        (
            "fn weird(a: &&'static i32, b: &i32): &'a i32 { b }",
            &["what `'b` borrows goes to `'a` here, and nothing states that `'b: 'a` (})"],
        ),
        ("fn w<'a, 'b>(x: &'a &'b i32, y: &'b i32): &'a i32 { y }", &[]),
        (
            "fn w<'a, 'b>(x: &'a &'b i32, y: &'b i32): &'a i32 { y }\nfn f(): &i32 { n := 1; w(&&1, &n) }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        (
            "fn w<'a, 'b>(x: &'a &'b i32, y: &'b i32): &'a i32 { y }\nfn f(): &'static i32 { n := 1; m: &'static &'static i32 = &&1; w(m, &n) }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (&n)"],
        ),
        ("fn f(.{ a, b }: struct { &i32, &i32 }) { look(a); look(b); }", &[]),
        (
            "struct Cur('o) { at: &mut 'o Node }\nimpl<'o> Cur('o) { fn go(c: &mut Self) { if n! := &mut c.at.next { c.at = &mut **n; } } }",
            &["what `'c` borrows goes to `'o` here, and nothing states that `'c: 'o` (&mut **n)"],
        ),
        (
            "fn f(n: &mut Node): &mut i32 { if m! := &mut n.next { &mut m.n } else { &mut n.n } }",
            &[],
        ),
        (
            "fn f(p: &mut Pair) { s := replace(&mut p.a, make()); t := &mut p.a; keep_mut(t); }",
            &[],
        ),
        (
            "fn f() { mut xs := [1, 2, 3]; for x in xs.iter_mut() { *x = 2; } xs[0] = 1; }",
            &[],
        ),
        (
            "fn f() { mut xs := [make(), make()]; a := &xs[0]; xs[1] = make(); see(a); }",
            &[],
        ),
        (
            "fn f(i: usize) { mut xs := [make(), make()]; a := &xs[0]; xs[i] = make(); see(a); }",
            &[
                "`xs[..]` is dropped here, while the borrow of `xs[0]` on line 1 is still used on line 1 (xs[i] = make())",
            ],
        ),
        ("fn f(x: ?&mut i32) { if r! := x { *r = 1; } }", &[]),
        ("fn f(s: &str): &str { &s[1..] }", &[]),
        (
            "fn f() { t := { s := make(); &s }; see(t); }",
            &["`s` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&s)"],
        ),
        (
            "fn g(f: *own any(mut fn(): i32)) {}\nfn f() { mut n := 1; g(alloc(|| { n += 1; n })); }",
            &[],
        ),
        (
            "fn g(f: *own any(mut fn(): i32, 'static)) {}\nfn f() { mut n := 1; g(alloc(|| { n += 1; n })); }",
            &["`n` does not live long enough: this borrow of it goes to what lasts longer (|| { n += 1; n })"],
        ),
        (
            "fn g(f: *own any(mut fn(): i32, 'static)) {}\nfn f() { mut n := 1; g(alloc(move || { n += 1; n })); }",
            &[],
        ),
        ("fn f(a: &i32): i32 { b := *a; c := &b; d := &c; **d }", &[]),
        ("const N: &i32 = &1;\nfn f(): &'static i32 { N }", &[]),
        ("static T: i32 = 4;\nfn f(): &'static i32 { &T }", &[]),
        (
            "fn f() { mut o: ?&i32 = .none; loop { n := 1; if r! := o { look(r); } o = &n; } }",
            &["`n` does not live long enough: it ends on line 1, and this borrow of it is used on line 1 (&n)"],
        ),
        (
            "fn f() { mut o: ?&i32 = .none; loop { n := 1; o = &n; if r! := o { look(r); } } }",
            &[],
        ),
        (
            "fn f<I: type(Iterator)>(it: I): ?I::Item { mut it := it; it.next() }",
            &[],
        ),
        (
            "fn f<I: type(Iterator(Item = &'static i32))>(it: I): ?&'static i32 { mut it := it; it.next() }",
            &[],
        ),
        (
            "fn g<'o, I: type(Iterator(Item = &'o i32))>(it: I): ?&'o i32 { mut it := it; it.next() }\nfn f() { mut v: List(i32) = List::new(); r := g(v.iter()); v.push(1); if x! := r { look(x); } }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 2 is still used on line 2 (v)"],
        ),
        (
            "fn g<I: type(Iterator)>(it: I): ?I::Item { mut it := it; it.next() }\nfn f() { mut v: List(i32) = List::new(); r := g(v.iter()); v.push(1); if x! := r { look(x); } }",
            &["`v` is borrowed `&mut` here, while the borrow of `v` on line 2 is still used on line 2 (v)"],
        ),
        (
            "fn g<I: type(Iterator(Item = &'static i32))>(it: I) {}\nfn f() { mut v: List(i32) = List::new(); g(v.iter()); }",
            &["`v` does not live long enough: this borrow of it goes to what lasts longer (v)"],
        ),
    ]);
}

/// The code of a type function writes the origin of each reference that it makes, and those of
/// its arguments stay what they are.
// rule: 5.5.1, 10.8.5, 10.15.1, 10.15.11
#[test]
fn origins_of_computed_types() {
    let prelude = "struct H('a) { r: &'a i32 }
        struct N { name: &'static str, n: i32 }
        trait Key is type(Sized) { fn key(): type(Sized); const Of: type(Sized); }
        impl<T: type(Sized)> Key for ?T { fn key(): type(Sized) { T } const Of: type(Sized) = T; }
        fn plain(T: type(Sized)): type(Sized) { &T }
        fn within<'w>(T: type(Sized)): type(Sized) { &'w T }
        fn slice<'w>(T: type(Sized)): type(Sized) { &mut 'w [T] }
        fn first(T: type(Reflect)): type(Sized) { (@typeinfo(T).struct_type catch @panic(\"\")).fields[0].ty }
        fn column<'w>(T: type(Reflect)): type(Sized) { slice<'w>(first(T)) }
        fn turned(A: type(Sized), B: type(Sized)): type(Sized) {
            mut out: List(type) = List::new();
            out.push(B);
            out.push(A);
            tuple_of(&out)
        }
        fn mixed(A: type(Sized), T: type(Reflect)): type(Sized) { second(@typeinfo(T), A) }
        fn second(comptime of: TypeInfo, A: type(Sized)): type(Sized) {
            tuple_of(&[(of.struct_type catch @panic(\"\")).fields[0].ty, A])
        }
        fn put<T: type(Sized)>(out: &mut List(type)) { out.push(?T); }
        fn added(T: type(Sized)): type(Sized) { mut out: List(type) = List::new(); put<T>(&mut out); out[0] }
        fn mapped<'w>(T: type(Sized)): type(Sized) {
            out := [1, 2].iter().map(|x| within<'w>(T)).collect<List(type(Sized))>();
            out[1]
        }
        fn copied(T: type(Reflect)): type(Sized) {
            from := (@typeinfo(T).struct_type catch @panic(\"\")).fields;
            struct_of(&from.iter().map(|f| Field::def(f.name, f.ty)).collect<List(Field)>())
        }
        fn blind(T: type(Reflect)): type(Sized) {
            all := [T, &'static i32];
            comptime if T == &'static i32 { if all[0] == all[1] { i32 } else { u8 } } else { u16 }
        }\n";
    let lasts = |name: &str, at: &str| {
        format!("what `'{name}` borrows must last for the whole program here, and nothing states that it does ({at})")
    };
    let goes = |from: &str, to: &str, at: &str| {
        format!("what `'{from}` borrows goes to `'{to}` here, and nothing states that `'{from}: '{to}` ({at})")
    };
    let missing = "`plain(i32)` gives `&i32`, where a reference names no origin: its code has to write one, as in \
                   `&'a T` (plain)";
    let missing = |at: &str| [missing.to_string(), format!("this needs `plain(i32)` ({at})")];
    let needed = |at: &str| format!("this needs an origin, as in `&'a T` ({at})");
    let wrong = [
        // One that is not written
        ("fn f(p: &i32): plain(i32) { p }", &missing("plain(i32)")[..]),
        ("struct S { r: plain(i32) }", &missing("plain(i32)")),
        ("fn f() { x := 1; r: plain(i32) = &x; }", &missing("plain(i32)")),
        ("fn g<T: type(Sized)>(r: &T): plain(T) { @panic(\"\") }\nfn f() { g(&5); }", &missing("g(&5)")),
        ("const Part(T: type(Sized)): type(Sized) = &[T];", &[needed("&[T]")]),
        ("struct S { r: within(i32) }", &[needed("within(i32)")]),
        (
            "fn f(p: &i32): if 1 == 1 { &i32 } else { &u8 } { p }",
            &["this gives `&i32`, where a reference names no origin: its code has to write one, as in `&'a T` (if 1 == 1 { &i32 } else { &u8 })".to_string()],
        ),
        // One that is another's
        ("fn f(p: &i32): within<'static>(i32) { p }", &[lasts("p", "}")]),
        ("fn f(p: &i32): first(H('static)) { p }", &[lasts("p", "}")]),
        (
            "fn f<'a, 'b>(x: &'a i32, y: &'b i32): turned(&'a i32, &'b i32) { .{ x, y } }",
            &[goes("a", "b", "}"), goes("b", "a", "}")],
        ),
        (
            "fn f<'a, 'b>(x: &'a i32, y: &'b i32): mixed(&'b i32, H('a)) { .{ y, x } }",
            &[goes("a", "b", "}"), goes("b", "a", "}")],
        ),
        ("fn f(p: ?&i32): added(&'static i32) { p }", &[lasts("p", "}")]),
        ("fn f<'a, 'b>(x: &'a i32, y: &'b i32): mapped<'a>(i32) { y }", &[goes("b", "a", "}")]),
        (
            "fn f<'a>(x: &'a i32): copied(struct { a: &'a i32, b: &'static i32 }) { .{ a: x, b: x } }",
            &[lasts("a", "}")],
        ),
        (
            "fn f(): i32 { x := 1; comptime R := within<'static>(i32); r: R = &x; *r }",
            &["`x` does not live long enough: it ends on line 34, and this borrow of it is used on line 34 (&x)".to_string()],
        ),
    ];
    for (text, errors) in wrong {
        let errors: Vec<&str> = errors.iter().map(String::as_str).collect();
        each(&[(&format!("{prelude}{text}"), &errors)]);
    }
    let right = [
        "fn f(p: &i32): within(i32) { p }\nfn g(): i32 { x := 1; *f(&x) }",
        "fn f<T: type(Sized)>(p: &T): within(T) { @panic(\"\") }\nfn g(): i32 { x := 1; *f<i32>(&x) }",
        "fn f(p: &H('static)): first(H('static)) { p.r }",
        "fn f(p: &N): first(N) { p.name }\nfn g(): &'static str { n := N { name: \"a\", n: 1 }; f(&n) }",
        "fn f<'w>(x: &mut 'w [&'static str]): column<'w>(N) { x }",
        "fn f<'a, 'b>(x: &'a i32, y: &'b i32): turned(&'a i32, &'b i32) { .{ y, x } }",
        "fn f<'a, 'b>(x: &'a i32, y: &'b i32): mixed(&'b i32, H('a)) { .{ x, y } }",
        "fn f<'a>(p: ?&'a i32): added(&'a i32) { p }",
        "fn f<'a, 'b>(x: &'a i32, y: &'b i32): mapped<'a>(i32) { x }",
        "fn f<'a>(x: &'a i32): copied(struct { a: &'a i32, b: &'static i32 }) { .{ a: x, b: &5 } }",
        "fn of(T: type(Key)): type(Sized) { T::key() }\nfn f<'a>(x: &'a i32): of(?&'a i32) { x }",
        "fn of(T: type(Key)): type(Sized) { t := T::Of; ?t }\nfn f<'a>(x: &'a i32): of(?&'a i32) { x }",
        "fn f<'a>(x: &'a i32): if 1 == 1 { &'a i32 } else { &'a u8 } { x }",
        // It has the same answers for every origin.
        "fn f<'a>(x: blind(&'a i32), y: blind(&'static i32)): i32 { x + y }",
        // A trait object that names none holds nothing borrowed, as in a field.
        "trait Shape {}\nfn boxed(): type(Sized) { *own any(Shape) }\nfn f(x: boxed()): *own any(Shape, 'static) { x }",
        // The borrow checker finds what a body leaves out.
        "fn f(): i32 { x := 1; comptime R := &i32; r: R = &x; *r }",
        "fn f(): i32 { x := 1; r: within(i32) = &x; *r }",
        "fn f(): i32 { x := 1; r: if 1 == 1 { &i32 } else { &u8 } = &x; *r }",
        // Two types stay one in generic code.
        "fn f<N: u32>(a: int_of(false, N), b: int_of(false, N)): int_of(false, N) { (a + b) * b }",
    ];
    for text in right {
        each(&[(&format!("{prelude}{text}"), &[])]);
    }
}

/// What is written through a computed type fits what is behind it.
// rule: 10.10.2, 10.15.11
#[test]
fn a_view_holds_no_shorter_borrow() {
    let prelude = "trait Table is type(Reflect, Sized, 'static) {}
        struct Name { text: &'static str, len: u8 }
        impl Table for Name {}
        const Column('w, T: type(Reflect, Sized, 'w)): type(Reflect, Sized) = &mut 'w [T];
        fn view_type<'w>(T: type(Table)): type(Sized) {
            comptime s := @typeinfo(T).struct_type catch @panic(\"\");
            fields := s.fields.iter().map(|f| Field::def(f.name, Column('w, f.ty))).collect<List(Field)>();
            struct_of(&fields)
        }
        struct Rows { n: i32 }
        impl Rows {
            fn view<T: type(Table)>(self: &mut Self): view_type(T) { @panic(\"\") }
            fn clear(self: &mut Self) {}
        }
        fn part(of: &i32): &str { \"\" }\n";
    let cases: [(&str, &[&str]); 3] = [
        (
            "fn f() { mut r := Rows { n: 1 }; v := r.view<Name>(); v.text[0] = \"b\"; r.clear(); }",
            &[],
        ),
        (
            "fn f() { mut r := Rows { n: 1 }; v := r.view<Name>(); r.clear(); v.text[0] = \"b\"; }",
            &["`r` is borrowed `&mut` here, while the `&mut` borrow of `r` on line 16 is still used on line 16 (r)"],
        ),
        (
            "fn f() { mut r := Rows { n: 1 }; { x := 1; v := r.view<Name>(); v.text[0] = part(&x); } r.clear(); }",
            &["`x` does not live long enough: this borrow of it goes to what lasts longer (&x)"],
        ),
    ];
    for (text, errors) in cases {
        each(&[(&format!("{prelude}{text}"), errors)]);
    }
}
