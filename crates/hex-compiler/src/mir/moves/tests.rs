//! Tests of moves. A test names the rules it covers in a `// rule: <id>`
//! comment, after the language definition.

use crate::{bodies::tests::file, mir::lower::tests::check_all};

/// What the tests use.
const HELPERS: &str = "
struct Pair { a: String, b: String, n: i32 }
struct Closed { s: String, n: i32 }
impl Drop for Closed { fn drop(c: &mut Closed) {} }
union Many { pair: Pair, text: String, number: i32 }
fn make(): String { String::new() }
fn test(): bool { true }
fn see(s: &String) {}
fn keep(s: String) {}
fn two(a: String, b: String) {}
";

/// Each text has the errors given beside it, as `message (source text)`. The
/// text is on line 1.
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

/// The function `f` of `text` is `expected`, with its drops as they happen.
#[track_caller]
fn drops(text: &str, expected: &str) {
    let mut p = file(&format!("{text}{HELPERS}"));
    let app = p.app;
    let errors = p.errors(app);
    assert!(errors.is_empty(), "{errors:?}");
    check_all(&mut p, app);
    let name = p.db.interner.intern("f");
    let root = p.db.package_items(app).root;
    let def = p.db.module_scope(root).names[&name].def;
    let lowered = p.db.mir(def);
    let body = lowered.body.as_ref().expect("`f` has a body");
    let found = p.db.show_mir(body, &body.tables);
    assert!(found == expected, "found:\n{found}\nexpected:\n{expected}");
}

// rule: 10.2.4, 10.4.1
#[test]
fn reading_needs_a_value() {
    each(&[
        (
            "fn f(s: String) { keep(s); keep(s); }",
            &["`s` was moved on line 1 (keep(s))"],
        ),
        (
            "fn f(s: String) { if test() { keep(s); } see(&s); discard(s); }",
            &["`s` was moved on line 1, on some of the ways here (&s)"],
        ),
        ("fn f(s: String, n: i32) { t := s; m := n; k := n; }", &[]),
        (
            "fn f(s: String) { two(s, s); }",
            &["`s` was moved on line 1 (two(s, s))"],
        ),
        ("fn f() { s: String; see(&s); }", &["`s` has no value yet (&s)"]),
        ("fn f() { x: i32; p: *i32 = &x; }", &["`x` has no value yet (&x)"]),
        ("fn f() { b: bool; if b {} }", &["`b` has no value yet (b)"]),
        (
            "fn f() { n: i32; match n { 1 => {} _ => {} } }",
            &["`n` has no value yet (n)"],
        ),
        ("fn f() { o: ?i32; if n! := o {} }", &["`o` has no value yet (o)"]),
        (
            "fn f(xs: &[i32]) { i: usize; x := xs[i]; }",
            &["`i` has no value yet (xs[i])"],
        ),
        ("fn f() { r: &mut i32; *r = 1; }", &["`r` has no value yet (1)"]),
        ("fn f() { mut n: i32; n += 1; }", &["`n` has no value yet (n += 1)"]),
        ("fn f() { n: i32; g := || n; }", &["`n` has no value yet (|| n)"]),
        (
            "fn f(s: String) { g := || keep(s); g(); see(&s); }",
            &["`s` was moved on line 1 (&s)"],
        ),
        (
            "fn f(p: Pair) { g := move || { keep(p.a); see(&p.a); }; }",
            &["`p.a` was moved on line 1 (&p.a)"],
        ),
        (
            "fn f(s: String) { defer see(&s); keep(s); }",
            &["`s` was moved on line 1 (&s)"],
        ),
        (
            "fn f(s: String, early: bool): i32 { if early { keep(s); return 1; } see(&s); 2 }",
            &[],
        ),
        // Only the address is taken of what a `&mut` refers to.
        (
            "fn raw(p: *mut i32) {} fn f(r: &mut i32) { raw(r); p := r as *mut i32; q: ?*i32 = r; *r = 1; }",
            &[],
        ),
    ]);
}

// rule: 9.2.1, 9.2.2
#[test]
fn assigning_gives_a_value() {
    each(&[
        ("fn f() { n: i32; if test() { n = 1; } else { n = 2; } m := n; }", &[]),
        (
            "fn f() { n: i32; if test() { n = 1; } m := n; }",
            &["`n` has no value on some of the ways here (n)"],
        ),
        ("fn f() { n: i32; if test() { n = 1; } else { return; } m := n; }", &[]),
        ("fn f() { n: i32; loop { if test() { n = 1; break; } } m := n; }", &[]),
        (
            "fn f() { n: i32; while test() { n = 1; break; } m := n; }",
            &["`n` has no value on some of the ways here (n)"],
        ),
        (
            "fn f() { n: i32; n = 1; n = 2; }",
            &["`n` may have been given a value already, and is not `mut` (2)"],
        ),
        (
            "fn f() { s: String; s = make(); s = make(); }",
            &["`s` may have been given a value already, and is not `mut` (s = make())"],
        ),
        (
            "fn f() { s: String; s = make(); keep(s); s = make(); }",
            &["`s` may have been given a value already, and is not `mut` (s = make())"],
        ),
        (
            "fn f() { n: i32; loop { n = 1; } }",
            &["`n` may have been given a value already, and is not `mut` (1)"],
        ),
        ("fn f() { loop { n: i32; n = 1; m := n; } }", &[]),
        (
            "fn f() { mut s: String; s = make(); s = make(); keep(s); s = make(); }",
            &[],
        ),
    ]);
}

// rule: 9.2.7, 10.5.2
#[test]
fn fields_are_assigned_one_by_one() {
    each(&[
        (
            "fn f() { mut p: Pair; p.a = make(); p.b = make(); p.n = 1; q := p; }",
            &[],
        ),
        (
            "fn f() { mut p: Pair; p.a = make(); see(&p.a); q := p; }",
            &["`p.b` has no value yet (p)"],
        ),
        (
            "fn f() { mut p: Pair; p.a = make(); see(&p.b); }",
            &["`p.b` has no value yet (&p.b)"],
        ),
        (
            "fn f() { mut p: struct { a: Pair, n: i32 }; p.a.a = make(); p.a.b = make(); p.a.n = 2; q := p.a; m := p.n; }",
            &["`p.n` has no value yet (p.n)"],
        ),
        ("fn f() { mut p: Pair; p.a = make(); if test() { p.b = make(); } }", &[]),
        ("fn f() { mut c: Closed; c.s = make(); }", &[]),
        ("fn f() { mut c: Closed; c.s = make(); if test() { c.n = 1; } }", &[]),
        ("fn f() { mut p: Pair; if test() { p.n = 1; } }", &[]),
        (
            "fn f() { mut b: *own Pair; b.a = make(); }",
            &["`b` has no value yet (b.a = make())"],
        ),
        (
            "fn f() { mut b: *own String; *b = make(); }",
            &["`b` has no value yet (*b = make())"],
        ),
        (
            "fn f() { mut xs: [i32; 2]; xs[0] = 1; xs[1] = 2; }",
            &["`xs` has no value yet (xs[0] = 1)"],
        ),
        (
            "fn f() { mut o: ?String; if s! := &mut o { *s = make(); } }",
            &["`o` has no value yet (&mut o)"],
        ),
    ]);
}

// rule: 10.2.3, 10.4.5
#[test]
fn parts_are_moved_on_their_own() {
    each(&[
        ("fn f(p: Pair) { keep(p.a); see(&p.b); n := p.n; }", &[]),
        (
            "fn f(p: Pair) { keep(p.a); q := p; }",
            &["`p` is used here, and `p.a` was moved out of it on line 1 (p)"],
        ),
        ("fn f(p: Pair) { mut p := p; keep(p.a); p.a = make(); q := p; }", &[]),
        (
            "fn f(p: *own Pair) { mut p := p; keep(p.a); see(&p.b); p.a = make(); q := p; }",
            &[],
        ),
        (
            "fn f(s: *own String) { mut s := s; keep(*s); *s = make(); t := s; }",
            &[],
        ),
        (
            "fn f(s: *own String) { keep(*s); t := s; }",
            &["`s` is used here, and `*s` was moved out of it on line 1 (s)"],
        ),
        (
            "fn f(p: Pair) { q := Pair { a: make(), ...p }; see(&p.a); see(&p.b); }",
            &["`p` was moved on line 1 (&p.a)"],
        ),
        (
            "fn f(p: struct { o: ?String, s: String }) { match p.o { s! => keep(s), .none => {} } see(&p.s); q := p.o; }",
            &["`p.o` was moved on line 1, on some of the ways here (p.o)"],
        ),
        ("fn f(xs: [String; 3]) { [a, .., b] := xs; keep(a); keep(b); }", &[]),
        (
            "fn f(xs: [String; 3]) { [a, ..] := xs; see(&xs[1]); }",
            &["`xs` is used here, and `xs[0]` was moved out of it on line 1 (&xs[1])"],
        ),
        (
            "fn f(xs: [String; 3]) { [a, ..more] := xs; [b, _] := more; keep(b); }",
            &[],
        ),
        (
            "fn f(u: Many) { match u { .{ pair } => keep(pair.a), .{ text } => keep(text), .{ number } => {} } }",
            &[],
        ),
        (
            "fn f(b: *own Pair) { mut b := b; discard(b); b.a = make(); }",
            &["`b` was moved on line 1 (b.a = make())"],
        ),
        (
            "fn f(p: *own *own String) { mut p := p; keep(**p); **p = make(); q := p; }",
            &[],
        ),
    ]);
}

// rule: 10.4.2, 10.4.6, 10.5.2, 10.5.6
#[test]
fn some_values_stay_where_they_are() {
    each(&[
        (
            "fn f(r: &String, m: &mut Pair) { s := *r; t := m.a; }",
            &[
                "`*r` cannot be moved out of what a reference points at; borrow it, or exchange it with `@take` or `@replace` (*r)",
                "`m.a` cannot be moved out of what a reference points at; borrow it, or exchange it with `@take` or `@replace` (m.a)",
            ],
        ),
        (
            "fn f(p: *String) { unsafe { s := *p; } }",
            &["`*p` cannot be moved out of what a raw pointer points at; `ptr::read` copies its bytes out (*p)"],
        ),
        (
            "fn f(xs: [String; 3], i: usize) { a := xs[i]; b := xs[0]; }",
            &[
                "`xs[i]` cannot be moved out of an array by an index; borrow it, exchange it with `@take` or `@replace`, or take the array apart by a pattern (xs[i])",
                "`xs[0]` cannot be moved out of an array by an index; borrow it, exchange it with `@take` or `@replace`, or take the array apart by a pattern (xs[0])",
            ],
        ),
        ("fn f(xs: &[String; 3]) { [a, ..] := xs; see(a); }", &[]),
        (
            "fn f(c: Closed) { s := c.s; }",
            &[
                "`c.s` cannot be moved out of a `Closed`, whose `drop` needs it; `@destruct` ends one without its `drop` (c.s)",
            ],
        ),
        (
            "fn f(c: *own Closed) { s := c.s; }",
            &[
                "`c.s` cannot be moved out of a `Closed`, whose `drop` needs it; `@destruct` ends one without its `drop` (c.s)",
            ],
        ),
        ("fn f(c: Closed) { .{ s, n } := @destruct(c); keep(s); }", &[]),
        ("fn f(c: Closed) { d := c; }", &[]),
        (
            "static NAMES: struct { a: ?*own i32 } = .{ a: .none };\nfn f() { n := NAMES.a; }",
            &["`NAMES.a` cannot be moved out of a static (NAMES.a)"],
        ),
        ("fn f(m: &mut Pair) { s := @replace(&mut m.a, make()); }", &[]),
    ]);
}

// rule: 10.4.10
#[test]
fn moves_in_loops() {
    each(&[
        (
            "fn f(s: String) { loop { keep(s); } }",
            &["`s` is moved here, and is not there when the loop comes round again (keep(s))"],
        ),
        (
            "fn f(s: String) { while test() { keep(s); } }",
            &["`s` is moved here, and is not there when the loop comes round again (keep(s))"],
        ),
        (
            "fn f(s: String) { mut s := s; while test() { keep(s); s = make(); } }",
            &[],
        ),
        ("fn f(s: String) { loop { if test() { keep(s); break; } } }", &[]),
        (
            "fn f(xs: [i32; 3], s: String) { for x in xs.iter() { see(&s); keep(s); } }",
            &["`s` was moved on line 1, on some of the ways here (&s)"],
        ),
    ]);
}

// rule: 10.4.11
#[test]
fn a_value_may_be_moved_on_one_way_alone() {
    each(&[
        ("fn f(s: String) { if test() { keep(s); } }", &[]),
        ("fn f(s: String) { if test() { keep(s); } else { discard(s); } }", &[]),
        ("fn f<T>(a: T, b: T): T { if test() { a } else { b } }", &[]),
        ("fn f<T: type(Copy)>(a: T, b: T): T { if test() { a } else { b } }", &[]),
        ("fn f(r: &mut i32) { if test() { q := r; } }", &[]),
        ("fn f(p: Pair) { if test() { keep(p.a); } }", &[]),
        (
            "fn f(s: String) { mut t := make(); if test() { keep(t); } t = s; }",
            &[],
        ),
        ("fn f(a: String) { b := if test() { a } else { make() }; }", &[]),
        ("fn f() { s: String; if test() { s = make(); } }", &[]),
        ("fn f(o: ?String) { match o { s! => keep(s), .none => {} } }", &[]),
        ("fn f(o: ?String) { if test(), s! := o { keep(s); } }", &[]),
        (
            "fn f(o: ?String) { if test(), s! := o { keep(s); } else { discard(o); } }",
            &[],
        ),
        ("fn f(o: ?String) { s := o catch make(); }", &[]),
        ("fn f(o: ?String): ?String { s := try o; s }", &[]),
        ("fn f(o: ?String) { while s! := o { keep(s); break; } }", &[]),
        ("fn f(u: Many) { if .{ text } := u { keep(text); } }", &[]),
        (
            "union Shut { empty, full: i32 }\nimpl Drop for Shut { fn drop(s: &mut Shut) {} }\nfn f(s: Shut) { if test() { t := s; } }",
            &[],
        ),
        (
            "fn f() { mut s := make(); loop { if test() { s = make(); keep(s); } } }",
            &[],
        ),
    ]);
}

// rule: 10.12.4
#[test]
fn field_lists() {
    each(&[
        ("fn f(p: &mut Pair::{a}) { see(&p.a); p.a = make(); }", &[]),
        (
            "fn f(p: &mut Pair::{a}) { see(&p.b); }",
            &["the field list of `p` leaves out `p.b` (&p.b)"],
        ),
        (
            "fn f(p: &mut Pair::{a}) { p.n = 1; }",
            &["the field list of `p` leaves out `p.n` (1)"],
        ),
        (
            "fn f(p: &mut Pair::{a}) { q := p; }",
            &["`p` is used whole, and its field list names only some of its fields (p)"],
        ),
        (
            "fn f(p: &Pair::{a, n}) { g(p); h(p); }\nfn g(p: &Pair::{n}) {}\nfn h(p: &Pair::{b}) {}",
            &["the field list of `p` leaves out `p.b` (h(p))"],
        ),
        (
            "fn f(p: &mut Pair::{a}) { *p = Pair { a: make(), b: make(), n: 1 }; }",
            &[
                "`p` is used whole, and its field list names only some of its fields (*p = Pair { a: make(), b: make(), n: 1 })",
            ],
        ),
        (
            "struct Deep { x: struct { a: String, n: i32 }, y: Pair, z: i32 }\nfn f(p: &mut Deep::{x.a, y}) { see(&p.x.a); q := &p.y; n := p.x.n; }",
            &["the field list of `p` leaves out `p.x.n` (p.x.n)"],
        ),
    ]);
}

// rule: 10.4.5, 10.4.7, 10.4.9
#[test]
fn what_is_left_is_dropped() {
    drops(
        "
fn f(p: Pair, q: *own Pair, xs: [String; 4]) {
    keep(p.a);
    keep(q.b);
    [_, x, ..] := xs;
}
",
        r#"fn app::f(p: Pair, q: *own Pair, xs: [String; 4]): void {
    let %4: void;
    let x: String;

bb0:
    %4 = call app::keep(move p.a);
    %4 = call app::keep(move (*q).b);
    use xs;
    x = move xs[1];
    %0 = void;
    drop x;
    end x;
    drop xs[0], xs[2..];
    end xs;
    drop (*q).a, block q;
    end q;
    drop p.b;
    end p;
    return;
}
"#,
    );
}

// rule: 10.4.5
#[test]
fn a_new_value_replaces_what_is_left() {
    drops(
        "
fn f(p: Pair, next: Pair) {
    mut p := p;
    keep(p.a);
    p = next;
    keep(p.b);
    p.b = make();
    p.b = make();
}
",
        r#"fn app::f(p%1: Pair, next: Pair): void {
    let mut p%3: Pair;
    let %4: void;
    let %5: String;
    let %6: String;

bb0:
    p%3 = move p%1;
    %4 = call app::keep(move p%3.a);
    drop p%3.b;
    p%3 = move next;
    %4 = call app::keep(move p%3.b);
    %5 = call app::make();
    p%3.b = move %5;
    end %5;
    %6 = call app::make();
    drop p%3.b;
    p%3.b = move %6;
    end %6;
    %0 = void;
    drop p%3;
    end p%3;
    end next;
    end p%1;
    return;
}
"#,
    );
}

// rule: 10.5.2
#[test]
fn a_value_assigned_in_part_is_not_whole() {
    drops(
        "
fn f() {
    mut c: Closed;
    c.s = make();
    if test() { return; }
    c.n = 1;
}
",
        r#"fn app::f(): void {
    let mut c: Closed;
    let %2: String;
    let %3: bool;

bb0:
    %2 = call app::make();
    c.s = move %2;
    end %2;
    %3 = call app::test();
    switch copy %3 { 1 => bb1, _ => bb2 };

bb1:
    %0 = void;
    drop c.s;
    end c;
    return;

bb2:
    c.n = 1i32;
    %0 = void;
    drop c;
    end c;
    return;
}
"#,
    );
}

// rule: 10.4.11
#[test]
fn an_empty_variant_has_nothing_to_drop() {
    drops(
        "
fn f(o: ?*own i32): i32 {
    if n! := o { *n } else { 0 }
}
",
        r#"fn app::f(o: ?*own i32): i32 {
    let %2: u8;
    let n: *own i32;

bb0:
    %2 = tag o;
    switch copy %2 { 1 => bb1, _ => bb2 };

bb1:
    n = move o.some!;
    %0 = copy *n;
    drop n;
    end n;
    goto bb3;

bb2:
    %0 = 0i32;
    goto bb3;

bb3:
    end o;
    return;
}
"#,
    );
}

// rule: 14.8.4
#[test]
fn a_register_reads_a_place_that_has_a_value() {
    drops(
        "
fn f() {
    mut n: usize;
    mut m: usize = 1;
    unsafe { asm x86_64 [rax: mut n, rcx: mut m] { nop; } }
}
",
        r#"fn app::f(): void {
    let mut n: usize;
    let mut m: usize;

bb0:
    m = 1usize;
    asm [0: out n, 1: in out m];
    %0 = void;
    end m;
    end n;
    return;
}
"#,
    );
}

// rule: 10.4.9, 10.5.1
#[test]
fn a_type_with_a_drop_runs_it_whatever_it_holds() {
    drops(
        "
struct Mark { n: i32 }
impl Drop for Mark { fn drop(m: &mut Mark) {} }
union Shut { empty, full: i32 }
impl Drop for Shut { fn drop(s: &mut Shut) {} }
fn f(s: Shut) {
    mut m: Mark;
    m.n = 1;
    match s { .empty => {}, .full => {} }
}
",
        r#"fn app::f(s: Shut): void {
    let mut m: Mark;
    let %3: u32;
    let %4: u32;
    let %5: u32;

bb0:
    m.n = 1i32;
    %3 = tag s;
    switch copy %3 { 0 => bb1, _ => bb2 };

bb1:
    %0 = void;
    goto bb3;

bb2:
    %0 = void;
    goto bb3;

bb3:
    drop m;
    end m;
    drop s;
    end s;
    return;
}
"#,
    );
}

// rule: 10.4.11
#[test]
fn where_ways_join_what_one_lost_is_gone() {
    drops(
        "
fn f<T: type(Ord)>(a: T, b: T): T {
    if a < b { b } else { a }
}
",
        r#"fn app::f(a: T, b: T): T {
    let %3: bool;
    let %4: Ordering;
    let %5: &T;
    let %6: &T;
    let %7: u32;

bb0:
    %5 = &a;
    %6 = &b;
    %4 = call <T as Ord>::cmp(copy %5, copy %6);
    %7 = tag %4;
    %3 = copy %7 < 1u32;
    switch copy %3 { 1 => bb1, _ => bb2 };

bb1:
    end %4;
    goto bb3;

bb2:
    end %4;
    goto bb4;

bb3:
    %0 = move b;
    drop a;
    goto bb5;

bb4:
    %0 = move a;
    drop b;
    goto bb5;

bb5:
    end b;
    end a;
    return;
}
"#,
    );
}

// rule: 10.4.11
#[test]
fn the_last_declared_goes_first() {
    drops(
        "
fn f(p: Pair, s: *own String, o: ?String) {
    if test() {
        keep(p.b);
        keep(*s);
        discard(o);
    }
    see(&p.a);
}
",
        r#"fn app::f(p: Pair, s: *own String, o: ?String): void {
    let %4: bool;
    let %5: void;
    let %6: &String;

bb0:
    %4 = call app::test();
    switch copy %4 { 1 => bb1, _ => bb3 };

bb1:
    %5 = call app::keep(move p.b);
    %5 = call app::keep(move *s);
    %5 = call core::mem::discard(?String)(move o);
    goto bb2;

bb2:
    %6 = &p.a;
    %5 = call app::see(copy %6);
    %0 = void;
    end o;
    drop block s;
    end s;
    drop p.a;
    end p;
    return;

bb3:
    drop o, *s, p.b;
    goto bb2;
}
"#,
    );
}

// rule: 10.4.11
#[test]
fn a_condition_that_fails_late() {
    drops(
        "
fn f(a: String, o: ?String) {
    if test(), s! := o { two(a, s); }
    keep(make());
}
",
        r#"fn app::f(a: String, o: ?String): void {
    let %3: bool;
    let %4: u8;
    let s: String;
    let %6: void;
    let %7: String;

bb0:
    %3 = call app::test();
    switch copy %3 { 1 => bb1, _ => bb4 };

bb1:
    %4 = tag o;
    switch copy %4 { 1 => bb2, _ => bb5 };

bb2:
    s = move o.some!;
    %6 = call app::two(move a, move s);
    end s;
    goto bb3;

bb3:
    %7 = call app::make();
    %6 = call app::keep(move %7);
    end %7;
    %0 = void;
    end o;
    end a;
    return;

bb4:
    drop o, a;
    goto bb3;

bb5:
    drop a;
    goto bb3;
}
"#,
    );
}

// rule: 10.4.10, 10.4.11
#[test]
fn a_loop_that_may_move() {
    drops(
        "
fn f(s: String) {
    while test() {
        if test() { keep(s); break; }
    }
    keep(make());
}
",
        r#"fn app::f(s: String): void {
    let %2: bool;
    let %3: bool;
    let %4: void;
    let %5: String;

bb0:
    goto bb1;

bb1:
    %2 = call app::test();
    switch copy %2 { 1 => bb2, _ => bb5 };

bb2:
    %3 = call app::test();
    switch copy %3 { 1 => bb3, _ => bb1 };

bb3:
    %4 = call app::keep(move s);
    goto bb4;

bb4:
    %5 = call app::make();
    %4 = call app::keep(move %5);
    end %5;
    %0 = void;
    end s;
    return;

bb5:
    drop s;
    goto bb4;
}
"#,
    );
}

// rule: 10.4.11, 10.5.2
#[test]
fn a_value_with_its_own_drop_goes_as_one() {
    drops(
        "
fn f() {
    mut c: Closed;
    c.s = make();
    if test() { c.n = 1; }
    keep(make());
}
",
        r#"fn app::f(): void {
    let mut c: Closed;
    let %2: String;
    let %3: bool;
    let %4: String;
    let %5: void;

bb0:
    %2 = call app::make();
    c.s = move %2;
    end %2;
    %3 = call app::test();
    switch copy %3 { 1 => bb1, _ => bb3 };

bb1:
    c.n = 1i32;
    drop c;
    goto bb2;

bb2:
    %4 = call app::make();
    %5 = call app::keep(move %4);
    end %4;
    %0 = void;
    end c;
    return;

bb3:
    drop c.s;
    goto bb2;
}
"#,
    );
}

// rule: 10.4.11, 10.17.4
#[test]
fn a_union_taken_apart_goes_as_one() {
    drops(
        "
fn f(u: Many) {
    if .{ pair: .{ a, .. } } := u { keep(a); }
    keep(make());
}
",
        r#"fn app::f(u: Many): void {
    let %2: u32;
    let a: String;
    let %4: void;
    let %5: String;

bb0:
    %2 = tag u;
    switch copy %2 { 0 => bb1, _ => bb3 };

bb1:
    a = move u.pair!.a;
    %4 = call app::keep(move a);
    end a;
    drop u.pair!.b;
    goto bb2;

bb2:
    %5 = call app::make();
    %4 = call app::keep(move %5);
    end %5;
    %0 = void;
    end u;
    return;

bb3:
    drop u;
    goto bb2;
}
"#,
    );
}

// rule: 10.4.5, 10.4.11
#[test]
fn a_new_value_after_a_join_drops_nothing() {
    drops(
        "
fn f(next: String) {
    mut s := make();
    if test() { keep(s); }
    s = next;
}
",
        r#"fn app::f(next: String): void {
    let mut s: String;
    let %3: bool;
    let %4: void;

bb0:
    s = call app::make();
    %3 = call app::test();
    switch copy %3 { 1 => bb1, _ => bb3 };

bb1:
    %4 = call app::keep(move s);
    goto bb2;

bb2:
    s = move next;
    %0 = void;
    drop s;
    end s;
    end next;
    return;

bb3:
    drop s;
    goto bb2;
}
"#,
    );
}
