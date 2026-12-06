//! Tests of move checking, through `Db::diagnostics`.

use crate::{diagnostics::DiagnosticKind, sema::test_support::app};

/// The MIR errors of `src`, after making sure it has no earlier ones.
fn move_errors(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    let mut out = Vec::new();
    for diagnostic in db.diagnostics(package) {
        match diagnostic.kind {
            DiagnosticKind::Mir(kind) => out.push(kind.to_string()),
            other => panic!("{src}\nfailed before MIR: {other}"),
        }
    }
    out
}

const S: &str = "struct S { a: vec(int), b: vec(int) }";

#[test]
fn moved_values_are_not_used_again() {
    assert_eq!(
        move_errors("fn f(v: vec(int)): vec(int) { let a = v; v }"),
        ["`v` is used after it was moved"]
    );
    assert_eq!(move_errors("fn f(x: int): int { let a = x; x }"), Vec::<String>::new());
    assert_eq!(
        move_errors("fn f(): int { let x: int; x }"),
        ["`x` is used before it is assigned"]
    );
}

#[test]
fn parts_move_on_their_own() {
    assert_eq!(
        move_errors(&format!("{S} fn f(s: S): vec(int) {{ let x = s.a; let y = s.b; x }}")),
        Vec::<String>::new()
    );
    assert_eq!(
        move_errors(&format!("{S} fn f(s: S): S {{ let x = s.a; s }}")),
        ["`s` is used after it was moved"]
    );
    assert_eq!(
        move_errors(&format!(
            "{S} fn f(s: S): S {{ var t = s; let x = t.a; t.a = vec::new(); t }}"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        move_errors(&format!(
            "{S} fn f(s: S): S {{ var t = s; let u = t; t.a = vec::new(); u }}"
        )),
        ["cannot assign to a part of `t` after `t` was moved"]
    );
}

#[test]
fn nothing_moves_out_of_references_or_elements() {
    assert_eq!(
        move_errors(&format!("{S} fn f(s: &S): vec(int) {{ s.a }}")),
        ["cannot move out of a value behind a reference; take it with `@take`, `@replace` or `@swap`"]
    );
    assert_eq!(
        move_errors("fn f(v: [vec(int); 2]): vec(int) { v[0] }"),
        ["cannot move an element out of an array or `vec`; take it with `@take`, `@replace` or `@swap`"]
    );
    // `for` and `++` take the arrays whole and hand out each element once.
    assert_eq!(
        move_errors(
            "fn f(a: [vec(int); 1], b: [vec(int); 1]): [vec(int); 2] { for v in a ++ [vec::new()] { } b ++ [vec::new()] }"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn loops_branches_and_closures_carry_moves() {
    assert_eq!(
        move_errors("fn f(v: vec(int)) { var i = 0; while i < 2 { let w = v; i += 1; } }"),
        ["`v` is used after it was moved"]
    );
    assert_eq!(
        move_errors("fn f(v: vec(int), c: bool): vec(int) { if c { let w = v; } v }"),
        ["`v` is used after it was moved"]
    );
    assert_eq!(
        move_errors("fn f(v: vec(int)): vec(int) { let c = || v.len(); v }"),
        ["`v` is used after it was moved"]
    );
}

#[test]
fn union_reads_and_generics_move_by_declared_type() {
    assert_eq!(
        move_errors("union U { v: vec(int), n: int } fn f(u: U): ?vec(int) { let a = u.v; let b = u.n; a }"),
        ["`u` is used after it was moved"]
    );
    // `T` is move-only inside `dup`, even in the instance where it is `int`.
    assert_eq!(
        move_errors("fn dup<T>(x: T): T { let a = x; x } fn main(): int { dup(1) }"),
        ["`x` is used after it was moved"]
    );
    // An operator on such a `T` moves each operand once, though an integer
    // instance also reads them to check for overflow.
    assert_eq!(
        move_errors(
            "fn add<T: type(Add(T))>(a: T, b: T): T::Output { a + b }
             fn neg<T: type(Neg)>(a: T): T::Output { -a }
             fn main(): int { let x: int = 2; add(x, 3) + neg(x) }"
        ),
        Vec::<String>::new()
    );
}
