//! Values in types, sizes, and the limits of spec 12.8, each case one
//! that once miscompiled, crashed or hung the compiler.

use crate::sema::test_support::app;

/// Every error of `src`, of any kind, as messages, in source order.
fn messages(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    db.diagnostics(package)
        .into_iter()
        .map(|diagnostic| diagnostic.kind.to_string())
        .collect()
}

/// The size limit as messages name it.
const PAST_SIZE: &str = "takes more than 2^63 - 1 bytes, past hex's limit";

#[test]
fn enum_values_are_values_of_the_backing_type() {
    // One after the last, past the backing type.
    assert_eq!(
        messages("enum(u8) E { A = 254, B, C } fn g(): int { E::C as int }"),
        ["`256` is not a value of `u8`"]
    );
    // A written value out of range keeps its variant, so its uses are not
    // reported again.
    assert_eq!(
        messages("enum(u8) E { A = 300, B = -1 } fn g(): int { E::A as int }"),
        ["`300` is not a value of `u8`", "`-1` is not a value of `u8`"]
    );
    // Values are exact: the one after `i64::MAX` is not wrapped.
    assert_eq!(
        messages("enum(i64) E { A = 9223372036854775807, B } fn g(): int { E::A as int }"),
        ["`9223372036854775808` is not a value of `i64`"]
    );
    assert_eq!(
        messages("fn g(): int { let e: enum(u8) { A = 255, B } = .B; e as int }"),
        ["`256` is not a value of `u8`"]
    );
}

#[test]
fn arguments_are_values_of_their_parameters() {
    assert_eq!(
        messages("struct S(N: i8) { x: int } fn g(): int { let s = S(-129) { x: 1 }; 0 }"),
        ["`-129` is not a value of `i8`"]
    );
    assert_eq!(
        messages("struct S(N: u8) { x: int } fn g(): int { let s: S(300) = S(300) { x: 1 }; 0 }"),
        ["`300` is not a value of `u8`", "`300` is not a value of `u8`"]
    );
    // Made by generic code: reported where it is written, with the use
    // that gives the value.
    assert_eq!(
        messages(
            "struct S(N: u8) { a: [int; N] } fn bump<N: u8>(s: S(N)): S(N + 1) { S(N + 1) { a: [0; N + 1] } } fn g(): int { let s = S(255) { a: [0; 255] }; let t = bump(s); 0 }"
        ),
        [
            "`256` is not a value of `u8`",
            "`bump<255>` is used here; the errors in it are reported where they are"
        ]
    );
    assert_eq!(
        messages("fn g(): int { let a: [int; true] = [7]; a[0] }"),
        ["expected `i64`, found `bool`"]
    );
    assert_eq!(
        messages(
            "fn f<N: int>(a: [int; N]): [int; N - 1] { [0; N - 1] } fn g(): int { let x: [int; 0] = []; let y = f(x); 0 }"
        ),
        [
            "an array cannot have -1 elements; its length must be a non-negative `int`",
            "`f<0>` is used here; the errors in it are reported where they are"
        ]
    );
    assert_eq!(
        messages("struct S(N: int) { a: [u8; N * N] } fn g(): int { @sizeof(S(4000000000)) }"),
        ["an array cannot have 16000000000000000000 elements; its length must be a non-negative `int`"]
    );
}

#[test]
fn types_that_hold_themselves_have_no_size() {
    assert_eq!(
        messages("struct B(T: type) { c: ?B(?T) } struct A { b: B(int) }"),
        ["`B` contains itself by value, so it has no size; put the inner one behind a reference"]
    );
    // Asked for its size while a constant is computed, before the item's
    // own check.
    assert_eq!(
        messages("struct A { a: B } struct B { b: [A; 1] } const N: int = @sizeof(A);"),
        [
            "`A` contains itself by value, so it has no size; put the inner one behind a reference",
            "`B` contains itself by value, so it has no size; put the inner one behind a reference"
        ]
    );
    assert_eq!(
        messages(
            "struct S(T: type) { p: &T, next: ?&S([T]) } fn g(): int { let x = 5; let s = S(int) { p: &x, next: null }; *s.p }"
        ),
        ["`S(i64)` holds `[i64]` by value, which has no size; put it behind a reference"]
    );
    // Behind a reference, a growing argument is fine.
    assert_eq!(
        messages("struct S(T: type) { x: T, next: ?&S(?T) } fn g(): int { let s = S(int) { x: 1, next: null }; s.x }"),
        Vec::<String>::new()
    );
}

// rule: 12.8.9
#[test]
fn sizes_are_limited() {
    assert_eq!(
        messages("fn g(): int { let x: ?[[[int; 1 << 40]; 1 << 40]; 1 << 40] = null; 0 }"),
        [format!(
            "a value of `?[[[i64; 1099511627776]; 1099511627776]; 1099511627776]` {PAST_SIZE}"
        )]
    );
    // Only reached through a reference: the field's place needs it.
    assert_eq!(
        messages("struct Big { a: [int; 1 << 60], b: [int; 1 << 60], c: int } fn f(b: &Big): int { b.c }"),
        [format!("a value of `Big` {PAST_SIZE}")]
    );
    assert_eq!(
        messages("fn h<T>(): int { @sizeof([T; 1 << 62]) } fn g(): int { h<i64>() }"),
        [
            format!("a value of `[i64; 4611686018427387904]` {PAST_SIZE}"),
            "`h<i64>` is used here; the errors in it are reported where they are".to_string()
        ]
    );
    // A type with a parameter and a concrete part is not concrete.
    assert_eq!(
        messages("fn h<T>(): int { @sizeof([T; 2]) } fn g(): int { h<i64>() }"),
        Vec::<String>::new()
    );
}

// rule: 12.8.8
#[test]
fn generic_growth_is_stopped() {
    assert_eq!(
        messages("fn f<T>(x: T): int { f(&x) } fn g(): int { f(1) }"),
        [
            "`f` uses itself with ever larger types from here: its types nest more than 64 levels deeper than at this use, past hex's limit"
        ]
    );
    assert_eq!(
        messages("fn f<N: int>(): int { f<N + 1>() } fn g(): int { f<0>() }"),
        [
            "`f` uses itself with ever larger arguments from here: it is nested in itself more than 512 times, past hex's limit"
        ]
    );
}

#[test]
fn descriptions_are_one_level_deep_so_any_type_has_one() {
    // A description names the types it mentions without describing them,
    // so a type that reaches ever larger types has one like any other.
    assert_eq!(
        messages(
            "struct Q(N: int) { x: int, next: ?&Q(N + 1) } const K: int = comptime { let i = @typeinfo(Q(0)); 1 };"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(
            "struct P(T: type) { x: T, next: ?&P([T; 2]) } const K: int = comptime { let i = @typeinfo(P(int)); 1 };"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn a_trait_is_not_a_type() {
    assert_eq!(
        messages("trait X(M: int) { fn name(s: &Self): int; } fn call<U: type(X(5))>(u: &U): int { X(5)::name(u) }"),
        ["`X` is not a type"]
    );
}

#[test]
fn nothing_is_computed_with_an_erroneous_type() {
    // The parameter's type has an error, so the argument is not run at
    // compile time as a value of it. Found by the fuzzer.
    assert_eq!(
        messages(
            "trait K(T: typetype) { fn k(s: &Self): int; } struct M {} impl K([f32; 3]) for M { fn k(s: &Self): int { 1 } }"
        ),
        ["cannot find `typetype` in this scope"]
    );
}
