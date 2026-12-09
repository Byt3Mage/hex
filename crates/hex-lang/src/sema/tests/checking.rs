//! Checking bodies: calls with comptime arguments, coercions, patterns
//! and exhaustiveness, each case one that once crashed the compiler, gave
//! a wrong program, or rejected a well-formed one.

use crate::sema::test_support::app;

/// Every error of `src`, of any kind, as messages, in source order.
fn messages(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    db.diagnostics(package)
        .into_iter()
        .map(|diagnostic| diagnostic.kind.to_string())
        .collect()
}

#[test]
fn a_failed_comptime_argument_is_the_error_value() {
    // Each failure is reported once: the argument stands for its error,
    // not for a zero that other checks then disagree with.
    assert_eq!(
        messages(
            "fn zeros(comptime N: int): [int; N] { [0; N] } fn take(a: [int; 3]): int { a[0] }
             fn g(): int { let b: [int; 0] = zeros(1 / 0); take(zeros(9223372036854775807 + 1)) }"
        ),
        [
            "`1 / 0` has no value here: `1 / 0` divides by zero or overflows",
            "`9223372036854775808` is not a value of `i64`"
        ]
    );
    // A wrong number of arguments leaves `N` the error value, so the
    // length it gives is not reported again.
    assert_eq!(
        messages("fn zeros(comptime N: int): [int; N] { [0; N] } fn g(): [int; 3] { zeros(1, 2) }"),
        ["this call takes 1 argument(s) but 2 were given"]
    );
}

#[test]
fn a_comptime_first_parameter_takes_no_receiver() {
    // Once an overflow in the compiler.
    assert_eq!(
        messages(
            "struct S { x: int } impl S { fn f(comptime n: int, s: &Self): int { s.x + n } } fn g(s: S): int { s.f(&s) }"
        ),
        ["`f` takes its first parameter at compile time, so it cannot be called as a method"]
    );
}

#[test]
fn trait_methods_take_comptime_arguments() {
    assert_eq!(
        messages(
            "trait T { fn f(self: &Self, n: int, U: type): int; }
             struct S { x: int }
             impl T for S { fn f(self: &Self, n: int, U: type): int { self.x + n + @sizeof(U) } }
             fn g(s: S): int { s.f(2, int) + T::f(&s, 2, bool) + S::f(&s, 2, i8) }"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn coercions_unify_value_arguments() {
    // `N` is still a variable bound to 3 when `&S` meets `&any(Tr(N))`.
    assert_eq!(
        messages(
            "trait Tr(N: int) { fn get(x: &Self): int; }
             struct S { v: int }
             impl Tr(3) for S { fn get(x: &Self): int { x.v } }
             fn f(comptime N: int, x: &any(Tr(N))): int { x.get() + N }
             fn g(): int { let s = S { v: 2 }; f(3, &s) }"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn a_pattern_of_another_type_stands_for_its_error() {
    // Once an out-of-bounds index in the exhaustiveness check, which read
    // the pattern's fields as the scrutinee's.
    assert_eq!(
        messages(
            "struct P { a: int, b: int, c: int } struct Q { z: int }
             union U { a: int, b: bool, c: int } union V { x: int }
             fn f(q: Q): int { match q { P { a, b, c } => a, } }
             fn g(v: V): int { match v { U { c: n } => n, } }
             fn h(q: ?Q): int { match q { P { a, b, c }! => a, null => 0 } }"
        ),
        [
            "expected `Q`, found `P`",
            "expected `V`, found `U`",
            "expected `Q`, found `P`"
        ]
    );
    // A union pattern naming a field the union lacks is that one error.
    assert_eq!(
        messages("union E { a: int, b } fn k(e: E): int { match e { .{ c: x } => x, _ => 0 } }"),
        ["no field `c` on `E`"]
    );
    assert_eq!(
        messages("union E { a: int, b } fn k(e: E): int { match e { .b => 0, _ => 1 } }"),
        ["expected an enum, found `E`"]
    );
}

#[test]
fn arms_lost_to_a_parse_error_are_not_reported_missing() {
    assert_eq!(
        messages("fn f(x: bool): int { match x { true => 1 + , false => 0 } }"),
        ["expected expression, found `,`"]
    );
    assert!(
        !messages("union E { a: int, b } fn m(e: E): int { match e { .{ a: (p, q) } => p, _ => 0 } }")
            .iter()
            .any(|message| message.contains("does not cover"))
    );
}
