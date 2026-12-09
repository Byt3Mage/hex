//! Tests of the typed tree the checker builds, read as text (`thir_fmt`):
//! how each piece of sugar is expanded, so lowering sees only core nodes.

use super::super::test_support::{app, errors, item};

/// The typed tree of `fn f` in `src`, which must check without errors.
fn tree(src: &str) -> String {
    assert_eq!(errors(src), Vec::<String>::new(), "{src}");
    let (mut db, package) = app(src);
    let f = item(&mut db, package, "f");
    let thir = db.typed_body(f);
    super::super::thir_fmt::body(&mut db, &thir)
}

#[test]
fn while_is_a_loop_that_breaks_when_its_condition_fails() {
    assert_eq!(
        tree("fn f(n: int) { var i = 0; while i < n { i += 1; } }"),
        "n: i64
var i: i64
(params n) {(let i 0) (loop 'L0 (if (< i n) {(+= i 1)} (break 'L0)))}
"
    );
}

#[test]
fn for_over_a_range_calls_next_on_its_iterator() {
    assert_eq!(
        tree("fn f(n: int): int { var s = 0; for i in 0..n { s += i; } s }"),
        "n: i64
var s: i64
var $2: RangeIter(i64)
i: i64
(params n) {(let s 0) {(let $2 (call Range(i64)::into_iter Range(i64) {start: 0, end: n})) \
(loop 'L0 (if (let (! i) (call RangeIter(i64)::next (&mut $2))) {(+= s i)} (break 'L0)))} s}
"
    );
}

#[test]
fn for_over_a_reference_iterates_what_iter_gives() {
    assert_eq!(
        tree("fn f(a: &[int; 3]): int { var s = 0; for x in a { s += *x; } s }"),
        "a: &[i64; 3]
var s: i64
var $2: SliceIter(i64)
x: &i64
(params a) {(let s 0) {(let $2 (call [i64; 3]::iter a)) \
(loop 'L0 (if (let (! x) (call SliceIter(i64)::next (&mut $2))) {(+= s (* x))} (break 'L0)))} s}
"
    );
}

#[test]
fn counted_ranges_read_their_start_once() {
    assert_eq!(
        tree("fn f(a: &[int]): int { let r = 2..+3; let s = &a[1..+2]; s.len() }"),
        "a: &[i64]
$1: i64
r: Range(i64)
$3: i64
s: &[i64]
(params a) {(let r {(let $1 2) Range(i64) {start: $1, end: (+ $1 3)}}) \
(let s {(let $3 1) (&[..] (* a) $3 (+ $3 2))}) (call @slice_len s)}
"
    );
}

#[test]
fn methods_take_their_receiver_as_an_argument() {
    assert_eq!(
        tree("struct P { x: int } impl P { fn get(p: &Self): int { p.x } } fn f(p: P): int { p.get() }"),
        "p: P
(params p) {(call get (& p))}
"
    );
    assert_eq!(
        tree("struct P { x: int } fn f(p: ?P): ?int { p?.x }"),
        "p: ?P
(params p) {(?. p (. chained x))}
"
    );
}

#[test]
fn comptime_for_is_one_loop_per_item() {
    assert_eq!(
        tree("fn f(): int { var n = 0; comptime for i in 0..2 { if i == 1 { continue; } n += i; } n }"),
        "var n: i64
(params) {(let n 0) (loop 'L0 {(loop 'L1 {{(if (== static 1) {(break 'L1)}) (+= n static)} (break 'L1)}) \
(loop 'L2 {{(if (== static 1) {(break 'L2)}) (+= n static)} (break 'L2)}) (break 'L0)}) n}
"
    );
}

#[test]
fn associated_constants_are_chosen_later_or_now() {
    // A trait's constant on a parameter waits for the impl; an inherent
    // impl's constant is that impl's.
    assert_eq!(
        tree(
            "trait K { const N: int; } struct G(T: type) {} impl<T> G(T) { const M: int = 2; }
             fn f<T: type(K)>(): int { T::N + G(int)::M }"
        ),
        "(params) {(+ T::N (impl M))}\n"
    );
}
