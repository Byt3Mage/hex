//! Tests of compile-time code inside bodies: `comptime` values, `comptime
//! if`, `comptime for`, `is`, the special builtins `@field`, `@typeof`,
//! `@tag` and `@tagname`, comptime arguments computed from generic
//! parameters, and `where` predicates. Programs that compile are run by the
//! interpreter through `probe`; the others give their error messages.

use super::super::{Machine, memory::word};
use crate::{
    mir::instance::Instance,
    sema::test_support::{app, item},
};

/// The error messages of `src`, in source order.
fn errors(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
}

/// The integer `probe` in `src` returns; `src` must compile.
fn int(src: &str) -> i64 {
    let (mut db, package) = app(src);
    let found: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(found, Vec::<String>::new(), "{src}");
    let def = item(&mut db, package, "probe");
    let id = db.instances.intern(Instance::plain(def));
    let mut machine = Machine::new(&mut db);
    let bytes = machine
        .call(id, Vec::new())
        .unwrap_or_else(|e| panic!("{src}: {}", e.kind));
    word(&bytes) as i64
}

/// A struct with three `int` fields, for reflection.
const POINT: &str = "struct P { pub a: int, pub b: int, pub c: int }";

#[test]
fn comptime_values_are_computed_once_and_read_as_constants() {
    assert_eq!(
        int("fn fib(n: int): int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
             fn probe(): int { comptime fib(10) }"),
        55
    );
    assert_eq!(
        int("fn probe(): int { comptime { var n = 0; for i in 0..5 { n += i; } n } }"),
        10
    );
    // A value that depends on a generic parameter is computed per instance.
    assert_eq!(
        int(&format!(
            "{POINT}
             fn count<T>(): int {{ comptime {{ var n = 0; for f in @typeinfo(T).struct_type!.fields {{ n += 1; }} n }} }}
             fn probe(): int {{ count<P>() * 10 + count<struct {{ int }}>() }}"
        )),
        31
    );
    assert_eq!(
        errors("fn probe(x: int): int { comptime x }"),
        ["`x` is known only at run time, but this is computed at compile time"]
    );
    assert_eq!(
        errors("fn f(): int { comptime (1 / 0) }"),
        ["division by zero at compile time"]
    );
}

#[test]
fn comptime_if_checks_only_the_branch_it_takes() {
    assert_eq!(int("fn probe(): int { comptime if 1 < 2 { 10 } else { 20 } }"), 10);
    assert_eq!(
        int("fn probe(): int { comptime if false { 1 } else if true { 2 } else { 3 } }"),
        2
    );
    // The branch not taken is never checked.
    assert_eq!(
        int("fn probe(): int { comptime if false { let x: int = \"text\"; } 4 }"),
        4
    );
    // A condition that depends on a generic parameter is decided for each
    // instance, and each instance checks only its own branch.
    assert_eq!(
        int(
            "fn pick<T>(x: &T): int { comptime if T is type(Copy) { 1 } else { x.missing } }
             fn probe(): int { pick(&5) * 10 + pick(&true) }"
        ),
        11
    );
    assert_eq!(
        errors(
            "fn pick<T>(x: &T): int { comptime if T is type(Copy) { 1 } else { x.missing } }
             fn main() { let s = String::new(); pick(&s); }"
        ),
        [
            "no field `missing` on `String`",
            "`pick<String>` is used here; the errors in it are reported where they are",
        ]
    );
    assert_eq!(
        errors("fn f<T>() { let v = comptime if T is type(Copy) { 1 } else { 2 }; }"),
        ["this `comptime if` depends on generic parameters, so its type must come from context; add a type annotation"]
    );
    assert_eq!(
        errors("fn f(x: ?int) { comptime if let v! = x {} }"),
        ["`comptime if` takes a `bool` condition, not `let`"]
    );
}

#[test]
fn comptime_for_unrolls_its_body_per_item() {
    assert_eq!(
        int("fn probe(): int { var n = 0; comptime for i in 0..4 { n += i; } n }"),
        6
    );
    assert_eq!(
        int("fn probe(): int {
                 var n = 0;
                 comptime for i in 0..10 { if i == 3 { continue; } if i == 6 { break; } n += i; }
                 n
             }"),
        12
    );
    assert_eq!(
        int("const XS: [int; 3] = [5, 6, 7];
             fn probe(): int { var n = 0; comptime for x in XS { n += x; } comptime for _ in &XS { n += 100; } n }"),
        318
    );
    // A closure waiting for its parameter's type is checked with the
    // item of the copy it is written in.
    assert_eq!(
        int("fn probe(): int { var n = 1; comptime for i in 0..3 { let add = |x| x + (i * 10); n = add(n); } n }"),
        31
    );
    // Each iteration is checked with its own item, so `v` has a
    // different type in each.
    assert_eq!(
        int("struct Q { pub n: int, pub flag: bool }
             fn probe(): int {
                 let q = Q { n: 1, flag: true };
                 var total = 0;
                 comptime for f in @typeinfo(Q).struct_type!.fields {
                     let v = @field(q, f);
                     total += @typename(@typeof(v)).len();
                 }
                 total
             }"),
        7
    );
    // A closure made in each iteration sees that iteration's item.
    assert_eq!(
        int("fn probe(): int { var n = 0; comptime for i in 0..2 { let f = |x: int| x + i; n += f(1); } n }"),
        3
    );
    // A closure inside code checked per instance belongs to that instance.
    assert_eq!(
        int(
            "fn apply<T>(x: T): int { comptime if T is type(Copy) { let f = |y: T| 1; f(x) } else { 0 } }
             fn probe(): int { apply(3) + apply(String::new()) }"
        ),
        1
    );
    // Items that depend on a generic parameter unroll for each instance.
    assert_eq!(
        int(&format!(
            "{POINT}
             fn sum<T>(x: &T): int {{
                 var total = 0;
                 comptime for f in @typeinfo(T).struct_type!.fields {{ total += @field(x, f); }}
                 total
             }}
             fn probe(): int {{ sum(&P {{ a: 1, b: 20, c: 300 }}) }}"
        )),
        321
    );
    assert_eq!(
        errors("fn f() { comptime for var i in 0..2 {} }"),
        ["a `comptime for` binds each item to one immutable name or `_`"]
    );
    assert_eq!(
        errors("fn f() { comptime for c in \"ab\" {} }"),
        ["`comptime for` iterates arrays, slices and integer ranges, not `&str`"]
    );
}

#[test]
fn types_computed_at_compile_time_are_written_as_types() {
    // A `comptime for` item that holds a type is a type in the body.
    assert_eq!(
        int(
            "fn probe(): int { var n = 0; comptime for T in [i8, i64] { let v: [T; 2] = [2 as T, 3 as T]; n += @sizeof(T) * (v[1] as int); } n }"
        ),
        27
    );
    // So is any expression computed at compile time that gives a type.
    assert_eq!(
        int("const TS: [type; 2] = [i8, i64];
             fn probe(): int { let v: ?TS[1] = 7; v! }"),
        7
    );
    // In a region checked per instance, a type may depend on the generic
    // parameters.
    assert_eq!(
        int("fn h<T>(): int { var n = 0; comptime for U in [T, i8] { let u: [U; 2] = [1 as U, 2 as U]; n += @sizeof(@typeof(u)); } n }
             fn probe(): int { h<i32>() }"),
        10
    );
    // Outside one, nothing knows it until an instance does.
    assert_eq!(
        errors("fn bad<T>(): int { let y: [T, int][0] = 0; 0 }"),
        [
            "`[T, int][0]` is a type computed from generic parameters, known only for each instance; write it inside a `comptime if`, `comptime for` or `comptime match` over them"
        ]
    );
    // It is computed at compile time, so it cannot use run-time values.
    assert_eq!(
        errors("fn probe(): int { let t = 1; let y: [int, i8][t] = 0; 0 }"),
        ["`t` is known only at run time, but this is computed at compile time"]
    );
}

#[test]
fn is_tests_constraints_at_compile_time() {
    assert_eq!(
        int("const Num: type = type(Eq, Ord);
             fn kind<T>(): int { comptime if T is Num { 1 } else { 0 } }
             struct S {}
             fn probe(): int { kind<int>() * 10 + kind<S>() }"),
        10
    );
    assert_eq!(
        errors("fn f(): bool { int is type(Copy) }"),
        ["`is` can only be used in code that runs at compile time, such as `comptime if` or `where`"]
    );
    assert_eq!(
        errors("fn f(): bool { comptime (int is u8) }"),
        ["`u8` is not a constraint; `is` tests a type against `type(...)`"]
    );
}

#[test]
fn field_reads_the_field_a_field_value_names() {
    assert_eq!(
        int(&format!(
            "{POINT} fn probe(): int {{ let p = P {{ a: 1, b: 2, c: 3 }}; @field(p, Field::def(\"b\", int)) }}"
        )),
        2
    );
    // Through references, and as a place.
    assert_eq!(
        int(&format!(
            "{POINT} fn probe(): int {{ var p = P {{ a: 1, b: 2, c: 3 }}; let r = &mut p; @field(r, Field::def(\"c\", int)) = 9; p.c }}"
        )),
        9
    );
    // A union field reads as an optional, as `u.a` does.
    assert_eq!(
        int("union U { a: int, b } fn probe(): int { let u: U = .{ a: 4 }; @field(u, Field::def(\"a\", int))! }"),
        4
    );
    assert_eq!(
        errors(&format!(
            "{POINT} fn f(p: P): int {{ @field(p, Field::def(\"d\", int)) }}"
        )),
        ["no field `d` on `P`"]
    );
    assert_eq!(
        errors("fn f<T>(x: &T): int { @field(x, @typename(T)) }"),
        ["expected `Field`, found `&str`"]
    );
    // A `Field` that depends on generic parameters is found per instance.
    assert_eq!(
        int(&format!(
            "{POINT} fn get<T>(x: &T, comptime f: Field): int {{ @field(x, f) }}
             fn probe(): int {{ let p = P {{ a: 1, b: 2, c: 3 }}; get(&p, Field::def(\"c\", int)) }}"
        )),
        3
    );
}

#[test]
fn typeof_gives_the_type_without_evaluating() {
    assert_eq!(
        int("fn probe(): int { let x: u8 = 3; let y: @typeof(x) = 4; (x + y) as int }"),
        7
    );
    assert_eq!(
        int("fn probe(): int { let x = 1; comptime if @typeof(x) is type(Copy) { 1 } else { 0 } }"),
        1
    );
    // The operand is never evaluated, so nothing moves.
    assert_eq!(
        int("fn probe(): int { let s = String::new(); let t: @typeof(s) = String::new(); let u = s; t.len() }"),
        0
    );
    assert_eq!(
        errors("fn f(x: int): @typeof(x) { x }"),
        ["`@typeof` can only be used inside a body"]
    );
    assert_eq!(
        errors("fn f(x: int) { let t = @typeof(x); }"),
        [
            "`@typeof(x)` gives a type, which exists only at compile time; use it in a type, a constant or a function that returns `type`"
        ]
    );
}

#[test]
fn tag_and_tagname_read_the_active_variant() {
    let union = "union U { a: int, b, c: bool }";
    assert_eq!(
        int(&format!(
            "{union} fn probe(): int {{ let u: U = .{{ c: true }}; @tag(u) }}"
        )),
        2
    );
    assert_eq!(
        int(&format!(
            "{union} fn probe(): int {{ let u: U = .{{ b }}; let r = &u; if @tagname(r) == \"b\" {{ 1 }} else {{ 0 }} }}"
        )),
        1
    );
    // Through any number of references.
    assert_eq!(
        int(&format!(
            "{union} fn probe(): int {{ let u: U = .{{ c: true }}; let r = &u; let rr = &r; @tag(rr) }}"
        )),
        2
    );
    // A plain enum's name, by its value; its value is read with `as`.
    let color = "enum Color { Red, Green = 5, Blue }";
    assert_eq!(
        int(&format!(
            "{color} fn probe(): int {{ @tagname(Color::Green).len() + (Color::Blue as int) }}"
        )),
        11
    );
    assert_eq!(
        errors(&format!("{color} fn f(): int {{ @tag(Color::Blue) }}")),
        ["`@tag` needs a union, not `Color`"]
    );
    assert_eq!(
        errors("fn f(): int { @tagname(3).len() }"),
        ["`@tagname` needs a union or a plain enum, not `{integer}`"]
    );
}

#[test]
fn comptime_arguments_can_depend_on_generic_parameters() {
    let count = "fn count(comptime info: TypeInfo): int { var n = 0; comptime for f in info.struct_type!.fields { n += 1; } n }";
    assert_eq!(
        int(&format!(
            "{POINT} {count} fn fields<T>(): int {{ count(@typeinfo(T)) }} fn probe(): int {{ fields<P>() }}"
        )),
        3
    );
    // A number computed by a call, here from a generic parameter.
    let zeros = "fn zeros(comptime N: int): [int; N] { [0; N] }";
    assert_eq!(
        int(&format!(
            "{zeros} fn three(): int {{ 3 }} fn probe(): int {{ var n = 0; for x in zeros(three()) {{ n += 1; }} n }}"
        )),
        3
    );
    // The item of a `comptime for` is a value known at compile time.
    assert_eq!(
        int(&format!(
            "{zeros} fn probe(): int {{ var n = 0; comptime for i in 1..3 {{ for x in zeros(i) {{ n += 1; }} }} n }}"
        )),
        3
    );
    assert_eq!(
        int(&format!(
            "{POINT} {zeros} {count}
             fn per<T>(): int {{ var n = 0; for x in zeros(count(@typeinfo(T))) {{ n += 1; }} n }}
             fn probe(): int {{ per<P>() }}"
        )),
        3
    );
}

#[test]
fn computed_values_inside_opaque_terms_are_computed_too() {
    // `@sizeof(T)` under a division is computed for the instance, whether
    // `T` is inferred or given, and a generic caller's length is the
    // callee's with its own `T` put in.
    let half = "fn half<T: type(Copy)>(x: T): [T; (@sizeof(T) / 2)] { [x; (@sizeof(T) / 2)] }";
    assert_eq!(
        int(&format!(
            "{half} fn probe(): int {{ let a: [int; 4] = half(7); let b: [i32; 2] = half<i32>(5 as i32); a.len() + b.len() }}"
        )),
        6
    );
    assert_eq!(
        int(&format!(
            "{half} fn again<T: type(Copy)>(x: T): [T; (@sizeof(T) / 2)] {{ half(x) }}
             fn probe(): int {{ let a: [u8; 0] = again(5 as u8); let b: [int; 4] = again(1); a.len() + b.len() }}"
        )),
        4
    );
    // A comptime argument is lowered as a length is, so a caller's
    // computed argument fills the callee's length to the caller's own.
    assert_eq!(
        int("fn g<T: type(Copy)>(comptime N: int, x: T): [T; N + 1] { [x; N + 1] }
             fn h<T: type(Copy)>(x: T): [T; ((@sizeof(T) / 3) + 1)] { g((@sizeof(T) / 3), x) }
             fn three(): int { 3 }
             fn probe(): int { let a: [int; 3] = h(7); let b: [int; 5] = g(three() + 1, 7); a.len() + b.len() }"),
        8
    );
    // A comptime parameter takes its value only from the call's
    // arguments: the explicit arguments give the `<...>` parameters alone.
    assert_eq!(
        int("fn g<T: type(Copy)>(comptime N: int, x: T): [T; N] { [x; N] }
             fn three(): int { 3 }
             fn probe(): int { let a: [int; 3] = g<int>(3, 7); let b: [int; 3] = g<int>(three(), 7); a.len() + b.len() }"),
        6
    );
    assert_eq!(
        errors(
            "fn g<T: type(Copy)>(comptime N: int, x: T): [T; N] { [x; N] }
             fn main(): int { let a = g<int, 3>(3, 7); 0 }"
        ),
        ["`g` takes 1 generic argument(s) but 2 were given"]
    );
    // Dividing by a size that is zero is reported where it is written.
    assert_eq!(
        errors(
            "struct E {} fn per<T>(): int { let a: [int; (8 / @sizeof(T))] = [0; (8 / @sizeof(T))]; a.len() }
             fn main(): int { per<E>() }"
        ),
        [
            "`8 / @sizeof(T)` has no value here: `8 / 0` divides by zero or overflows",
            "`per<E>` is used here; the errors in it are reported where they are",
        ]
    );
}

#[test]
fn types_compare_at_compile_time() {
    let kind = "fn kind<T>(x: T): int { comptime if T == int { 1 } else if T != List(T) { 2 } else { 3 } }";
    assert_eq!(
        int(&format!("{kind} fn probe(): int {{ (kind(5) * 10) + kind(true) }}")),
        12
    );
    // Arguments are part of the type, and a bound plays no part.
    assert_eq!(
        int("fn same<A: type(Copy), B>(a: A, b: B): bool { comptime (A == B) }
             fn probe(): int { var n = 0; if same(1, 2) { n += 1; } if same(1, 2 as i32) { n += 10; } n }"),
        1
    );
    assert_eq!(
        int("fn wraps<T>(x: T): bool { comptime (List(T) == List(int)) }
             fn probe(): int { match wraps(1) and not wraps(true) { true => 1, false => 0 } }"),
        1
    );
    let other = "fn other<T>(x: T): int where T != void { 1 }";
    assert_eq!(int(&format!("{other} fn probe(): int {{ other(4) }}")), 1);
    assert_eq!(
        errors(&format!("{other} fn f(): int {{ other({{}}) }}")),
        ["`where T != void` does not hold for T = void"]
    );
    // Types are values only at compile time, and have no order.
    assert_eq!(
        errors("fn f<T>(x: T): bool { T == int }"),
        [
            "`T` is a type, which cannot be used as a value here",
            "`int` is a type, which cannot be used as a value here"
        ]
    );
    assert_eq!(
        errors("fn f<T>(x: T): bool { comptime (T == 1) }"),
        ["expected `type`, found `{integer}`"]
    );
}

#[test]
fn where_predicates_are_checked_for_each_set_of_arguments() {
    let half = "fn half(comptime N: int): int where N % 2 == 0 { N / 2 }";
    assert_eq!(int(&format!("{half} fn probe(): int {{ half(8) }}")), 4);
    assert_eq!(
        errors(&format!("{half} fn f(): int {{ half(3) }}")),
        ["`where N % 2 == 0` does not hold for N = 3"]
    );
    // Arguments that depend on a caller's parameters are checked for each
    // instance of the caller, at the call.
    assert_eq!(
        errors(
            "fn copy<T>(x: T): T where T is type(Copy) { x }
             fn pass<T>(x: T): T { copy(x) }
             fn main() { pass(1); pass(String::new()); }"
        ),
        ["`where T is type(Copy)` does not hold for T = String"]
    );
    // A struct's predicates hold for every type written with it.
    assert_eq!(
        errors("struct Grid(N: int) where N > 0 { cells: [int; N] } fn f(g: Grid(0)) {} fn h(g: Grid(2)) {}"),
        ["`where N > 0` does not hold for N = 0"]
    );
    // An impl's predicates are checked for each use of its functions.
    assert_eq!(
        errors(
            "struct W(T: type) { x: T }
             impl<T> W(T) where T is type(Copy) { fn size(w: &Self): int { 1 } }
             fn main() { let a = W(int) { x: 1 }; a.size(); let b = W(String) { x: String::new() }; b.size(); }"
        ),
        ["`where T is type(Copy)` does not hold for T = String"]
    );
    // A predicate is never a fact about the parameters: `T` stays
    // move-only in the body.
    assert_eq!(
        errors("fn dup<T>(x: T): T where T is type(Copy) { let y = x; x } fn main() { dup(1); }"),
        ["`x` is used after it was moved"]
    );
}

#[test]
fn a_value_in_a_type_that_fails_once_known_is_reported_where_it_is_written() {
    assert_eq!(
        errors(
            "fn split(comptime N: int, comptime D: int): int { let a: [u8; N / D] = [0; N / D]; 1 }
             fn main() { split(4, 0); }"
        ),
        [
            "`N / D` has no value here: `4 / 0` divides by zero or overflows",
            "`split(4, 0)` is used here; the errors in it are reported where they are",
        ]
    );
}
