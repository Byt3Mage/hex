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

const S: &str = "struct S { a: List(int), b: List(int) }";

#[test]
fn moved_values_are_not_used_again() {
    assert_eq!(
        move_errors("fn f(v: List(int)): List(int) { let a = v; v }"),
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
        move_errors(&format!("{S} fn f(s: S): List(int) {{ let x = s.a; let y = s.b; x }}")),
        Vec::<String>::new()
    );
    assert_eq!(
        move_errors(&format!("{S} fn f(s: S): S {{ let x = s.a; s }}")),
        ["`s` is used after it was moved"]
    );
    assert_eq!(
        move_errors(&format!(
            "{S} fn f(s: S): S {{ var t = s; let x = t.a; t.a = List::new(); t }}"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        move_errors(&format!(
            "{S} fn f(s: S): S {{ var t = s; let u = t; t.a = List::new(); u }}"
        )),
        ["cannot assign to a part of `t` after `t` was moved"]
    );
}

const PAIR: &str = "struct In { s: int, t: List(int) } struct A { x: int, inner: In }";

// rule: 9.2.7
#[test]
fn vars_are_assigned_field_by_field() {
    let ok = |body: &str| move_errors(&format!("{PAIR} {body}"));
    assert_eq!(
        ok("fn f(): A { var a: A; a.x = 1; a.inner.s = 2; a.inner.t = List::new(); a }"),
        Vec::<String>::new()
    );
    // A field assigned may be read before the rest are.
    assert_eq!(ok("fn f(): int { var a: A; a.x = 1; a.x }"), Vec::<String>::new());
    // A struct inside may be assigned whole.
    assert_eq!(
        ok("fn f(): A { var a: A; a.inner = In { s: 1, t: List::new() }; a.x = 2; a }"),
        Vec::<String>::new()
    );
    // Every way to the read must assign every field.
    assert_eq!(
        ok(
            "fn f(c: bool): A { var a: A; a.x = 1; if c { a.inner.s = 2; a.inner.t = List::new(); return a; } a.inner = In { s: 3, t: List::new() }; a }"
        ),
        Vec::<String>::new()
    );
}

// rule: 9.2.7
#[test]
fn a_value_assigned_in_part_is_not_used_whole() {
    let errors = |body: &str| move_errors(&format!("{PAIR} {body}"));
    let unassigned = ["`a` is used before it is assigned"];
    assert_eq!(errors("fn f(): A { var a: A; a.x = 1; a }"), unassigned);
    assert_eq!(errors("fn f(): In { var a: A; a.inner.s = 1; a.inner }"), unassigned);
    assert_eq!(errors("fn f(): int { var a: A; a.x = 1; a.inner.s }"), unassigned);
    assert_eq!(errors("fn f() { var a: A; a.x = 1; let r = &a; }"), unassigned);
    assert_eq!(
        errors("fn f(c: bool): A { var a: A; a.x = 1; if c { a.inner = In { s: 1, t: List::new() }; } a }"),
        unassigned
    );
    assert_eq!(
        errors(
            "fn f(): A { var a: A; var i = 0; while i < 1 { a.x = 1; a.inner = In { s: 1, t: List::new() }; i += 1; } a }"
        ),
        unassigned
    );
    // A field moved out of a value assigned field by field is gone again.
    assert_eq!(
        errors("fn f(): A { var a: A; a.x = 1; a.inner = In { s: 1, t: List::new() }; let t = a.inner.t; a }"),
        ["`a` is used after it was moved"]
    );
}

// rule: 9.2.7
#[test]
fn generic_instances_assign_field_by_field() {
    let src = "struct P { a: int, b: int }
        fn fill<T>(n: int): T {
            var obj: T;
            comptime for f in @typeinfo(T).struct_type!.fields { @field(obj, f.name) = n; }
            obj
        }
        fn half<T>(n: int): T {
            var obj: T;
            comptime for f in @typeinfo(T).struct_type!.fields { if f.name == \"a\" { @field(obj, f.name) = n; } }
            obj
        }
        pub fn main() { let p: P = fill(1); let q: P = half(2); }";
    assert_eq!(move_errors(src), ["`obj` is used before it is assigned"]);
}

#[test]
fn nothing_moves_out_of_references_or_elements() {
    assert_eq!(
        move_errors(&format!("{S} fn f(s: &S): List(int) {{ s.a }}")),
        ["cannot move out of a value behind a reference; take it with `@take`, `@replace` or `@swap`"]
    );
    assert_eq!(
        move_errors("fn f(v: [List(int); 2]): List(int) { v[0] }"),
        ["cannot move an element out of an array or `List`; take it with `@take`, `@replace` or `@swap`"]
    );
    // `for` and `++` take the arrays whole and hand out each element once.
    assert_eq!(
        move_errors(
            "fn f(a: [List(int); 1], b: [List(int); 1]): [List(int); 2] { for v in a ++ [List::new()] { } b ++ [List::new()] }"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn loops_branches_and_closures_carry_moves() {
    assert_eq!(
        move_errors("fn f(v: List(int)) { var i = 0; while i < 2 { let w = v; i += 1; } }"),
        ["`v` is used after it was moved"]
    );
    assert_eq!(
        move_errors("fn f(v: List(int), c: bool): List(int) { if c { let w = v; } v }"),
        ["`v` is used after it was moved"]
    );
    assert_eq!(
        move_errors("fn f(v: List(int)): List(int) { let c = || v.len(); v }"),
        ["`v` is used after it was moved"]
    );
}

#[test]
fn union_reads_and_generics_move_by_their_types() {
    assert_eq!(
        move_errors("union U { v: List(int), n: int } fn f(u: U): ?List(int) { let a = u.v; let b = u.n; a }"),
        ["`u` is used after it was moved"]
    );
    // `T` is move-only inside `dup`, as it is checked on its own, though
    // the instance where it is `int` copies it.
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

// rule: 6.3.6, 10.2.3
#[test]
fn generic_functions_are_checked_without_an_instance() {
    // Nothing calls any of these, so only checking each generic body on its
    // own finds the errors: a function, a method of a generic impl, a trait's
    // default method, and a closure inside a generic function.
    assert_eq!(
        move_errors("fn dup<T>(x: T): T { let a = x; x }"),
        ["`x` is used after it was moved"]
    );
    assert_eq!(
        move_errors("struct B(T: type) { v: T } impl<T> B(T) { fn twice(b: Self): Self { let a = b; b } }"),
        ["`b` is used after it was moved"]
    );
    assert_eq!(
        move_errors("trait Tr { fn keep(s: Self): Self { let a = s; s } }"),
        ["`s` is used after it was moved"]
    );
    assert_eq!(
        move_errors("fn hold<T>(x: T) { let f = |y: T| { let a = y; y }; }"),
        ["`y` is used after it was moved"]
    );
    // A `Copy` bound makes `T` copy, and an error found both in an instance
    // and on its own is reported once.
    assert_eq!(
        move_errors("fn two<T: type(Copy)>(x: T): T { let a = x; x }"),
        Vec::<String>::new()
    );
    assert_eq!(
        move_errors("fn dup<T>(x: T): T { let a = x; x } fn main(): int { dup(1) }"),
        ["`x` is used after it was moved"]
    );
    // Bodies that need what only an instance knows still lower: trait calls
    // through bounds, sizes, value parameters, array lengths and computed
    // values.
    let fine = "fn eq<T: type(Eq)>(a: T, b: T): bool { a == b }
                fn size<T>(): int { @sizeof(T) + @alignof(T) }
                fn first<T: type(Copy), N: int>(a: [T; N]): T { let b = [a[0]; N]; let c = a ++ b; c[0] }
                fn name<T>(): &str { @typename(T) }
                fn count<N: int>(): int { N }";
    assert_eq!(move_errors(fine), Vec::<String>::new());
}

// rule: 10.2.3
#[test]
fn comptime_regions_in_generic_functions_may_touch_what_they_name() {
    // Each region exists only per instance. Around it, the locals it names
    // may have been read, moved or assigned there; the others are checked.
    let copy = "comptime if T is type(Copy)";
    assert_eq!(
        move_errors(&format!(
            "fn f<T>(x: T, y: T): T {{ let a = y; {copy} {{ let b = x; }} y }}"
        )),
        ["`y` is used after it was moved"]
    );
    // The region may give `x` its value back after the move.
    assert_eq!(
        move_errors(&format!(
            "fn f<T>(x: T, y: T): T {{ var z = x; let a = z; {copy} {{ z = y; }} else {{ z = y; }} z }}"
        )),
        Vec::<String>::new()
    );
    // A `let` assigned only in the regions is not reported, before or after.
    assert_eq!(
        move_errors(&format!(
            "fn f<T>(): int {{ let n: int; {copy} {{ n = 1; }} else {{ n = 2; }} n }}"
        )),
        Vec::<String>::new()
    );
    // A region that returns leaves the code after it checked as usual.
    assert_eq!(
        move_errors(&format!("fn f<T>(x: T): T {{ {copy} {{ return x; }} let a = x; x }}")),
        ["`x` is used after it was moved"]
    );
    // A `comptime for` over the parameters is a region too.
    assert_eq!(
        move_errors(
            "fn f<T>(x: T, y: T): T { let a = y; comptime for f in @typeinfo(T).struct_type!.fields { let b = x; } y }"
        ),
        ["`y` is used after it was moved"]
    );
}

#[test]
fn every_generic_function_of_core_checks_on_its_own() {
    use crate::{resolve::DefKind, sema::items};
    let (mut db, _) = app("fn main() {}");
    let core = db.core_package();
    for def in db.package_items(core).defs.clone() {
        let generic = (db.def(def).kind == DefKind::Fn)
            && crate::mir::mono::has_body(&mut db, def)
            && !items::identity_args(&mut db, def).is_empty();
        if generic {
            let errors = crate::mir::moves::check_generic(&mut db, def);
            let name = crate::sema::display::def_name(&db, def);
            assert!(errors.is_empty(), "`{name}`: {errors:?}");
        }
    }
}

#[test]
fn code_run_at_compile_time_is_checked_before_it_runs() {
    // A constant read only in a type is computed while the signature is
    // checked, before anything is lowered for the back end.
    assert_eq!(
        move_errors(
            "const N: int = { let v: List(int) = List::new(); let a = v; v.len() + 2 };
             fn f(x: [int; N]) {}"
        ),
        ["`v` is used after it was moved"]
    );
    // So is an expression after `comptime`.
    assert_eq!(
        move_errors("fn f(): int { comptime { let v: List(int) = List::new(); let a = v; v.len() } }"),
        ["`v` is used after it was moved"]
    );
    // A constant with parameters is checked on its own, used or not.
    assert_eq!(
        move_errors("const Count(T: type): int = { let v: List(T) = List::new(); let a = v; v.len() };"),
        ["`v` is used after it was moved"]
    );
}

#[test]
fn reads_of_constants_move_by_the_instances_type() {
    // Whether `T::LOW` is copied is known only per instance: `i8` is `Copy`.
    assert_eq!(
        move_errors(
            "trait Low { const LOW: Self; }
             impl Low for i8 { const LOW: i8 = -128; }
             const Least(T: type(Low)): T = T::LOW;
             fn f(): int { Least(i8) as int }"
        ),
        Vec::<String>::new()
    );
}
