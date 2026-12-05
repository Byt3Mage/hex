//! Tests of `type` values: type functions and constants of type `type`
//! used in types, type functions over generic parameters, and the rule
//! that types exist only at compile time.

use crate::sema::{
    display,
    test_support::{app, probe},
};

/// How `probe`'s parameter types in `src` are written.
fn shown(src: &str) -> Vec<String> {
    let (mut db, package, tys) = probe(src);
    let errors: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new(), "{src}");
    tys.iter().map(|&ty| display::show(&mut db, ty)).collect()
}

fn errors(src: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
}

#[test]
fn type_functions_and_type_constants_give_types() {
    assert_eq!(
        shown(
            "fn Pair(T: type): type { struct { a: T, b: T } }
             fn Arr(T: type, comptime n: int): type { [T; n] }
             fn Pick(comptime wide: bool): type { if wide { u64 } else { u8 } }
             const Id: type = u16;
             const Four: type = [u8; 4];
             fn probe(a: Pair(int), b: Arr(u8, 3), c: Pick(true), d: Pick(false), e: Id, f: Four) {}"
        ),
        ["struct { a: i64, b: i64 }", "[u8; 3]", "u64", "u8", "u16", "[u8; 4]"]
    );
    // The same call gives the same type.
    let (_, _, tys) = probe("fn Pair(T: type): type { struct { a: T, b: T } } fn probe(a: Pair(int), b: Pair(int)) {}");
    assert_eq!(tys[0], tys[1]);
}

#[test]
fn type_functions_compose_over_generic_parameters() {
    assert_eq!(
        shown(
            "fn Pair(T: type): type { struct { a: T, b: T } }
             fn Twice(T: type): type { Pair(Pair(T)) }
             fn probe(x: Twice(u8)) {}"
        ),
        ["struct { a: struct { a: u8, b: u8 }, b: struct { a: u8, b: u8 } }"]
    );
    // In a generic signature the call waits for its argument.
    assert_eq!(
        errors(
            "fn Pair(T: type): type { struct { a: T, b: T } }
             fn same<T>(p: Pair(T)): Pair(T) { p }
             fn f(): int { let p: Pair(int) = .{ a: 1, b: 2 }; same<int>(p).b }"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn types_exist_only_at_compile_time() {
    let at_run_time = |what: &str| {
        format!(
            "`{what}` gives a type, which exists only at compile time; use it in a type, a constant or a function that returns `type`"
        )
    };
    assert_eq!(
        errors("fn Pair(T: type): type { struct { a: T, b: T } } fn f(): int { let t = Pair(int); 0 }"),
        [at_run_time("Pair(int)")]
    );
    assert_eq!(
        errors("const Id: type = u16; fn f(): int { let t = Id; 0 }"),
        [at_run_time("Id")]
    );
    assert_eq!(
        errors("fn f(): int { let t = u8; 0 }"),
        ["`u8` is a type, which cannot be used as a value here"]
    );
}

#[test]
fn a_failing_type_function_is_reported_where_it_is_used() {
    assert_eq!(
        errors("fn Bad(comptime n: int): type { let x = 10 / n; u8 } fn f(a: Bad(0)) {}"),
        ["division by zero at compile time"]
    );
}

#[test]
fn methods_take_comptime_arguments_after_the_receiver() {
    let src = "struct S { v: int }
               impl S { fn times(s: &Self, comptime k: int): int { s.v * k } }
               fn probe(): int { let s = S { v: 4 }; s.times(3) }";
    assert_eq!(errors(src), Vec::<String>::new());
    let (mut db, package) = app(src);
    let def = crate::sema::test_support::item(&mut db, package, "probe");
    let id = db.instances.intern(crate::mir::instance::Instance {
        item: crate::mir::instance::Item::Def(def),
        args: crate::sema::ty::List::EMPTY,
    });
    let bytes = super::Machine::new(&mut db).call(id, Vec::new()).expect("it runs");
    assert_eq!(bytes, 12i64.to_le_bytes());
}
