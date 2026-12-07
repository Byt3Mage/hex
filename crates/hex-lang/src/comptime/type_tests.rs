//! Tests of `type` values: type functions and constants of type `type`
//! used in types, type functions over generic parameters, constants with
//! parameters, transparent and computed, and the rule that types exist only
//! at compile time.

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

#[test]
fn transparent_constants_are_their_value() {
    let lib = "struct Table(K: type, V: type, S: type) { k: K, v: V, s: S }
               struct Fx {}
               const Map(K: type, V: type): type = Table(K, V, Fx);
               const Pair(T: type): type = struct { a: T, b: T };
               const Grid(T: type, N: int): type = [[T; N]; N];";
    assert_eq!(
        shown(&format!(
            "{lib} fn probe(a: Map(int, bool), b: Pair(u8), c: Grid(f32, 2)) {{}}"
        )),
        ["Table(i64, bool, Fx)", "struct { a: u8, b: u8 }", "[[f32; 2]; 2]"]
    );
    // In a generic signature the value is put in as written, so inference
    // sees through it, and the fields of a `Pair(T)` are known.
    assert_eq!(
        errors(&format!(
            "{lib} fn key<K, V>(m: &Map(K, V)): &K {{ &m.k }}
                   fn sum<T: type(Add(T))>(p: Pair(T)): T::Output {{ p.a + p.b }}
                   fn f(): int {{
                       let m: Map(int, bool) = .{{ k: 3, v: true, s: .{{}} }};
                       let p: Pair(int) = .{{ a: 1, b: 2 }};
                       *key(&m) + sum(p)
                   }}"
        )),
        Vec::<String>::new()
    );
}

#[test]
fn computed_constants_run_once_their_arguments_are_known() {
    let lib = "const Pick(wide: bool): type(Copy) = if wide { u64 } else { u8 };
               fn Id(T: type): type { T }
               const Same(T: type): type(Copy) = Id(T);";
    assert_eq!(
        shown(&format!(
            "{lib} fn probe(a: Pick(true), b: Pick(false), c: Same(i16)) {{}}"
        )),
        ["u64", "u8", "i16"]
    );
    // In generic code a computed type is known by its declared bound, so a
    // `Copy` one can be used twice.
    assert_eq!(
        errors(&format!(
            "{lib} fn twice<W: bool>(x: Pick(W)): Pick(W) {{ let a = x; let b = x; b }}"
        )),
        Vec::<String>::new()
    );
    // A computed type is checked against the bound once computed.
    assert_eq!(
        errors(&format!("{lib} fn f(v: Same(List(int))) {{}}")),
        ["`List(i64)` does not implement `Copy`"]
    );
}

#[test]
fn constants_with_parameters_are_checked_at_their_definition() {
    assert_eq!(
        errors(
            "trait Low { const LOW: Self; }
             const NoType(T: type) = 3;
             trait Tr { const X(T: type): int = 1; }
             const Loop(T: type): type = Loop(T);
             const Wide(w: bool): type(Low) = if w { u64 } else { u8 };
             const Plain(T: type): type(Copy) = T;
             const Grows(T: type): type(Copy) = List(T);
             fn f(x: Loop(int)) {}"
        ),
        [
            "a constant with parameters needs a type, written `: T` before `=`",
            "only a constant outside any impl or trait can take parameters",
            "this constant's value depends on itself",
            "`u64` does not implement `Low`",
            "`u8` does not implement `Low`",
            "`T` does not implement `Copy`",
            "`List(T)` does not implement `Copy`",
        ]
    );
}

#[test]
fn constants_with_parameters_are_used_with_every_argument() {
    let lib = "trait Low { const LOW: Self; }
               impl Low for i8 { const LOW: i8 = -128; }
               const Twice(N: int): int = N * 2;
               const Least(T: type(Low)): T = T::LOW;";
    assert_eq!(
        errors(&format!("{lib} fn f(): int {{ Twice(21) + (Least(i8) as int) }}")),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(&format!(
            "{lib} fn f(): int {{ let a = Twice; let b = Twice(1, 2); let c = Least(bool); 0 }}"
        )),
        [
            "`Twice` takes 1 argument(s); write them as `Twice(...)`",
            "`Twice` takes 1 argument(s) but 2 were given",
            "`bool` does not implement `Low`",
        ]
    );
}

#[test]
fn indexing_through_traits_is_checked() {
    let lib = "struct R { v: [int; 2] }
               impl Index(int) for R { const Output: type = int; fn index(r: &Self, i: int): &int { &r.v[i] } }";
    assert_eq!(
        errors(&format!(
            "{lib} fn f() {{
                 let m: Map(int, int) = Map::new();
                 m[&1] = 2;
                 var r = R {{ v: [1, 2] }};
                 r[0] = 5;
                 let x: int = 3;
                 let y = x[0];
             }}"
        )),
        [
            "cannot borrow `&mut` an immutable place; declare it with `var`",
            "`R` does not implement `IndexMut(i64)`",
            "`i64` cannot be indexed by `{integer}`",
        ]
    );
}
