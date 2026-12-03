use super::{SemaErrorKind, thir::*};
use crate::{
    db::Db,
    diagnostics::DiagnosticKind,
    resolve::{DefId, PackageId},
    source::MemoryFileSystem,
};

fn main(text: &str) -> (Db, PackageId) {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app/main.tks", text);
    let mut db = Db::new(Box::new(fs));
    let package = db.add_package("app", "app/main.tks");
    (db, package)
}

fn messages(text: &str) -> Vec<String> {
    let (mut db, package) = main(text);
    db.diagnostics(package)
        .into_iter()
        .map(|d| d.kind.to_string())
        .collect()
}

fn errors(text: &str) -> Vec<SemaErrorKind> {
    let (mut db, package) = main(text);
    db.diagnostics(package)
        .into_iter()
        .map(|d| match d.kind {
            DiagnosticKind::Sema(kind) => kind,
            other => panic!("unexpected diagnostic: {other}"),
        })
        .collect()
}

#[track_caller]
fn ok(text: &str) -> (Db, PackageId) {
    let (mut db, package) = main(text);
    let found: Vec<String> = db
        .diagnostics(package)
        .into_iter()
        .map(|d| d.kind.to_string())
        .collect();
    assert!(found.is_empty(), "unexpected diagnostics: {found:#?}");
    (db, package)
}

#[track_caller]
fn one(text: &str, expected: SemaErrorKind) {
    assert_eq!(errors(text), vec![expected]);
}

fn mismatch(expected: &str, found: &str) -> SemaErrorKind {
    SemaErrorKind::TypeMismatch {
        expected: expected.to_string(),
        found: found.to_string(),
    }
}

fn item(db: &mut Db, package: PackageId, name: &str) -> DefId {
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    *items
        .defs
        .iter()
        .find(|&&d| db.def(d).name == Some(symbol) && db.def(d).parent == Some(items.root))
        .unwrap_or_else(|| panic!("no item {name}"))
}

/// The display of the type of local `name` in `def`'s body.
fn local_ty(db: &mut Db, def: DefId, name: &str) -> String {
    let body = db.check_body(def);
    let symbol = db.interner.intern(name);
    let local = body
        .thir
        .locals
        .iter()
        .find(|l| l.name == symbol)
        .unwrap_or_else(|| panic!("no local {name}"));
    db.display_ty(local.ty)
}

#[test]
fn literals_take_their_expected_type() {
    let (mut db, package) = ok("fn f(): u8 { let x = 3; let y: i8 = -128; x }");
    let f = item(&mut db, package, "f");
    assert_eq!(local_ty(&mut db, f, "x"), "u8");
    assert_eq!(local_ty(&mut db, f, "y"), "i8");
    let (mut db, package) = ok("fn f() { let a = 1; let b = 2.5; }");
    let f = item(&mut db, package, "f");
    assert_eq!(local_ty(&mut db, f, "a"), "i64");
    assert_eq!(local_ty(&mut db, f, "b"), "f64");
}

#[test]
fn literal_range_errors() {
    one(
        "fn f(): u8 { 300 }",
        SemaErrorKind::LiteralOutOfRange { value: "300".to_string(), ty: "u8".to_string() },
    );
    one(
        "fn f(): u8 { -1 }",
        SemaErrorKind::NegativeUnsigned { ty: "u8".to_string() },
    );
    one("fn f(): bool { 1 }", mismatch("bool", "{integer}"));
}

#[test]
fn arithmetic_and_comparisons() {
    ok("fn f(a: int, b: int): bool { let c = a + (b * 2) - 1; (c > 3) and not (a == b) }");
    ok("fn f(a: u8, b: u32): u8 { a << b }");
    ok("fn f(a: f32): f32 { -a / 2.0 }");
    one("fn f(a: int, b: f64): int { a + b }", mismatch("i64", "f64"));
    one(
        "fn f(a: u32): u32 { -a }",
        SemaErrorKind::Unsatisfied {
            ty: "u32".to_string(),
            trait_name: "Neg".to_string(),
        },
    );
}

#[test]
fn optional_or_and_unwrap() {
    ok("fn f(a: ?int, b: ?int): int { (a or 0) + b! }");
    ok("fn f(a: ?int): int { a or return 0 }");
    one(
        "fn f() { let a = null; }",
        SemaErrorKind::CannotInfer { what: "`?_`".to_string() },
    );
}

#[test]
fn operator_traits_on_user_types() {
    ok("struct V { x: int }\n\
        impl Add for V { fn add(a: V, b: V): V { .{ x: a.x + b.x } } }\n\
        fn f(a: V, b: V): V { a + b }");
    one(
        "struct V { x: int } fn f(a: V, b: V): V { a + b }",
        SemaErrorKind::Unsatisfied { ty: "V".to_string(), trait_name: "Add".to_string() },
    );
}

#[test]
fn comparing_references() {
    ok("fn f(a: &int, b: &int): bool { a == b }");
    ok("enum C { R, G } fn f(a: C, b: C): bool { a < b }");
    one(
        "struct S { v: *int } impl Eq for S { fn eq(a: S, b: S): bool { true } } fn f(a: &S, b: &S): bool { a == b }",
        SemaErrorKind::Unsatisfied { ty: "&S".to_string(), trait_name: "Eq".to_string() },
    );
}

#[test]
fn generic_calls() {
    ok("fn id<T>(x: T): T { x } fn f(): int { id(3) } fn g(): bool { id<bool>(true) }");
    ok("fn less<T: type(Ord)>(a: T, b: T): bool { a < b } fn f(): bool { less(1, 2) }");
    one(
        "fn less<T>(a: T, b: T): bool { a < b }",
        SemaErrorKind::Unsatisfied { ty: "T".to_string(), trait_name: "Ord".to_string() },
    );
    one(
        "struct S {} fn less<T: type(Ord)>(a: T, b: T): bool { a < b } fn f(a: S, b: S): bool { less(a, b) }",
        SemaErrorKind::Unsatisfied { ty: "S".to_string(), trait_name: "Ord".to_string() },
    );
}

#[test]
fn supertraits_hold_in_generic_bodies() {
    ok("fn same<T: type(Ord)>(a: T, b: T): bool { a == b }");
}

#[test]
fn comptime_parameters() {
    ok("fn zeros(comptime N: int): [int; N] { [0; N] } fn f(): [int; 4] { zeros(4) }");
    one(
        "fn zeros(comptime N: int): [int; N] { [0; N] } fn f(): [int; 3] { zeros(4) }",
        mismatch("[i64; 3]", "[i64; 4]"),
    );
    ok("fn make(T: type, x: T): T { x } fn f(): u8 { make(u8, 3) }");
}

#[test]
fn inherent_methods_and_receivers() {
    ok("struct C { n: int }\n\
        impl C { fn get(c: &C): int { c.n } fn new(n: int): C { .{ n } } }\n\
        fn f(c: *C): int { c.get() }\n\
        fn g(c: &C): int { c.get() + C::new(1).n }");
    one(
        "struct C { n: int } impl C { fn get(c: &C): int { c.n } } fn f(c: C): int { c.get() }",
        SemaErrorKind::NotReferenceable { what: "a local variable".to_string() },
    );
}

#[test]
fn generic_impl_methods() {
    ok("struct B(T: type) { v: T }\n\
        impl<T: type> B(T) { fn get(b: &B(T)): &T { &b.v } }\n\
        fn f(b: &B(int)): int { *b.get() }");
}

#[test]
fn trait_and_free_function_methods() {
    ok("trait Area { fn area(s: &Self): f64; }\n\
        struct Sq { s: f64 }\n\
        impl Area for Sq { fn area(s: &Sq): f64 { s.s * s.s } }\n\
        fn f(q: &Sq): f64 { q.area() }\n\
        fn generic<T: type(Area)>(t: &T): f64 { t.area() }");
    ok("fn twice(x: int): int { x * 2 } fn f(a: int): int { a.twice() }");
    one(
        "fn f(a: int): int { a.nothing() }",
        SemaErrorKind::NoMethod { name: "nothing".to_string(), ty: "i64".to_string() },
    );
}

#[test]
fn trait_paths() {
    ok("fn f(): bool { Eq::eq(1, 2) }");
    ok("trait Make { fn make(): Self; } struct S {} impl Make for S { fn make(): S { .{} } } fn f(): S { S::make() }");
}

#[test]
fn field_privacy() {
    one(
        "mod inner { pub struct P { x: int, pub y: int } }\n\
         fn f(p: inner::P): int { p.y + p.x }",
        SemaErrorKind::PrivateField { name: "x".to_string() },
    );
}

#[test]
fn struct_literals() {
    ok("struct P { x: int, y: int } fn f(): P { let x = 1; P { x, y: 2 } } fn g(): ?P { .{ x: 1, y: 2 } }");
    one(
        "struct P { x: int, y: int } fn f(): P { P { x: 1 } }",
        SemaErrorKind::MissingFields { names: "y".to_string() },
    );
    one(
        "struct P { x: int } fn f(): P { P { x: 1, z: 2 } }",
        SemaErrorKind::UnknownField { name: "z".to_string(), ty: "P".to_string() },
    );
    let (mut db, package) = ok("fn f(): bool { let t = .{ 1, true }; t.1 }");
    let f = item(&mut db, package, "f");
    assert_eq!(local_ty(&mut db, f, "t"), "struct { i64, bool }");
}

#[test]
fn union_literals_and_fields() {
    ok("union State { running: struct { timer: f32 }, idle }\n\
        fn f(): State { .{ idle } }\n\
        fn g(): State { .{ running: .{ timer: 1.0 } } }\n\
        fn h(s: State): ?struct { timer: f32 } { s.running }");
    one(
        "union U { a: int, b: bool } fn f(): U { .{ a: 1, b: true } }",
        SemaErrorKind::UnionFieldCount { found: 2 },
    );
}

#[test]
fn enums_and_exhaustiveness() {
    ok("enum Color { Red, Green } fn f(c: Color): int { match c { .Red => 1, Color::Green => 2 } }");
    one(
        "enum Color { Red, Green } fn f(c: Color): int { match c { .Red => 1 } }",
        SemaErrorKind::NonExhaustive { missing: ".Green".to_string() },
    );
    ok("fn f(b: bool): int { match b { true => 1, false => 0 } }");
    ok("fn f(x: u8): int { match x { 0..=127 => 0, 128..=255 => 1 } }");
    one(
        "fn f(x: u8): int { match x { 0..=127 => 0, 128..=254 => 1 } }",
        SemaErrorKind::NonExhaustive { missing: "255".to_string() },
    );
    one(
        "fn f(x: int): int { match x { 0 => 0 } }",
        SemaErrorKind::NonExhaustive { missing: "-9223372036854775808".to_string() },
    );
}

#[test]
fn optional_and_union_exhaustiveness() {
    ok("fn f(a: ?int): int { match a { v! => v, null => 0 } }");
    one(
        "fn f(a: ?int): int { match a { v! => v } }",
        SemaErrorKind::NonExhaustive { missing: "null".to_string() },
    );
    one(
        "union U { a: int, b } fn f(u: U): int { match u { .{ a } => a } }",
        SemaErrorKind::NonExhaustive { missing: "U { b }".to_string() },
    );
    ok("fn f(a: ?bool): int { match a { true! => 1, false! => 2, null => 3 } }");
    ok("fn f(x: int, g: bool): int { match x { _ if g => 1, _ => 2 } }");
}

#[test]
fn refutable_lets() {
    one(
        "fn f(a: ?int) { let v! = a; }",
        SemaErrorKind::RefutablePattern { missing: "null".to_string() },
    );
    ok("struct P { x: int, y: int } fn f(p: P): int { let .{ x, y } = p; x + y }");
    ok("fn f(a: ?int): int { if let v! = a { v } else { 0 } }");
}

#[test]
fn control_flow() {
    one(
        "fn f(c: bool) { if c { 1 } }",
        SemaErrorKind::IfWithoutElse { ty: "{integer}".to_string() },
    );
    ok("fn f(c: bool): int { let x = if c { 1 } else { 2 }; let y = loop { break 3; }; x + y }");
    one("fn f() { while true { break 1; } }", SemaErrorKind::BreakWithValue);
    ok("fn f(): int { return 1 }");
    ok("fn f(): int { let x: int = loop {}; x }");
    ok("fn f() { outer: loop { loop { break :outer; } } }");
}

#[test]
fn places_and_references() {
    one(
        "fn f(x: int): &int { &x }",
        SemaErrorKind::NotReferenceable { what: "a local variable".to_string() },
    );
    ok("struct P { x: int } fn f(p: *P): &int { &p.x }");
    one(
        "struct P { x: int } fn f(p: &P) { p.x = 1; }",
        SemaErrorKind::ImmutablePlace { what: "data behind a `&` reference".to_string() },
    );
    one(
        "fn f() { let x = 1; x = 2; }",
        SemaErrorKind::ImmutablePlace {
            what: "`x`, which is not declared `var`".to_string(),
        },
    );
    ok("fn f() { var x = 1; x = 2; x += 3; }");
    ok("struct P { x: int } fn f(p: &mut P) { p.x = 1; }");
}

#[test]
fn coercions() {
    ok("fn take(r: &int): int { *r } fn f(p: *int): int { take(p) }");
    ok("fn f(x: int): ?int { x }");
    ok("fn f(x: &mut int): &int { x }");
    ok("fn f(v: Vec(int)): &[int] { v }");
}

#[test]
fn closures() {
    ok("fn f(): int { let g = |x: int| x + 1; g(2) }");
    ok("fn ap(f: fn(int): int): int { f(1) } fn g(): int { ap(|x| x * 2) }");
    ok("fn ap<F: type(fn(int): int)>(f: F): int { f(1) } fn g(n: int): int { ap(|x| x + n) }");
    one(
        "fn f() { var n = 0; let g = || { n = 1; }; }",
        SemaErrorKind::ImmutablePlace { what: "captured variable `n`".to_string() },
    );
    one(
        "fn ap(f: fn(int): int): int { f(1) } fn g(n: int): int { ap(|x| x + n) }",
        mismatch("fn(i64): i64", "closure(i64): i64"),
    );
}

#[test]
fn try_and_catch() {
    ok("fn f(a: ?int): ?int { let v = try a; v + 1 }");
    ok("fn f(a: ?int): int { a catch 0 }");
    ok("fn f(a: ?int): int { a catch |e| return 0 }");
    one(
        "fn f(a: ?int): int { let v = try a; v }",
        SemaErrorKind::Unsatisfied {
            ty: "i64".to_string(),
            trait_name: "FromResidual(?never)".to_string(),
        },
    );
}

#[test]
fn for_loops_and_indexing() {
    ok("fn f(): int { var s = 0; for i in 0..10 { s += i; } s }");
    ok("fn f(v: &Vec(int)): int { var s = 0; for x in v { s += *x; } s }");
    ok("fn f(xs: [int; 3]): int { var s = 0; for x in xs { s += x; } s }");
    ok("fn f(var v: *Vec(int)) { for x in &mut *v { *x = 0; } }");
    one(
        "fn f(p: *int) { *p = 1; }",
        SemaErrorKind::ImmutablePlace {
            what: "an owner: `p`, which is not declared `var`".to_string(),
        },
    );
    ok("fn f(a: [int; 3], v: &Vec(int)): int { a[1] + v[0] }");
    ok("fn f(s: &[int]): &[int] { &s[1..2] }");
    one(
        "fn f() { for x in 3 {} }",
        SemaErrorKind::NotIterable { ty: "{integer}".to_string() },
    );
}

#[test]
fn vec_place_iteration() {
    ok("fn f(v: Vec(int)): int { var s = 0; for x in &v { s += *x; } s }");
    one(
        "fn f(v: Vec(int)) { for x in &mut v { *x = 0; } }",
        SemaErrorKind::ImmutablePlace {
            what: "`v`, which is not declared `var`".to_string(),
        },
    );
}

#[test]
fn casts() {
    ok("fn f(x: u8): char { x as char } fn g(c: char): u32 { c as u32 } fn h(x: f64): i32 { x as i32 }");
    ok("enum E { A } fn f(e: E): u8 { e as u8 }");
    one(
        "fn f(): f32 { true as f32 }",
        SemaErrorKind::InvalidCast { from: "bool".to_string(), to: "f32".to_string() },
    );
}

#[test]
fn constants_and_globals() {
    ok("const N = 3; const M: u8 = 4; fn f(): int { N } fn g(): u8 { M }");
    let found = errors("const A = B; const B = A;");
    assert!(
        found.iter().any(|e| matches!(e, SemaErrorKind::ConstCycle { .. })),
        "{found:?}"
    );
    one(
        "var G: ?&int = null;",
        SemaErrorKind::GlobalHoldsReference { ty: "?&i64".to_string() },
    );
}

#[test]
fn builtins() {
    ok("fn f(): *int { @alloc(3) }");
    ok("struct P { x: int } fn f(): *P { @alloc(.{ x: 1 }) }");
    ok("fn f(a: u8, b: u8): u8 { @wrapping_add(a, b) }");
    ok("#[linear] struct F { fd: int } impl Destroy for F { fn destroy(x: F) {} } fn f(x: F) { @destroy(x) }");
    one(
        "struct F { fd: int } fn f(x: F) { @destroy(x) }",
        SemaErrorKind::Unsatisfied {
            ty: "F".to_string(),
            trait_name: "Destroy".to_string(),
        },
    );
    one(
        "fn f() { @nope() }",
        SemaErrorKind::UnknownBuiltin { name: "nope".to_string() },
    );
}

#[test]
fn trait_objects() {
    ok("trait Draw { fn draw(s: &Self); }\n\
        struct B {}\n\
        impl Draw for B { fn draw(s: &B) {} }\n\
        fn f(b: *B): *any(Draw) { b }\n\
        fn g(d: &any(Draw)) { d.draw() }\n\
        fn h(d: *any(Draw)): *any { d }");
    one(
        "trait Gen { fn g<T>(s: &Self, t: T); } struct B {} impl Gen for B { fn g<T>(s: &B, t: T) {} }\n\
         fn f(b: *B): *any(Gen) { b }",
        SemaErrorKind::NotObjectSafe { trait_name: "Gen".to_string() },
    );
    one(
        "trait Draw { fn draw(s: &Self); } #[linear] struct L {} impl Draw for L { fn draw(s: &L) {} }\n\
         fn f(b: *L): *any(Draw) { b }",
        SemaErrorKind::LinearToDyn { ty: "L".to_string() },
    );
}

#[test]
fn intrinsic_methods_await_review() {
    one(
        "fn f(v: &Vec(int)): int { v.len() }",
        SemaErrorKind::NoMethod {
            name: "len".to_string(),
            ty: "&Vec(i64)".to_string(),
        },
    );
    let found = messages("fn f(a: &mut int, b: int) { @replace(*a, b); }");
    assert_eq!(
        found,
        vec!["`@replace` is part of the intrinsic API proposal awaiting review"]
    );
}

#[test]
fn is_tests() {
    ok("fn f(): bool { int is type(Copy) }");
    let (mut db, package) = ok("struct S { p: *int } fn f(): bool { S is type(Copy) }");
    let f = item(&mut db, package, "f");
    let body = db.check_body(f);
    let value = body.thir.body.expect("a body");
    let TExprKind::Block { tail: Some(tail), .. } = &body.thir.expr(value).kind else { panic!() };
    assert_eq!(body.thir.expr(*tail).kind, TExprKind::Lit(TLit::Bool(false)));
}

#[test]
fn method_call_thir() {
    let (mut db, package) =
        ok("struct C { n: int } impl C { fn get(c: &C): int { c.n } } fn f(c: *C): int { c.get() }");
    let f = item(&mut db, package, "f");
    let body = db.check_body(f);
    let value = body.thir.body.expect("a body");
    let TExprKind::Block { tail: Some(tail), .. } = &body.thir.expr(value).kind else { panic!() };
    let TExprKind::Call { callee: Callee::Fn { .. }, args } = &body.thir.expr(*tail).kind else {
        panic!()
    };
    // The receiver is `&*c`.
    let TExprKind::Ref { mutable: false, place } = &body.thir.expr(args[0]).kind else { panic!() };
    assert!(matches!(body.thir.expr(*place).kind, TExprKind::Deref(_)));
}

#[test]
fn generic_struct_literal_inference() {
    let (mut db, package) = ok("struct B(T: type) { v: T } fn f() { let b = B { v: 1 as u8 }; }");
    let f = item(&mut db, package, "f");
    assert_eq!(local_ty(&mut db, f, "b"), "B(u8)");
}

#[test]
fn trait_default_bodies() {
    ok("trait Shape { fn area(s: &Self): f64; fn double(s: &Self): f64 { s.area() * 2.0 } }");
}

#[test]
fn matching_through_references() {
    let (mut db, package) = ok("union State { running: struct { timer: f32 }, idle }\n\
         fn f(s: &mut State) { match s { .{ running } => { running.timer -= 1.0; }, State { idle } => {} } }");
    let f = item(&mut db, package, "f");
    assert_eq!(local_ty(&mut db, f, "running"), "&mut struct { timer: f32 }");
}

#[test]
fn or_patterns_and_bindings() {
    ok("fn f(x: int): int { match x { 1 | 2 => 0, n => n } }");
    ok("union U { a: int, b: int } fn f(u: U): int { match u { .{ a: v } | .{ b: v } => v } }");
}
