use super::*;
use crate::{
    db::Db,
    diagnostics::DiagnosticKind,
    resolve::{DefId, PackageId},
    source::MemoryFileSystem,
};

fn app(files: &[(&str, &str)]) -> (Db, PackageId) {
    let mut fs = MemoryFileSystem::new();
    for (path, text) in files {
        fs.insert(*path, *text);
    }
    let mut db = Db::new(Box::new(fs));
    let package = db.add_package("app", "app/main.tks");
    (db, package)
}

fn main(text: &str) -> (Db, PackageId) {
    app(&[("app/main.tks", text)])
}

/// Every diagnostic of the package, as messages.
fn errors(text: &str) -> Vec<String> {
    let (mut db, package) = main(text);
    db.diagnostics(package)
        .into_iter()
        .map(|d| d.kind.to_string())
        .collect()
}

fn sema_errors(text: &str) -> Vec<SemaErrorKind> {
    let (mut db, package) = main(text);
    db.diagnostics(package)
        .into_iter()
        .map(|d| match d.kind {
            DiagnosticKind::Sema(kind) => kind,
            other => panic!("unexpected diagnostic: {other}"),
        })
        .collect()
}

fn ok(text: &str) -> (Db, PackageId) {
    let (mut db, package) = main(text);
    let diagnostics: Vec<String> = db
        .diagnostics(package)
        .into_iter()
        .map(|d| d.kind.to_string())
        .collect();
    assert!(diagnostics.is_empty(), "unexpected diagnostics: {diagnostics:#?}");
    (db, package)
}

/// A root-level item of the package by name.
fn item(db: &mut Db, package: PackageId, name: &str) -> DefId {
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    *items
        .defs
        .iter()
        .find(|&&d| db.def(d).name == Some(symbol) && db.def(d).parent == Some(items.root))
        .unwrap_or_else(|| panic!("no item {name}"))
}

fn impls(db: &mut Db, package: PackageId) -> Vec<DefId> {
    let items = db.package_items(package);
    items
        .defs
        .iter()
        .copied()
        .filter(|&d| db.def(d).kind == crate::resolve::DefKind::Impl)
        .collect()
}

fn sig(db: &mut Db, def: DefId) -> String {
    let sig = db.fn_sig(def);
    let params: Vec<String> = sig
        .params
        .iter()
        .map(|p| {
            let name = p.name.map_or("_".to_string(), |n| db.name(n).to_string());
            let comptime = if p.comptime { "comptime " } else { "" };
            format!("{comptime}{name}: {}", db.display_ty(p.ty))
        })
        .collect();
    let preds: Vec<String> = sig.preds.iter().map(|p| p.display(db)).collect();
    let mut out = format!("({}): {}", params.join(", "), db.display_ty(sig.ret));
    if !preds.is_empty() {
        out.push_str(&format!(" where {}", preds.join(", ")));
    }
    out
}

fn fields(db: &mut Db, def: DefId) -> String {
    let adt = db.adt(def);
    let fields: Vec<String> = adt
        .fields
        .iter()
        .map(|f| match f.name {
            Some(name) => format!("{}: {}", db.name(name), db.display_ty(f.ty)),
            None => db.display_ty(f.ty),
        })
        .collect();
    fields.join(", ")
}

#[test]
fn core_is_clean() {
    let (mut db, _) = main("");
    let core = db.core_package();
    let diagnostics: Vec<String> = db.diagnostics(core).into_iter().map(|d| d.kind.to_string()).collect();
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
}

#[test]
fn primitive_and_pointer_types() {
    let (mut db, package) =
        ok("fn f(a: int, b: uint, c: float, d: *u8, e: &str, g: &mut [i32], h: ?&char, i: [f32; 4], j: *raw void) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(
        sig(&mut db, f),
        "(a: i64, b: u64, c: f64, d: *u8, e: &str, g: &mut [i32], h: ?&char, i: [f32; 4], j: *raw void): void"
    );
}

#[test]
fn structural_types() {
    let (mut db, package) = ok(
        "fn f(a: struct { x: int, y: int }, b: union { some: int, none }, c: enum(u8) { A, B = 5, C }, d: fn(int, bool): str) {}",
    );
    let f = item(&mut db, package, "f");
    assert_eq!(
        sig(&mut db, f),
        "(a: struct { x: i64, y: i64 }, b: union { some: i64, none: void }, c: enum(u8) { A = 0, B = 5, C = 6 }, d: fn(i64, bool): str): void"
    );
}

#[test]
fn generic_struct_and_const_arithmetic() {
    let (mut db, package) = ok(
        "struct Grid(T: type, W: int, H: int) { cells: [T; W * H], width: int }\n\
         const SIDE: int = 3;\n\
         fn f(g: Grid(bool, SIDE, SIDE + 1)) {}",
    );
    let grid = item(&mut db, package, "Grid");
    assert_eq!(fields(&mut db, grid), "cells: [T; W * H], width: i64");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(g: Grid(bool, 3, 4)): void");
}

#[test]
fn generics_kinds() {
    let (mut db, package) = ok("fn f<T: type(Eq, Ord), N: u8, B: bool>(x: T) {}");
    let f = item(&mut db, package, "f");
    let generics = db.generics(f);
    let kinds: Vec<String> = generics
        .params
        .iter()
        .map(|p| match &p.kind {
            ParamKind::Type(bounds) => {
                let bounds: Vec<String> = bounds.iter().map(|b| db.display_trait_ref(b)).collect();
                format!("type({})", bounds.join(", "))
            }
            ParamKind::Const(ty) => db.display_ty(*ty),
        })
        .collect();
    assert_eq!(kinds, vec!["type(Eq, Ord)", "u8", "bool"]);
}

#[test]
fn bad_const_param_type() {
    assert_eq!(
        sema_errors("fn f<N: str>() {}"),
        vec![SemaErrorKind::BadConstParamType { ty: "str".to_string() }]
    );
}

#[test]
fn enum_values() {
    let (mut db, package) = ok("enum(i8) E { A = -2, B, C = E::A as i8 + 10, D }");
    let e = item(&mut db, package, "E");
    let adt = db.adt(e);
    let values: Vec<i128> = adt.variants.iter().map(|v| v.value).collect();
    assert_eq!(values, vec![-2, -1, 8, 9]);
    assert_eq!(adt.backing, Some(IntTy::I8));
}

#[test]
fn enum_overflow_and_duplicates() {
    assert_eq!(
        sema_errors("enum(u8) E { A = 255, B }"),
        vec![SemaErrorKind::ConstOverflow { value: "256".to_string(), ty: "u8".to_string() }]
    );
    assert_eq!(
        sema_errors("enum E { A, A }"),
        vec![SemaErrorKind::DuplicateMember { name: "A".to_string() }]
    );
    assert_eq!(
        sema_errors("enum(str) E { A }"),
        vec![SemaErrorKind::EnumBacking { ty: "str".to_string() }]
    );
}

#[test]
fn enum_const_params() {
    let (mut db, package) = ok("enum Mode { Fast, Slow }\n\
         struct Runner(M: Mode) { x: int }\n\
         fn f(a: Runner(.Slow), b: Runner(Mode::Fast)) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(a: Runner(Mode::Slow), b: Runner(Mode::Fast)): void");
}

#[test]
fn comptime_value_params() {
    let (mut db, package) = ok("fn make(comptime N: int, T: type, x: [T; N + 1], y: [T; N]): [T; N] { y }");
    let make = item(&mut db, package, "make");
    assert_eq!(
        sig(&mut db, make),
        "(comptime N: i64, comptime T: type, x: [T; N + 1], y: [T; N]): [T; N]"
    );
}

#[test]
fn runtime_values_in_types() {
    assert_eq!(
        sema_errors("fn f(n: int, x: [int; n]) {}"),
        vec![SemaErrorKind::RuntimeValue { name: "n".to_string() }]
    );
    assert_eq!(
        sema_errors("var COUNT: int = 3; fn f(x: [int; COUNT]) {}"),
        vec![SemaErrorKind::RuntimeValue { name: "COUNT".to_string() }]
    );
}

#[test]
fn const_errors() {
    assert_eq!(
        sema_errors("fn f(x: [int; 4 / 0]) {}"),
        vec![SemaErrorKind::ConstDivByZero]
    );
    assert_eq!(
        sema_errors("fn f(x: [int; 2 - 5]) {}"),
        vec![SemaErrorKind::NegativeLength]
    );
    assert_eq!(
        sema_errors("fn f(x: [int; 1 << 64]) {}"),
        vec![SemaErrorKind::ConstShift { amount: "64".to_string(), bits: 64 }]
    );
    assert_eq!(
        sema_errors("struct S(N: u8) { x: int } fn f(s: S(1 << 8)) {}"),
        vec![SemaErrorKind::ConstOverflow { value: "256".to_string(), ty: "u8".to_string() }]
    );
    assert_eq!(
        sema_errors("fn f<N: int>(x: [int; N / 2]) {}"),
        vec![SemaErrorKind::SymbolicOperation { op: "/" }]
    );
    assert_eq!(
        sema_errors("struct S(N: u8) { x: int } fn f(s: S(300)) {}"),
        vec![SemaErrorKind::ConstOverflow { value: "300".to_string(), ty: "u8".to_string() }]
    );
    assert_eq!(
        sema_errors("struct S(N: bool) { x: int } fn f(s: S(1)) {}"),
        vec![SemaErrorKind::ConstMismatch {
            expected: "bool".to_string(),
            found: "a constant of type `integer`".to_string()
        }]
    );
}

#[test]
fn const_cycle() {
    let errors = sema_errors("const A: int = B; const B: int = A; fn f(x: [int; A]) {}");
    assert!(
        errors.iter().any(|e| matches!(e, SemaErrorKind::ConstCycle { .. })),
        "{errors:?}"
    );
}

#[test]
fn type_aliases_and_constraints() {
    let (mut db, package) = ok("const Num: type = type(Add, Sub);\n\
         const Pair: type = struct { int, int };\n\
         fn f<T: Num>(a: T, p: Pair): T where T is type(Eq) { a }");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(a: T, p: struct { i64, i64 }): T where T is type(Eq)");
    let generics = db.generics(f);
    let ParamKind::Type(bounds) = &generics.params[0].kind else { panic!() };
    assert_eq!(bounds.len(), 2);
}

#[test]
fn fn_type_bound_is_call() {
    let (mut db, package) = ok("fn apply<F: type(fn(int): bool)>(f: F) {}");
    let apply = item(&mut db, package, "apply");
    let generics = db.generics(apply);
    let ParamKind::Type(bounds) = &generics.params[0].kind else { panic!() };
    assert_eq!(db.display_trait_ref(&bounds[0]), "Call(struct { i64 }, Output = bool)");
}

#[test]
fn intrinsics_and_any() {
    let (mut db, package) = ok("fn f(a: Vec(int), b: String, c: *any(Eq)) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(a: Vec(i64), b: String, c: *any(Eq)): void");
    assert_eq!(
        sema_errors("fn f(a: Vec) {}"),
        vec![SemaErrorKind::MissingArgs { name: "Vec".to_string(), expected: 1 }]
    );
    assert_eq!(
        sema_errors("struct S(T: type) { x: T } fn f(a: S(int, int)) {}"),
        vec![SemaErrorKind::WrongArgCount { name: "S".to_string(), expected: 1, found: 2 }]
    );
}

#[test]
fn self_types() {
    let (mut db, package) = ok("struct Node(T: type) { next: ?*Self, value: T }\n\
         impl<T: type> Node(T) { fn get(n: &Self): &T { &n.value } }");
    let node = item(&mut db, package, "Node");
    assert_eq!(fields(&mut db, node), "next: ?*Node(T), value: T");
    let imp = impls(&mut db, package)[0];
    let members: Vec<DefId> = {
        let items = db.package_items(package);
        items
            .defs
            .iter()
            .copied()
            .filter(|&d| db.def(d).parent == Some(imp))
            .collect()
    };
    assert_eq!(sig(&mut db, members[0]), "(n: &Node(T)): &T");
}

#[test]
fn struct_errors() {
    assert_eq!(
        sema_errors("struct S { a: int, a: bool }"),
        vec![SemaErrorKind::DuplicateMember { name: "a".to_string() }]
    );
    assert_eq!(
        sema_errors("#[linear] struct S { a: int } #[linear] enum E { A } #[fast] fn f() {}"),
        vec![
            SemaErrorKind::MisplacedAttribute { name: "linear".to_string(), item: "an enum" },
            SemaErrorKind::UnknownAttribute { name: "fast".to_string() },
        ]
    );
    let (mut db, package) = ok("#[linear] struct S { a: int }");
    let s = item(&mut db, package, "S");
    assert!(db.adt(s).linear);
}

#[test]
fn function_bodies_and_host() {
    assert_eq!(sema_errors("fn f(): int;"), vec![SemaErrorKind::MissingBody]);
    assert_eq!(
        sema_errors("#[host] fn f(): int { 0 }"),
        vec![SemaErrorKind::HostWithBody]
    );
    let (mut db, package) = ok("#[host] fn now(): f64;");
    let now = item(&mut db, package, "now");
    assert!(db.fn_sig(now).host);
}

#[test]
fn trait_impl_matches() {
    ok("struct P { x: int }\n\
        impl Eq for P { fn eq(a: P, b: P): bool { a.x == b.x } }\n\
        impl Add for P { fn add(a: Self, b: Self): Self { a } }");
}

#[test]
fn trait_impl_with_assoc_const() {
    ok("struct Opt { x: int }\n\
        struct Res {}\n\
        impl Try for Opt {\n\
            const Output: type = int;\n\
            const Residual: type = Res;\n\
            fn branch(x: Opt): ControlFlow(int, Res) { .{ proceed: x.x } }\n\
        }");
}

#[test]
fn trait_impl_errors() {
    assert_eq!(
        sema_errors("struct P {} impl Eq for P {}"),
        vec![SemaErrorKind::MissingTraitItem {
            name: "eq".to_string(),
            trait_name: "Eq".to_string()
        }]
    );
    assert_eq!(
        sema_errors("struct P {} impl Eq for P { fn eq(a: P, b: &P): bool { true } }"),
        vec![SemaErrorKind::SignatureMismatch {
            name: "eq".to_string(),
            expected: "fn(P, P): bool".to_string(),
            found: "fn(P, &P): bool".to_string(),
        }]
    );
    assert_eq!(
        sema_errors("struct P {} impl Eq for P { fn eq(a: P, b: P): bool { true } fn ne() {} }"),
        vec![SemaErrorKind::NotATraitMember {
            name: "ne".to_string(),
            trait_name: "Eq".to_string()
        }]
    );
    assert_eq!(
        sema_errors("struct P {} impl Copy for P {}"),
        vec![SemaErrorKind::ComputedTrait { name: "Copy".to_string() }]
    );
}

#[test]
fn generic_trait_methods() {
    ok("trait Map { fn map<U: type>(x: Self, u: U): U; }\n\
        struct P {}\n\
        impl Map for P { fn map<V: type>(x: P, v: V): V { v } }");
    assert_eq!(
        sema_errors(
            "trait Map { fn map<U: type>(x: Self, u: U): U; }\n\
             struct P {}\n\
             impl Map for P { fn map(x: P, v: int): int { v } }"
        ),
        vec![SemaErrorKind::GenericCountMismatch { name: "map".to_string(), expected: 1, found: 0 }]
    );
}

#[test]
fn impl_heads() {
    ok("struct Box(T: type) { v: T } impl<T: type> Box(T) {}");
    assert_eq!(
        sema_errors("struct Box(T: type) { v: T } impl Box(int) {}"),
        vec![SemaErrorKind::ImplHeadShape { ty: "Box(i64)".to_string() }]
    );
    assert_eq!(
        sema_errors("struct Pair(A: type, B: type) { a: A } impl<T: type> Pair(T, T) {}"),
        vec![SemaErrorKind::ImplHeadShape { ty: "Pair(T, T)".to_string() }]
    );
    assert_eq!(
        sema_errors("struct S {} impl<T: type> S {}"),
        vec![SemaErrorKind::UnconstrainedImplParam { name: "T".to_string() }]
    );
    assert_eq!(
        sema_errors("impl int {}"),
        vec![SemaErrorKind::InherentImplForeign { ty: "i64".to_string() }]
    );
    assert_eq!(
        sema_errors("struct S {} impl Self {}"),
        vec![SemaErrorKind::SelfInImplHead]
    );
}

#[test]
fn trait_args_constrain_impl_params() {
    ok("trait Conv(T: type) { fn conv(x: T): Self; }\n\
        struct S {}\n\
        impl<T: type> Conv(T) for S { fn conv(x: T): S { .{} } }");
}

#[test]
fn orphan_rule() {
    let (mut db, package) = app(&[
        ("app/main.tks", "impl lib::Tag for int {}"),
        ("lib/main.tks", "pub trait Tag {}"),
    ]);
    db.add_package("lib", "lib/main.tks");
    let errors: Vec<String> = db
        .diagnostics(package)
        .into_iter()
        .map(|d| d.kind.to_string())
        .collect();
    assert_eq!(
        errors,
        vec!["an impl of `Tag` for `i64` must be in the package of the trait or of the type"]
    );
    // A local trait for a foreign type is fine.
    ok("trait Tag {} impl Tag for int {}");
}

#[test]
fn overlapping_impls() {
    assert_eq!(
        sema_errors("trait Tag {} impl Tag for int {} impl Tag for int {}"),
        vec![SemaErrorKind::OverlappingImpl {
            trait_name: "Tag".to_string(),
            ty: "i64".to_string()
        }]
    );
    assert_eq!(
        sema_errors(
            "trait Tag {} struct Box(T: type) { v: T }\n\
             impl<T: type> Tag for Box(T) {} impl<U: type> Tag for Box(U) {}"
        ),
        vec![SemaErrorKind::OverlappingImpl {
            trait_name: "Tag".to_string(),
            ty: "Box(U)".to_string()
        }]
    );
    ok("trait Conv(T: type) {} struct S {} impl Conv(int) for S {} impl Conv(bool) for S {}");
    let (mut db, package) = ok("trait Tag {} impl Tag for int {} impl Tag for bool {}");
    let tag = item(&mut db, package, "Tag");
    assert_eq!(db.trait_impls(tag).impls.len(), 2);
}

#[test]
fn trait_members_and_supers() {
    let (mut db, package) = ok("trait Shape is type(Eq) { const SIDES: int; fn area(s: &Self): f64; }");
    let shape = item(&mut db, package, "Shape");
    let info = db.trait_def(shape);
    assert_eq!(info.supers.len(), 1);
    assert_eq!(info.methods.len(), 1);
    assert_eq!(info.consts.len(), 1);
    assert!(!info.consts[0].has_default);
}

#[test]
fn const_without_value() {
    assert_eq!(sema_errors("const X: int;"), vec![SemaErrorKind::ConstWithoutValue]);
}

#[test]
fn where_needs_is() {
    assert_eq!(
        sema_errors("fn f<T: type>() where T {}"),
        vec![SemaErrorKind::ExpectedPredicate]
    );
}

#[test]
fn prelude_items_resolve_to_core() {
    let (mut db, package) = ok("fn f(o: Ordering, c: ControlFlow(int, bool)) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(o: Ordering, c: ControlFlow(i64, bool)): void");
    // A local item shadows the prelude.
    ok("struct Ordering { x: int } fn f(o: Ordering) { }");
}

#[test]
fn casts_in_types() {
    let (mut db, package) = ok("enum E { A = 3 } fn f(x: [int; E::A as int + (true as int)]) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(x: [i64; 4]): void");
    assert_eq!(errors("fn f(x: [int; 3.0]) {}"), vec!["`3.0` cannot appear in a type"]);
    let (mut db, package) = ok("fn f(x: [int; 1 << (2 as u8)], y: [int; 17 >> 2]) {}");
    let f = item(&mut db, package, "f");
    assert_eq!(sig(&mut db, f), "(x: [i64; 4], y: [i64; 4]): void");
}

#[test]
fn self_in_impl_trait_and_preds() {
    ok("struct S {}\n\
        impl From(Self) for S { fn from(x: S): S { x } }\n\
        trait Tag {} impl Tag for S where Self is type(From(S)) {}");
}
