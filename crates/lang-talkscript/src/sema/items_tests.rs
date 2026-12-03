//! Tests for signatures: types written in signatures come out as the
//! expected `TyId`s, shown as text, and each signature error is reported
//! where it should be.

use super::{display, items::ParamKind};
use crate::{
    db::Db,
    diagnostics::DiagnosticKind,
    resolve::{DefId, PackageId},
    source::MemoryFileSystem,
};

/// A database with one package, `app`, whose root file is `src`.
fn app(src: &str) -> (Db, PackageId) {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app/main.tks", src);
    let mut db = Db::new(Box::new(fs));
    let app = db.add_package("app", "app/main.tks");
    (db, app)
}

/// The item `name` at the root of `package`.
fn item(db: &mut Db, package: PackageId, name: &str) -> DefId {
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    items.modules[&items.root].items[&symbol]
}

/// The type errors of `src`, as messages.
fn errors(src: &str) -> Vec<String> {
    let (mut db, app) = app(src);
    db.diagnostics(app)
        .into_iter()
        .filter_map(|d| match d.kind {
            DiagnosticKind::Sema(kind) => Some(kind.to_string()),
            _ => None,
        })
        .collect()
}

/// A function's signature as `fn(A, B): R`.
fn sig(db: &mut Db, def: DefId) -> String {
    let sig = db.fn_sig(def);
    let params: Vec<String> = sig.params.iter().map(|&p| display::show(db, p)).collect();
    format!("fn({}): {}", params.join(", "), display::show(db, sig.ret))
}

#[test]
fn core_is_clean() {
    let mut db = Db::new(Box::new(MemoryFileSystem::new()));
    let core = db.core_package();
    let found: Vec<String> = db.diagnostics(core).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(found, Vec::<String>::new());
}

#[test]
fn function_signatures() {
    let (mut db, app) =
        app("fn f(a: int, b: &mut [f32], c: ?&str, d: [u8; 4], e: fn(int): bool, g: *raw void): ?Vec(int) { null }");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let f = item(&mut db, app, "f");
    assert_eq!(
        sig(&mut db, f),
        "fn(i64, &mut [f32], ?&str, [u8; 4], fn(i64): bool, *raw void): ?Vec(i64)"
    );
}

#[test]
fn generic_types_and_lengths() {
    let (mut db, app) = app("struct Grid(T: type, W: int, H: int) { cells: [T; W * H] }\n\
         struct Node(T: type) { next: ?&Self, value: T }\n\
         fn flat<T, N: int, M: int>(g: Grid(T, N, M), a: [T; N + M], b: [T; M + N]) {}");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let grid = item(&mut db, app, "Grid");
    let super::items::AdtKind::Struct(fields) = &db.adt(grid).kind else { panic!("Grid is a struct") };
    let cells = fields[0].1;
    assert_eq!(display::show(&mut db, cells), "[T; W * H]");
    let node = item(&mut db, app, "Node");
    let super::items::AdtKind::Struct(fields) = &db.adt(node).kind else { panic!("Node is a struct") };
    let next = fields[0].1;
    assert_eq!(display::show(&mut db, next), "?&Node(T)");
    let flat = item(&mut db, app, "flat");
    let params = db.fn_sig(flat).params.clone();
    assert_eq!(params[1], params[2], "N + M and M + N are one type");
    assert_eq!(display::show(&mut db, params[0]), "Grid(T, N, M)");
}

#[test]
fn associated_types() {
    let (mut db, app) = app("trait Tr { const Out: type; fn get(): Self::Out; }\n\
         impl Tr for int { const Out: type = bool; fn get(): Self::Out { true } }\n\
         fn through<T: type(Tr)>(x: T): T::Out { T::get() }");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let tr = item(&mut db, app, "Tr");
    let get = db.trait_def(tr).methods[0];
    assert_eq!(sig(&mut db, get), "fn(): Self::Out");
    let through = item(&mut db, app, "through");
    assert_eq!(sig(&mut db, through), "fn(T): T::Out");
    let root = db.package_items(app).root;
    let impl_def = super::items::children(&mut db, root)
        .into_iter()
        .find(|&d| db.def(d).kind == crate::resolve::DefKind::Impl)
        .expect("one impl");
    let impl_get = super::items::children(&mut db, impl_def)
        .into_iter()
        .find(|&d| db.def(d).kind == crate::resolve::DefKind::Fn)
        .expect("one method");
    assert_eq!(sig(&mut db, impl_get), "fn(): bool");
}

#[test]
fn bounds_and_function_type_sugar() {
    let (mut db, app) = app("fn apply<F: type(fn(int): int), T: type(Eq, Ord)>(f: F, t: T): int { 0 }");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let apply = item(&mut db, app, "apply");
    let generics = db.generics(apply);
    let ParamKind::Type { bounds } = &generics.params[0].kind else { panic!("F is a type parameter") };
    let shown = display::show_trait(&mut db, &bounds[0]);
    assert_eq!(shown, "Call(struct { i64 })<Output = i64>");
    let ParamKind::Type { bounds } = &generics.params[1].kind else { panic!("T is a type parameter") };
    assert_eq!(bounds.len(), 2);
}

#[test]
fn type_errors_in_signatures() {
    let cases: &[(&str, &str)] = &[
        ("fn g() {} fn f(x: g) {}", "`g` is not a type"),
        ("fn f<T: type(int)>() {}", "`int` is not a trait"),
        (
            "fn f(x: Vec(int, int)) {}",
            "`Vec` takes 1 argument(s) but 2 were given",
        ),
        ("struct G(N: int) {} fn f(x: G(int)) {}", "`int` is not a value"),
        (
            "fn f(x: [int; 9223372036854775807 + 1]) {}",
            "this length or argument overflows a 64-bit integer",
        ),
        ("fn f<T>(x: T::Nope) {}", "no associated type `Nope` on `T`"),
        (
            "fn f(comptime N: int) {}",
            "a comptime parameter needs compile-time evaluation, which is not supported yet",
        ),
        (
            "fn f<T>() where int is type(Eq) {}",
            "a `where` predicate must have the form `T is type(...)` for a generic parameter `T`",
        ),
        (
            "struct S(N: f32) {}",
            "a value parameter must be an integer, `bool`, `char` or a plain enum",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(errors(src), vec![expected.to_string()], "{src}");
    }
}

#[test]
fn declaration_errors() {
    let cases: &[(&str, &str)] = &[
        ("#[linear] struct F {}", "unknown attribute `linear` on a struct"),
        ("#[host(x)] fn f();", "`#[host]` takes no arguments"),
        (
            "#[intrinsic(vec)] struct V {}",
            "intrinsics can only be declared in `core`",
        ),
        (
            "fn f();",
            "a function without a body must be in a trait, or declared `#[host]` or `#[intrinsic]`",
        ),
        (
            "#[host] fn f() {}",
            "a `#[host]` or `#[intrinsic]` function cannot have a body",
        ),
        ("struct S { a: int, a: int }", "`a` is declared more than once"),
        ("enum E { A = 1, B = 1 }", "enum variant value 1 is used more than once"),
        ("enum(f32) E { A }", "an enum's backing type must be an integer type"),
        (
            "struct P(T: type) {} impl P(int) {}",
            "the type of an impl must be a type constructor applied to distinct parameters of the impl",
        ),
        (
            "struct P(A: type, B: type) {} impl<T> P(T, T) {}",
            "the type of an impl must be a type constructor applied to distinct parameters of the impl",
        ),
        (
            "trait Tr {} impl Tr for Self {}",
            "`Self` cannot be used in the header of an impl",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(errors(src), vec![expected.to_string()], "{src}");
    }
    assert!(errors("trait Tr { fn f(); } #[host] fn h(); struct P(T: type) {} impl<T> P(T) {}").is_empty());
}
