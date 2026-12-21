//! Tests of item signatures: functions, members of traits and impls, and
//! associated items, read through `items` and shown as text.

use super::super::{
    display,
    test_support::{app, errors, item, library, library_errors},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
    source::MemoryFileSystem,
};

/// A function's signature as `fn(A, B): R`.
fn sig(db: &mut Db, def: DefId) -> String {
    let sig = db.fn_sig(def);
    let params: Vec<String> = sig.params.iter().map(|&p| display::show(db, p)).collect();
    format!("fn({}): {}", params.join(", "), display::show(db, sig.ret))
}

#[test]
fn core_is_clean() {
    let mut db = Db::new(Box::new(MemoryFileSystem::new())).expect("core declares what the compiler names");
    let core = db.core_package();
    let found: Vec<String> = db.diagnostics(core).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(found, Vec::<String>::new());
}

/// The root of `core` binds every item its modules declare, under the
/// item's own name, so the compiler finds each by name and no two share one
/// (spec 11.5).
// rule: 11.5.1
#[test]
fn core_binds_every_item_at_its_root() {
    let mut db = Db::new(Box::new(MemoryFileSystem::new())).expect("core declares what the compiler names");
    let core = db.core_package();
    let items = db.package_items(core);
    assert!(items.modules.len() > 1, "core is split into modules");
    for &def in &items.defs {
        let data = db.def(def).clone();
        let in_module = data.parent.is_some_and(|parent| db.def(parent).kind == DefKind::Module);
        let Some(name) = data.name else { continue };
        if !in_module || (data.kind == DefKind::Module) {
            continue;
        }
        let name = db.name(name).to_string();
        assert_eq!(db.core_root(&name), Some(def), "core's root binds `{name}`");
    }
}

#[test]
fn function_signatures() {
    let (mut db, app) =
        app("fn f(a: int, b: &mut [f32], c: ?&str, d: [u8; 4], e: fn(int): bool, g: *raw void): ?List(int) { null }");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let f = item(&mut db, app, "f");
    assert_eq!(
        sig(&mut db, f),
        "fn(i64, &mut [f32], ?&str, [u8; 4], fn(i64): bool, *raw void): ?List(i64)"
    );
}

#[test]
fn generic_types_and_lengths() {
    let (mut db, app) = app("struct Grid(T: type, W: int, H: int) { cells: [T; W * H] }\n\
         struct Node(T: type) { next: ?&Self, value: T }\n\
         fn flat<T, N: int, M: int>(g: Grid(T, N, M), a: [T; N + M], b: [T; M + N]) {}");
    assert!(db.diagnostics(app).is_empty(), "{:?}", db.diagnostics(app));
    let grid = item(&mut db, app, "Grid");
    let super::super::items::AdtKind::Struct(fields) = &db.adt(grid).kind else {
        panic!("Grid is a struct")
    };
    let cells = fields[0].1;
    assert_eq!(display::show(&mut db, cells), "[T; W * H]");
    let node = item(&mut db, app, "Node");
    let super::super::items::AdtKind::Struct(fields) = &db.adt(node).kind else {
        panic!("Node is a struct")
    };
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
    let impl_def = super::super::items::children(&mut db, root)
        .iter()
        .copied()
        .find(|&d| db.def(d).kind == crate::resolve::DefKind::Impl)
        .expect("one impl");
    let impl_get = super::super::items::children(&mut db, impl_def)
        .iter()
        .copied()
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
    let bounds = generics.params[0].bounds(&db).expect("F is a type parameter");
    let first = db.types.trait_ref(db.types.at(bounds, 0));
    let shown = display::show_trait(&mut db, first);
    assert_eq!(shown, "Call(struct { i64 })<Output = i64>");
    let bounds = generics.params[1].bounds(&db).expect("T is a type parameter");
    assert_eq!(bounds.len(), 2);
}

#[test]
fn type_errors_in_signatures() {
    let cases: &[(&str, &str)] = &[
        ("fn g() {} fn f(x: g) {}", "`g` is not a type"),
        ("fn f<T: type(int)>() {}", "`int` is not a trait"),
        (
            "fn f(x: List(int, int)) {}",
            "`List` takes 1 argument(s) but 2 were given",
        ),
        ("struct G(N: int) {} fn f(x: G(int)) {}", "`int` is not a value"),
        (
            "fn f(x: [int; 9223372036854775807 + 1]) {}",
            "`9223372036854775808` is not a value of `i64`",
        ),
        ("fn f<T>(x: T::Nope) {}", "no associated type `Nope` on `T`"),
        (
            "fn f<N: f32>() {}",
            "a value parameter must be an integer, `bool`, `char` or a plain enum",
        ),
        ("fn f<T>() where 1 {}", "expected `bool`, found `{integer}`"),
        (
            "struct S(N: f32) {}",
            "a value parameter must be an integer, `bool`, `char` or a plain enum",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(errors(src), vec![expected.to_string()], "{src}");
    }
}

// rule: 12.3.3
#[test]
fn declaration_errors() {
    let cases: &[(&str, &str)] = &[
        ("#[linear] struct F {}", "unknown attribute `linear` on a struct"),
        (
            "#[syscall] fn f();",
            "`#[native]` and `#[syscall]` functions are declared only in `core` and in libraries' packages",
        ),
        (
            "#[intrinsic(list)] struct V {}",
            "intrinsics can only be declared in `core`",
        ),
        (
            "fn f();",
            "a function without a body must be in a trait, or declared `#[native]`, `#[syscall]`, or `#[intrinsic]`",
        ),
        ("struct S { a: int, a: int }", "`a` is declared more than once"),
        ("enum E { A, A }", "`A` is declared more than once"),
        ("struct G(T: type, T: type) {}", "`T` is declared more than once"),
        ("fn f<T, T>(a: T) {}", "`T` is declared more than once"),
        ("fn f<N: int>(comptime N: int) {}", "`N` is declared more than once"),
        ("#[bogus] const X: int = 1;", "unknown attribute `bogus` on a constant"),
        ("#[native] mod m {}", "unknown attribute `native` on a module"),
        ("#[resource] use core::List;", "unknown attribute `resource` on a `use`"),
        (
            "trait T { #[builtin] const C: int; }",
            "unknown attribute `builtin` on a constant",
        ),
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
    assert!(errors("trait Tr { fn f(); } struct P(T: type) {} impl<T> P(T) {}").is_empty());

    // In a library's package.
    let not_free =
        "a `#[native]` or `#[syscall]` function must be a free function without generic or comptime parameters";
    let cases: &[(&str, &str)] = &[
        ("#[native(x)] fn f();", "`#[native]` takes no arguments"),
        ("#[syscall] fn f<T>(x: T);", not_free),
        ("#[native] fn f(comptime n: int): int;", not_free),
        ("struct S {} impl S { #[syscall] fn make(): S; }", not_free),
        (
            "#[native] fn f() {}",
            "a `#[native]`, `#[syscall]`, or `#[intrinsic]` function cannot have a body",
        ),
    ];
    for (src, expected) in cases {
        assert_eq!(library_errors(src), vec![expected.to_string()], "{src}");
    }
    assert!(library_errors("#[syscall] pub fn h(); mod m { #[native] pub fn g(): int; }").is_empty());
}

#[test]
fn types_that_contain_themselves_have_no_size() {
    assert_eq!(
        errors("struct A { a: ?A }"),
        ["`A` contains itself by value, so it has no size; put the inner one behind a reference"]
    );
    assert_eq!(
        errors("struct A { b: B } struct B { list: [A; 2] }"),
        [
            "`A` contains itself by value, so it has no size; put the inner one behind a reference",
            "`B` contains itself by value, so it has no size; put the inner one behind a reference"
        ]
    );
    let fine = "struct Node(T: type) { value: T, next: ?&Node(T), children: List(Node(T)) }";
    assert_eq!(errors(fine), Vec::<String>::new());
}

// rule: 12.3.11
#[test]
fn resources_follow_their_rules() {
    const FILE: &str = "#[resource] pub struct File {}\n";
    // References to a resource pass, are stored and are copied like any.
    assert_eq!(
        library_errors(&format!(
            "{FILE}
             struct Holder {{ f: &File, all: List(&mut File), maybe: ?&File }}
             fn pass(f: &mut File): &mut File {{ let g = f; g }}
             fn keep(f: &File): Holder {{ let c = || f; Holder {{ f: c(), all: List::new(), maybe: null }} }}"
        )),
        Vec::<String>::new()
    );
    // No value of one exists.
    let cases = [
        (
            "fn f(): &File { &File {} }",
            "`File` is a resource, which only its library makes",
        ),
        (
            "fn f(x: File) {}",
            "`File` has no size, so it cannot be held by value; put it behind a reference, as `&File`",
        ),
        (
            "struct S { f: File }",
            "`File` has no size, so it cannot be held by value; put it behind a reference, as `&File`",
        ),
        (
            "fn f(x: ?File) {}",
            "`File` has no size, so it cannot be held by value; put it behind a reference, as `&File`",
        ),
        (
            "fn f(x: List(File)) {}",
            "`List(File)` holds `File` by value, which has no size; put it behind a reference",
        ),
        (
            "fn f(x: &File) { let v = *x; }",
            "`File` has no size, so it cannot be held by value; put it behind a reference, as `&File`",
        ),
        (
            "fn f(): int { @sizeof(File) }",
            "`File` has no size; `@sizeof`, `@alignof` and `@layout` take a type that can be held by value",
        ),
    ];
    for (body, expected) in cases {
        let found = library_errors(&format!("{FILE}{body}"));
        assert!(found.iter().any(|message| message == expected), "{body}: {found:?}");
    }
    // Never `Copy`.
    let (mut db, lib) = library(FILE);
    let file = item(&mut db, lib, "File");
    let ty = db
        .types
        .intern(crate::sema::ty::TyKind::Named { def: file, args: crate::sema::ty::List::EMPTY });
    assert_eq!(crate::sema::traits::copy(&mut db, ty), Some(false));
    assert_eq!(
        library_errors("#[resource] pub struct File { fd: int }"),
        ["the resource `File` cannot have fields: its state is its library's"]
    );
    assert_eq!(
        library_errors("#[resource] pub struct Pair(T: type) {}"),
        ["the resource `Pair` cannot take parameters"]
    );
    assert_eq!(
        errors("#[resource] pub struct Mine {}"),
        ["`#[resource]` types are declared only in libraries' packages"]
    );
}
