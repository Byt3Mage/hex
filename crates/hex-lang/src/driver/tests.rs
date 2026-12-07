//! Tests of the driver: programs of several packages, linking, and
//! rendered diagnostics.

use hex_vm::word;

use super::{
    Error, compile, render,
    test_support::{database, package_with, run},
};

const UTIL: &str = "pub struct V { pub x: int, pub y: int }
                    pub fn square(x: int): int { x * x }
                    pub fn dot(a: V, b: V): int { (a.x * b.x) + (a.y * b.y) }
                    pub fn first<T: type(Copy)>(a: T, b: T): T { a }";

const APP: &str = "pub fn main(k: int): int {
                       let v = util::V { x: k, y: 2 };
                       util::square(k) + util::dot(v, v) + util::first(k, 0)
                   }";

#[test]
fn packages_call_each_other() {
    let program = package_with(&[("util", UTIL), ("app", APP)], &[("app", "util")]);
    // `square` and `dot` are imported from `util`; the generic `first` is
    // compiled into `app` itself.
    let app = program
        .modules
        .iter()
        .find(|m| m.name == "app")
        .expect("`app` is compiled");
    let mut imported: Vec<(&str, &str)> = app
        .imports
        .iter()
        .map(|i| (i.module.as_str(), i.name.as_str()))
        .collect();
    imported.retain(|(module, _)| *module == "util");
    imported.sort();
    assert_eq!(imported, vec![("util", "dot"), ("util", "square")]);
    let results = run(&program, "app", "main", &[3 as word], 1).expect("`main` runs");
    assert_eq!(results[0], 9 + (9 + 4) + 3);
}

#[test]
fn package_order_does_not_matter() {
    let program = package_with(&[("app", APP), ("util", UTIL)], &[("app", "util")]);
    let results = run(&program, "app", "main", &[3 as word], 1).expect("`main` runs");
    assert_eq!(results[0], 9 + (9 + 4) + 3);
}

#[test]
fn diagnostics_are_rendered_with_their_place() {
    let mut db = database(&[("app", "pub fn main(): int {\n    nope\n}")]);
    let Err(diagnostics) = compile(&mut db) else { panic!("`nope` is not defined") };
    let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
    assert_eq!(
        messages,
        vec!["app.hxl:2:5: cannot find `nope` in this scope".to_string()]
    );
}

#[test]
fn a_frame_past_4_gib_is_an_error() {
    // 2^16 by 2^16 words is 32 GiB. Found by the fuzzer.
    let src = "struct M(N: int) { cells: [[int; N]; N] }
               pub fn main(): int { let m = M(65536) { cells: [[0; 65536]; 65536] }; m.cells[0][0] }";
    let mut db = database(&[("app", src)]);
    let Err(diagnostics) = compile(&mut db) else { panic!("the frame does not fit") };
    let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
    assert_eq!(
        messages,
        [
            "app.hxl:2:23: `main` holds more than 4 GiB of values on the stack; keep large values on the heap, as in a `List`"
        ]
    );
}

#[test]
fn a_missing_library_function_fails_to_link_by_its_path() {
    const IO: &[(&str, &str)] = &[("io.hxl", "#[syscall] pub fn log(x: int);\n#[native] pub fn now(): int;")];
    let libraries = hex_runtime::library::Libraries::<()>::default();
    for (src, kind, path) in [
        ("pub fn main(): int { io::log(1); 0 }", "syscall", "io::log"),
        ("pub fn main(): int { io::now() }", "native", "io::now"),
    ] {
        let mut db = database(&[("app", src)]);
        db.add_library("io", IO).expect("`io` is free");
        let program = compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d));
        let tables = program.program();
        match tables.link(&libraries) {
            Err(Error::NotProvided { kind: found, path: missing }) => {
                assert_eq!((found, missing.as_str()), (kind, path))
            }
            other => panic!("{src}: {:?}", other.err()),
        }
    }
}

#[test]
fn exports_are_named_by_the_shortest_path() {
    let mut fs = crate::source::MemoryFileSystem::new();
    fs.insert(
        "util.hxl",
        "pub use package::physics;\npub use package::physics::step as go;\npub fn top(): int { 1 }",
    );
    fs.insert(
        "util/physics.hxl",
        "pub fn step(x: int): int { x + 1 }\npub fn far(): int { 10 }\nfn hidden() {}",
    );
    fs.insert(
        "app.hxl",
        "pub fn main(): int { util::physics::step(1) + util::go(2) + util::top() + util::physics::far() }",
    );
    let mut db = crate::db::Db::new(Box::new(fs));
    let util = db.add_file("util", "util.hxl");
    let app = db.add_file("app", "app.hxl");
    db.add_dependency(app, util).expect("no cycle");
    let program =
        compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d.iter().map(|d| render(&db, d)).collect::<Vec<_>>()));
    let util_module = program
        .modules
        .iter()
        .find(|m| m.name == "util")
        .expect("`util` is compiled");
    let mut exported: Vec<&str> = util_module.exports.iter().map(|e| e.name.as_str()).collect();
    exported.sort();
    // `step` is reached as `go` and as `physics::step`, and named by the
    // shorter; `hidden` is not reachable.
    assert_eq!(exported, ["go", "physics::far", "top"]);
    let results = run(&program, "app", "main", &[], 1).expect("`main` runs");
    assert_eq!(results[0], 2 + 3 + 1 + 10);
}
