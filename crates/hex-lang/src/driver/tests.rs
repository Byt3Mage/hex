//! Tests of the driver: programs of several packages, linking, and
//! rendered diagnostics.

use hex_vm::word;

use super::{
    Error, compile, render,
    test_support::{database, package, run},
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
    let program = package(&[("util", UTIL), ("app", APP)]);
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
    let program = package(&[("app", APP), ("util", UTIL)]);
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
        vec!["app/main.hxl:2:5: cannot find `nope` in this scope".to_string()]
    );
}

#[test]
fn a_missing_host_function_fails_to_link() {
    let program = package(&[("app", "#[host] fn log(x: int);\npub fn main(): int { log(1); 0 }")]);
    let tables = program.program();
    assert!(matches!(tables.link(&[]), Err(Error::Link(_))));
}
