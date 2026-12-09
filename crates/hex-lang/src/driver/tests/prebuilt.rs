//! Library files: a package built once and linked from its unit later,
//! and the checks that decide whether its unit still fits.

use std::path::PathBuf;

use hex_link::{Image, LibraryFile};

use super::super::{
    compile, compile_with, library,
    test_support::{database, run},
};
use crate::{db::Db, fx::HashMap, resolve::PackageId};

const MATH: &str = "pub fn twice(x: int): int { x * 2 }
                    pub fn pick<T: type(Copy)>(c: bool, a: T, b: T): T { if c { a } else { b } }";

const UTIL: &str = "pub struct V { pub x: int, pub y: int }
                    pub fn dot(a: V, b: V): int { (a.x * b.x) + (a.y * b.y) }
                    pub fn grow(v: V): V { V { x: math::twice(v.x), y: math::pick(true, v.y, 0) } }
                    pub fn first<T: type(Copy)>(a: T, b: T): T { a }";

const APP: &str = "pub fn main(): int {
                       let v = util::grow(util::V { x: 3, y: 4 });
                       util::dot(v, v) + util::first(10, 0)
                   }";

/// The package named `name` in `db`.
fn package(db: &mut Db, name: &str) -> PackageId {
    let symbol = db.interner.intern(name);
    db.package_by_name(symbol).expect("the package is added")
}

/// A database of `math`, `util` and `app`, each depending on the one
/// before, `util` with the text `util` and `math` with `math`.
fn program(math: &str, util: &str) -> Db {
    let mut db = database(&[("math", math), ("util", util), ("app", APP)]);
    let (math, util, app) = (
        package(&mut db, "math"),
        package(&mut db, "util"),
        package(&mut db, "app"),
    );
    db.add_dependency(util, math).expect("no cycle");
    db.add_dependency(app, util).expect("no cycle");
    db
}

/// `util`'s library file, built in the program of `program(MATH, UTIL)`.
fn util_file() -> LibraryFile {
    let mut db = program(MATH, UTIL);
    let units = compile(&mut db).unwrap_or_else(|d| panic!("{d:?}"));
    let util = package(&mut db, "util");
    let unit = units
        .into_iter()
        .find(|unit| unit.module.name == "util")
        .expect("`util` is compiled");
    library::library_file(&mut db, util, unit)
}

/// A database of `math` with the text `math`, `app`, and `util` from
/// `file`, wired as `program` wires them.
fn with_library(math: &str, file: &LibraryFile) -> (Db, PackageId) {
    let mut db = database(&[("math", math), ("app", APP)]);
    let util = library::add(&mut db, PathBuf::from("util.hxlib"), file).expect("`util` is free");
    let (math, app) = (package(&mut db, "math"), package(&mut db, "app"));
    db.add_dependency(util, math).expect("no cycle");
    db.add_dependency(app, util).expect("no cycle");
    (db, util)
}

// rule: 12.2.5, 12.2.6
#[test]
fn a_library_file_links_as_built() {
    let file = util_file();
    assert_eq!(file.name, "util");
    assert_eq!(file.dependencies, ["math"]);
    assert_eq!(
        file.hashes.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
        ["math"]
    );
    assert_eq!(file.files, [("util.hxl".to_string(), UTIL.to_string())]);
    // Written and read back, it is the same file.
    let bytes = file.encode().expect("the file encodes");
    let file = LibraryFile::decode(&bytes).expect("the file reads back");

    let (mut db, util) = with_library(MATH, &file);
    assert!(library::fits(&mut db, util, &file));
    let mut prebuilt = HashMap::default();
    prebuilt.insert(util, file.unit.clone());
    let units = compile_with(&mut db, prebuilt).unwrap_or_else(|d| panic!("{d:?}"));
    // `util`'s unit is the one given, and `app` instantiates `util::first`
    // from its sources.
    let given = units
        .iter()
        .find(|unit| unit.module.name == "util")
        .expect("`util` is linked");
    assert_eq!(given.encode(), file.unit.encode());
    let image = Image::new(units).expect("the units are well formed");
    let results = run(&image, "app", "main", &[], 1).expect("`main` runs");
    assert_eq!(results[0], (36 + 16) + 10);
}

#[test]
fn compiling_again_gives_the_same_unit() {
    // A cached unit stands for compiling again, so the two must agree.
    let first = util_file();
    let second = util_file();
    assert_eq!(first.unit.encode(), second.unit.encode());
    assert_eq!(first.encode(), second.encode());
}

// rule: 12.2.7
#[test]
fn a_unit_that_no_longer_fits_is_not_used() {
    let file = util_file();
    // Its own sources changed in the file.
    let mut edited = file.clone();
    edited.files[0].1.push_str("\npub fn extra(): int { 0 }");
    let (mut db, util) = with_library(MATH, &edited);
    assert!(!library::fits(&mut db, util, &edited));
    // Another compiler built it.
    let mut other = file.clone();
    other.compiler = "hex-0".to_string();
    let (mut db, util) = with_library(MATH, &other);
    assert!(!library::fits(&mut db, util, &other));
    // A package it depends on changed, which its unit may have inlined.
    let changed = MATH.replace("x * 2", "x * 3");
    let (mut db, util) = with_library(&changed, &file);
    assert!(!library::fits(&mut db, util, &file));
    // Compiled from its sources instead, the program sees the change.
    let units = compile(&mut db).unwrap_or_else(|d| panic!("{d:?}"));
    let image = Image::new(units).expect("the units are well formed");
    let results = run(&image, "app", "main", &[], 1).expect("`main` runs");
    assert_eq!(results[0], (81 + 16) + 10);
    // Unchanged, it fits.
    let (mut db, util) = with_library(MATH, &file);
    assert!(library::fits(&mut db, util, &file));
}

#[test]
fn diagnostics_name_a_library_files_sources_by_its_path() {
    let file = util_file();
    let mut db = database(&[("math", MATH), ("app", "pub fn main(): int { util::dot(1, 2) }")]);
    let util = library::add(&mut db, PathBuf::from("vendor/util.hxlib"), &file).expect("`util` is free");
    let (math, app) = (package(&mut db, "math"), package(&mut db, "app"));
    db.add_dependency(util, math).expect("no cycle");
    db.add_dependency(app, util).expect("no cycle");
    let mut prebuilt = HashMap::default();
    prebuilt.insert(util, file.unit.clone());
    let diagnostics = compile_with(&mut db, prebuilt).expect_err("`dot` takes two `V`s");
    let rendered: Vec<String> = diagnostics.iter().map(|d| super::super::render(&db, d)).collect();
    assert!(
        rendered.iter().all(|message| message.starts_with("app.hxl:")),
        "{rendered:?}"
    );
    // The library's own files are named under the library file's path.
    let files = &db.package_items(util).files.clone();
    let root = db.sources.get(files[0]).path.clone();
    assert_eq!(root, PathBuf::from("vendor/util.hxlib/util.hxl"));
}

#[test]
fn a_packages_files_are_its_directory() {
    let mut fs = crate::source::MemoryFileSystem::new();
    fs.insert("game.hxl", "pub fn main(): int { physics::step(1) }");
    fs.insert("game/physics.hxl", "pub fn step(x: int): int { collide::hit() + x }");
    fs.insert("game/physics/collide.hxl", "pub fn hit(): int { 1 }");
    fs.insert("game/notes.txt", "not a module");
    fs.insert("other.hxl", "pub fn beside(): int { 0 }");
    let mut db = Db::new(Box::new(fs)).expect("core declares what the compiler names");
    let game = db.add_file("game", "game.hxl");
    let paths: Vec<String> = library::sources(&mut db, game)
        .into_iter()
        .map(|(path, _)| path)
        .collect();
    // The root first, then every `.hxl` file under `game/`; neither the
    // text file nor the file beside the root belongs to the package.
    assert_eq!(paths, ["game.hxl", "game/physics.hxl", "game/physics/collide.hxl"]);
    // The resolver finds the same files.
    let mut resolved: Vec<String> = db
        .package_items(game)
        .files
        .clone()
        .into_iter()
        .map(|file| db.sources.get(file).path.to_string_lossy().replace('\\', "/"))
        .collect();
    resolved[1..].sort();
    assert_eq!(resolved, paths);
}
