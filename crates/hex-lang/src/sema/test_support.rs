//! Helpers shared by the semantic-analysis tests: a database holding one
//! package written in a string, and ways to reach its items and errors.

use crate::{
    db::Db,
    diagnostics::DiagnosticKind,
    resolve::{DefId, PackageId},
    sema::ty::TyId,
    source::MemoryFileSystem,
};

/// A database with one package, `app`, whose root file is `src`.
pub fn app(src: &str) -> (Db, PackageId) {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", src);
    let mut db = Db::new(Box::new(fs)).expect("core declares what the compiler names");
    let app = db.add_file("app", "app.hxl");
    (db, app)
}

/// The item `name` at the root of `package`.
pub fn item(db: &mut Db, package: PackageId, name: &str) -> DefId {
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    items.modules[&items.root].items[&symbol]
}

/// An item bound at the root of `core` by name, public or private.
pub fn core(db: &mut Db, name: &str) -> DefId {
    db.core_root(name).unwrap_or_else(|| panic!("core binds `{name}`"))
}

/// The parameter types of `fn probe` in `src`, with the database. Tests
/// write the types they need as `probe`'s parameters, so the types come
/// from real source.
pub fn probe(src: &str) -> (Db, PackageId, Vec<TyId>) {
    let (mut db, app) = app(src);
    let probe = item(&mut db, app, "probe");
    let params = db.fn_sig(probe).params.clone();
    (db, app, params)
}

/// The type errors of `src`, as messages.
pub fn errors(src: &str) -> Vec<String> {
    let (mut db, app) = app(src);
    sema_errors(&mut db, app)
}

/// A database with one library's package, `lib`, whose root file is `src`.
pub fn library(src: &str) -> (Db, PackageId) {
    let files: &'static [(&'static str, &'static str)] =
        Box::leak(Box::new([("lib.hxl", &*Box::leak(src.to_string().into_boxed_str()))]));
    let mut db = Db::new(Box::new(MemoryFileSystem::new())).expect("core declares what the compiler names");
    let lib = db.add_library("lib", files).expect("`lib` is free");
    (db, lib)
}

/// The type errors of `src` as the root file of a library's package,
/// `lib`, as messages.
pub fn library_errors(src: &str) -> Vec<String> {
    let (mut db, lib) = library(src);
    sema_errors(&mut db, lib)
}

/// The type errors of `package`, as messages.
fn sema_errors(db: &mut Db, package: PackageId) -> Vec<String> {
    db.diagnostics(package)
        .into_iter()
        .filter_map(|d| match d.kind {
            DiagnosticKind::Sema(kind) => Some(kind.to_string()),
            _ => None,
        })
        .collect()
}
