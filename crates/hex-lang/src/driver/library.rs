//! Library files (spec 12.2.5 to 12.2.8): a package's sources and its unit,
//! written once the package compiles, and trusted later in place of
//! compiling it again.
//!
//! A unit fits a program when the compiler that built it is this one, the
//! package's sources are the ones it was built from, and so is every
//! package those sources could name, directly or not: its dependencies,
//! theirs, and the installed libraries' packages, which every package can
//! name. Each of those can change the unit's code, through the generic
//! instances and inlined bodies compiled into it. `core` is part of the
//! compiler, so the compiler's name covers it.
//!
//! ```text
//! let file = library::library_file(&db, package, unit);    // after a compile
//! std::fs::write("game.hxlib", file.encode())?;
//! ...
//! let package = library::add(&mut db, path, &file)?;        // its sources, by path under `path`
//! if library::fits(&mut db, package, &file) {
//!     prebuilt.insert(package, file.unit);                   // for `compile_with`
//! }
//! ```

use std::path::{Path, PathBuf};

use hex_link::{LibraryFile, Unit};

use crate::{
    db::{AddPackageError, Db},
    resolve::PackageId,
};

/// The name of this compiler: a hash of every source it is built from
/// (`build.rs`).
pub const COMPILER: &str = env!("HEX_COMPILER");

/// The extension of a library file.
pub const EXTENSION: &str = "hxlib";

/// The files of `package`, each by its path under the package's directory,
/// the root file first and the rest by path: the root file `name.hxl` and
/// every `.hxl` file under the directory `name/` beside it, which are the
/// files the module tree is made of (spec 4.1.2 to 4.1.4). They are found
/// by walking the directory, not by collecting the package's items, so no
/// file is parsed: a package whose unit still fits is never parsed at all.
/// A file that cannot be read is left out, as the resolver leaves it out.
pub fn sources(db: &mut Db, package: PackageId) -> Vec<(String, String)> {
    let root = db.package(package).root.clone();
    let dir = root.parent().map(PathBuf::from).unwrap_or_default();
    let mut paths = vec![root.clone()];
    if let Some(stem) = root.file_stem() {
        walk(db, &dir.join(stem), &mut paths);
    }

    let mut sources = Vec::with_capacity(paths.len());
    for path in paths {
        let Some(file) = db.load_file(&path) else { continue };
        let relative = path.strip_prefix(&dir).unwrap_or(&path);
        // The same path on every system, so a hash means the same files
        // wherever it was made.
        let relative = relative.to_string_lossy().replace('\\', "/");
        sources.push((relative, db.sources.get(file).text.clone()));
    }
    // By the paths as written, so the order is the same on every system.
    if let Some((_, rest)) = sources.split_first_mut() {
        rest.sort();
    }
    sources
}

/// Adds the path of every `.hxl` file under the directory `dir`, at any
/// depth, to `paths`.
fn walk(db: &Db, dir: &Path, paths: &mut Vec<PathBuf>) {
    for entry in db.fs_entries(dir) {
        let path = dir.join(&entry.name);
        if entry.is_dir {
            walk(db, &path, paths);
        } else if entry.name.ends_with(".hxl") {
            paths.push(path);
        }
    }
}

/// The hash of `package`'s files (`hex_link::source_hash`).
pub fn source_hash(db: &mut Db, package: PackageId) -> u128 {
    let files = sources(db, package);
    hex_link::source_hash(files.iter().map(|(path, text)| (path.as_str(), text.as_str())))
}

/// The name and source hash of every package `package` could name, other
/// than itself and `core`: its dependencies, directly or not, and the
/// libraries' packages; sorted by name.
pub fn hashes(db: &mut Db, package: PackageId) -> Vec<(String, u128)> {
    let core = db.core_package();
    let mut reached = Vec::new();
    let mut stack: Vec<PackageId> = db.package(package).deps.clone();
    stack.extend(db.packages().filter(|&library| db.is_library(library)));
    while let Some(next) = stack.pop() {
        if (next == package) || (next == core) || reached.contains(&next) {
            continue;
        }
        reached.push(next);
        stack.extend(db.package(next).deps.iter().copied());
    }
    let mut hashes: Vec<(String, u128)> = reached
        .into_iter()
        .map(|next| (db.name(db.package(next).name).to_string(), source_hash(db, next)))
        .collect();
    hashes.sort();
    hashes
}

/// The library file of `package`, whose unit is `unit`, built from the
/// sources in `db` by this compiler.
pub fn library_file(db: &mut Db, package: PackageId, unit: Unit) -> LibraryFile {
    let files = sources(db, package);
    let dependencies = db
        .package(package)
        .deps
        .iter()
        .map(|&dep| db.name(db.package(dep).name).to_string())
        .collect();
    LibraryFile {
        compiler: COMPILER.to_string(),
        name: db.name(db.package(package).name).to_string(),
        sources: hex_link::source_hash(files.iter().map(|(path, text)| (path.as_str(), text.as_str()))),
        dependencies,
        hashes: hashes(db, package),
        files,
        unit,
    }
}

/// Adds the package of the library file `file`, read from `path`, with its
/// files under `path`, so diagnostics name them as `path/name.hxl`. Its
/// dependencies are added by whoever finds them (spec 12.2.6).
pub fn add(db: &mut Db, path: PathBuf, file: &LibraryFile) -> Result<PackageId, AddPackageError> {
    db.add_files(&file.name, path, file.files.iter().cloned())
}

/// Whether `file`'s unit fits `package` as `db` holds it now: this compiler
/// built it, from these sources, against packages with these sources
/// (spec 12.2.7).
pub fn fits(db: &mut Db, package: PackageId, file: &LibraryFile) -> bool {
    (file.compiler == COMPILER)
        && (file.name == db.name(db.package(package).name))
        && (file.sources == source_hash(db, package))
        && (file.hashes == hashes(db, package))
}
