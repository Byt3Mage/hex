//! A package and all that it depends on, given to the compiler.

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use hex_compiler::{
    db::{Db, PackageError},
    library,
    resolve::PackageId,
    source::OsFileSystem,
};
use hex_syntax::token::keyword;

use crate::{
    Failure,
    manifest::{self, Dependency},
};

/// The libraries that come with the compiler, beside `core`
const LIBRARIES: &[(&str, &[(&str, &str)])] = &[("std", library::STD)];

pub struct Loaded {
    pub db: Db,
    pub package: PackageId,
    /// Every package of the program, its own first and then as they are found
    pub all: Vec<PackageId>,
    pub links: HashMap<String, String>,
}

/// The program whose root file is `root`.
pub fn program(root: &Path) -> Result<Loaded, Failure> {
    let db = Db::new(Box::new(OsFileSystem), library::CORE);
    let mut loader = Loader { db, known: HashMap::new(), links: HashMap::new() };
    let package = loader.package(root)?;
    let mut all: Vec<PackageId> = loader.known.into_values().collect();
    all.sort_by_key(|id| (*id != package, *id));
    Ok(Loaded { db: loader.db, package, all, links: loader.links })
}

struct Loader {
    db: Db,
    /// The packages so far, by the whole path of the root file, or the name of a
    /// library
    known: HashMap<PathBuf, PackageId>,
    links: HashMap<String, String>,
}

impl Loader {
    fn package(&mut self, root: &Path) -> Result<PackageId, Failure> {
        let whole = std::fs::canonicalize(root).map_err(|_| Failure::NoFile(root.to_path_buf()))?;
        if let Some(&known) = self.known.get(&whole) {
            return Ok(known);
        }
        let name = name(root)?;
        let id = self.db.add_package(&name, root).map_err(|error| twice(root, error))?;
        self.known.insert(whole, id);
        let manifest = manifest::of(root)?;
        self.links.extend(manifest.links);
        for dependency in &manifest.dependencies {
            let on = match dependency {
                Dependency::Package(path) => self.package(path)?,
                Dependency::Library(name) => self.library(root, name)?,
            };
            let added = self.db.add_dependency(id, on);
            added.map_err(|error| twice(&root.with_extension("toml"), error))?;
        }
        Ok(id)
    }

    /// The library `name`, which the package of `root` uses.
    fn library(&mut self, root: &Path, name: &str) -> Result<PackageId, Failure> {
        if let Some(&known) = self.known.get(Path::new(name)) {
            return Ok(known);
        }
        let Some((_, files)) = LIBRARIES.iter().find(|library| library.0 == name) else {
            let reason = format!("no library `{name}` comes with the compiler; a package is named by its root file");
            return Err(Failure::Manifest { path: root.with_extension("toml"), reason });
        };
        let id = self.db.add_given(name, files).map_err(|error| twice(root, error))?;
        self.known.insert(PathBuf::from(name), id);
        Ok(id)
    }
}

fn twice(path: &Path, error: PackageError) -> Failure {
    Failure::File {
        path: path.to_path_buf(),
        reason: error.to_string(),
    }
}

/// The name of the package whose root file is `root`.
pub fn name(root: &Path) -> Result<String, Failure> {
    let bad = || Failure::BadName(root.to_path_buf());
    let name = root.file_stem().and_then(|name| name.to_str()).ok_or_else(bad)?;
    let is_word = |letter: char| letter.is_ascii_alphanumeric() || (letter == '_');
    let starts = name.starts_with(|first: char| first.is_ascii_alphabetic() || (first == '_'));
    let fits = starts && name.chars().all(is_word) && (name != "_") && keyword(name).is_none();
    match fits && root.extension().is_some_and(|extension| extension == "hxl") {
        true => Ok(name.to_string()),
        false => Err(bad()),
    }
}
