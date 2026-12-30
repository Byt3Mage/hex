//! A package and all that it depends on, given to the compiler.

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use hex_compiler::{
    config::Settings,
    db::{Db, PackageError},
    library,
    resolve::PackageId,
    source::OsFileSystem,
    target::Target,
};
use hex_syntax::token::keyword;

use crate::{Failure, manifest};

pub struct Loaded {
    pub db: Db,
    pub package: PackageId,
    /// Every package of the program, its own first and then as they are found
    pub all: Vec<PackageId>,
    /// What each linked library is called on the system of the target, by its name in the source
    pub links: HashMap<String, String>,
}

/// The program for `target` whose root file is `root`. What `settings` gives a constant comes
/// before what the manifest of the root package does.
pub fn program(root: &Path, target: Target, settings: &Settings) -> Result<Loaded, Failure> {
    let mut db = Db::new(Box::new(OsFileSystem), library::CORE);
    db.target = target;
    db.settings = manifest::of(root)?.settings;
    db.settings.extend(settings.clone());
    let mut loader = Loader { db, known: HashMap::new(), links: HashMap::new() };
    let package = loader.package(root)?;
    let wrong = loader.db.check_settings();
    if !wrong.is_empty() {
        let wrong: Vec<String> = wrong.iter().map(|error| format!("error: {error}")).collect();
        return Err(Failure::Program(wrong.join("\n")));
    }
    let mut all: Vec<PackageId> = loader.known.into_values().collect();
    all.sort_by_key(|id| (*id != package, *id));
    Ok(Loaded { db: loader.db, package, all, links: loader.links })
}

struct Loader {
    db: Db,
    /// The packages so far, by the whole path of the root file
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
        let os = self.db.target.os;
        let own = manifest.links.into_iter().filter(|((on, _), _)| *on == os);
        self.links.extend(own.map(|((_, library), name)| (library, name)));
        for dependency in &manifest.dependencies {
            let on = self.package(dependency)?;
            let added = self.db.add_dependency(id, on);
            added.map_err(|error| twice(&root.with_extension("toml"), error))?;
        }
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
