//! Finding every package of a program: the package named on the command
//! line and, through manifests, all its dependencies. Each is registered
//! with the compiler's database under the name of its root file, and each
//! dependency is declared, so a cycle or two packages of one name are
//! refused here.
//!
//! A dependency may be a library file (spec 12.2.5), whose sources are
//! registered from the file. Its own dependencies are the packages of the
//! program with the names its file lists, found once every package is
//! registered (spec 12.2.6).

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use hex_lang::{
    db::Db,
    driver::library::{self, EXTENSION},
    resolve::PackageId,
};
use hex_link::LibraryFile;

use crate::{manifest, run::Failure};

/// The packages of a program: the one named on the command line, and each
/// package that came from a library file, with its file.
pub struct Loaded {
    pub package: PackageId,
    pub libraries: Vec<(PackageId, LibraryFile)>,
}

/// Registers the package whose root file is `root` and, before it, all its
/// dependencies.
pub fn package(db: &mut Db, root: &Path) -> Result<Loaded, Failure> {
    let mut loader = Loader { db, loaded: HashMap::new(), libraries: Vec::new() };
    let package = loader.load(root)?;
    loader.wire_libraries()?;
    Ok(Loaded {
        package,
        libraries: loader
            .libraries
            .into_iter()
            .map(|(package, _, file)| (package, file))
            .collect(),
    })
}

struct Loader<'a> {
    db: &'a mut Db,
    /// Every package registered, by its root file's or library file's
    /// canonical path.
    loaded: HashMap<PathBuf, PackageId>,
    /// Every package registered from a library file, with the file's path
    /// and the file.
    libraries: Vec<(PackageId, PathBuf, LibraryFile)>,
}

impl Loader<'_> {
    fn load(&mut self, root: &Path) -> Result<PackageId, Failure> {
        let missing = || Failure::NoRoot { path: root.to_path_buf() };
        let canonical = std::fs::canonicalize(root).map_err(|_| missing())?;
        if let Some(&package) = self.loaded.get(&canonical) {
            return Ok(package);
        }
        if root.extension().and_then(|e| e.to_str()) == Some(EXTENSION) {
            let package = self.load_library(root)?;
            self.loaded.insert(canonical, package);
            return Ok(package);
        }
        let name = package_name(root)?;
        let symbol = self.db.interner.intern(&name);
        if self.db.package_by_name(symbol).is_some() {
            return Err(Failure::SameName { name, path: root.to_path_buf() });
        }
        let package = self.db.add_file(&name, root);
        self.loaded.insert(canonical, package);
        for dependency in manifest::dependencies(&manifest::of(root))? {
            let dep = self.load(&dependency)?;
            self.db
                .add_dependency(package, dep)
                .map_err(|_| Failure::Cycle { from: name.clone(), to: dependency.clone() })?;
        }
        Ok(package)
    }

    /// Registers the package of the library file at `path`, its sources
    /// under that path.
    fn load_library(&mut self, path: &Path) -> Result<PackageId, Failure> {
        let bad = |reason: String| Failure::LibraryFile { path: path.to_path_buf(), reason };
        let bytes = std::fs::read(path).map_err(|error| bad(error.to_string()))?;
        let file = LibraryFile::decode(&bytes).map_err(|error| bad(error.to_string()))?;
        // The package keeps the name it was built under, which the file's
        // name need not repeat.
        let package = library::add(self.db, path.to_path_buf(), &file)
            .map_err(|_| Failure::SameName { name: file.name.clone(), path: path.to_path_buf() })?;
        self.libraries.push((package, path.to_path_buf(), file));
        Ok(package)
    }

    /// Declares each library file's dependencies: the program's packages of
    /// the names its file lists.
    fn wire_libraries(&mut self) -> Result<(), Failure> {
        for (package, path, file) in &self.libraries {
            for name in &file.dependencies {
                let symbol = self.db.interner.intern(name);
                let Some(dependency) = self.db.package_by_name(symbol) else {
                    return Err(Failure::LibraryFile {
                        path: path.clone(),
                        reason: format!("it depends on `{name}`, which is not a package of the program"),
                    });
                };
                self.db
                    .add_dependency(*package, dependency)
                    .map_err(|_| Failure::Cycle { from: file.name.clone(), to: PathBuf::from(name) })?;
            }
        }
        Ok(())
    }
}

/// The package name of the root file `root`: its name without `.hxl`,
/// which must be an identifier and not a keyword.
pub fn package_name(root: &Path) -> Result<String, Failure> {
    let bad = || Failure::BadName { path: root.to_path_buf() };
    if root.extension().and_then(|e| e.to_str()) != Some("hxl") {
        return Err(bad());
    }
    let name = root.file_stem().and_then(|s| s.to_str()).ok_or_else(bad)?;
    let mut chars = name.chars();
    let identifier = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || (c == '_'))
        && chars.all(|c| c.is_ascii_alphanumeric() || (c == '_'))
        && (name != "_")
        && hex_lang::syntax::token::keyword(name).is_none();
    match identifier {
        true => Ok(name.to_string()),
        false => Err(bad()),
    }
}
