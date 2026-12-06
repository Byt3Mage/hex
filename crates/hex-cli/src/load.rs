//! Finding every package of a program: the package named on the command
//! line and, through manifests, all its dependencies. Each is registered
//! with the compiler's database under the name of its root file, and each
//! dependency is declared, so a cycle or two packages of one name are
//! refused here.

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use hex_lang::{db::Db, resolve::PackageId};

use crate::{manifest, run::Failure};

/// Registers the package whose root file is `root` and, before it, all its
/// dependencies, giving the package.
pub fn package(db: &mut Db, root: &Path) -> Result<PackageId, Failure> {
    let mut loader = Loader { db, loaded: HashMap::new() };
    loader.load(root)
}

struct Loader<'a> {
    db: &'a mut Db,
    /// Every package registered, by its root file's canonical path.
    loaded: HashMap<PathBuf, PackageId>,
}

impl Loader<'_> {
    fn load(&mut self, root: &Path) -> Result<PackageId, Failure> {
        let missing = || Failure::NoRoot { path: root.to_path_buf() };
        let canonical = std::fs::canonicalize(root).map_err(|_| missing())?;
        if let Some(&package) = self.loaded.get(&canonical) {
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
}

/// The package name of the root file `root`: its name without `.hxl`,
/// which must be an identifier and not a keyword.
fn package_name(root: &Path) -> Result<String, Failure> {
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
