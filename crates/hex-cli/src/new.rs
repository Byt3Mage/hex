//! `hex new path`: a new package in the directory `path`, named after its
//! last part.
//!
//! ```text
//! path/
//!   .gitignore   leaves out the build cache, `.hex`
//!   name.hxl     the root file, with a `main` that prints a greeting
//!   name.toml    the manifest, with no dependencies
//! ```
//!
//! The directory must not exist, so nothing is ever overwritten.

use std::path::{Path, PathBuf};

use crate::{load, run::Failure};

/// Makes the package at `dir`, giving its root file.
pub fn package(dir: &Path) -> Result<PathBuf, Failure> {
    let bad = || Failure::BadPackageName { name: dir.display().to_string() };
    let name = dir.file_name().and_then(|name| name.to_str()).ok_or_else(bad)?;
    let root = dir.join(name).with_extension("hxl");
    load::package_name(&root).map_err(|_| Failure::BadPackageName { name: name.to_string() })?;
    if dir.exists() {
        return Err(Failure::Exists { path: dir.to_path_buf() });
    }
    let failed = |path: &Path, error: std::io::Error| Failure::Write {
        path: path.to_path_buf(),
        reason: error.to_string(),
    };
    std::fs::create_dir_all(dir).map_err(|error| failed(dir, error))?;
    let files = [
        (
            root.clone(),
            format!("pub fn main() {{\n    @println(\"Hello from {name}!\");\n}}\n"),
        ),
        (root.with_extension("toml"), "dependencies = []\n".to_string()),
        (dir.join(".gitignore"), ".hex/\n".to_string()),
    ];
    for (path, text) in files {
        std::fs::write(&path, text).map_err(|error| failed(&path, error))?;
    }
    Ok(root)
}
