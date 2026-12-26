//! The package that a command works on, from the path that it is given.

use std::path::{Path, PathBuf};

use crate::Failure;

/// The root file of the package that `path` names, or that the current directory
/// is in.
pub fn root(path: Option<&Path>) -> Result<PathBuf, Failure> {
    let start = path.unwrap_or(Path::new("."));
    if start.is_dir() {
        return search(start);
    }
    if !start.exists() {
        return Err(Failure::NoFile(start.to_path_buf()));
    }
    match start.extension().and_then(|extension| extension.to_str()) {
        Some("hxl") => Ok(start.to_path_buf()),
        Some("toml") => Ok(start.with_extension("hxl")),
        _ => Err(Failure::NotAPackage(start.to_path_buf())),
    }
}

/// The root file beside the only manifest in `dir`, or in the nearest directory
/// above it that has one.
fn search(dir: &Path) -> Result<PathBuf, Failure> {
    let start = std::fs::canonicalize(dir).unwrap_or(dir.to_path_buf());
    for here in start.ancestors() {
        let mut roots: Vec<PathBuf> = std::fs::read_dir(here)
            .map_err(|error| Failure::File {
                path: here.to_path_buf(),
                reason: error.to_string(),
            })?
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|extension| extension == "toml"))
            .map(|path| path.with_extension("hxl"))
            .filter(|path| path.is_file())
            .collect();
        roots.sort();
        match &roots[..] {
            [] => {}
            [root] => return Ok(root.clone()),
            [first, second, ..] => {
                return Err(Failure::TwoPackages {
                    dir: here.to_path_buf(),
                    first: first.clone(),
                    second: second.clone(),
                });
            }
        }
    }
    Err(Failure::NoPackage(start))
}
