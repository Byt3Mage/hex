//! Finding the package a command works on.
//!
//! A path on the command line names a root file, `name.hxl`, a manifest,
//! `name.toml`, or a directory. Without one, the directory is the current
//! one. From a directory, the package is found by its manifest: the
//! directory, or the nearest one above it, holding a manifest `name.toml`
//! beside a root file `name.hxl` is the package's, and that root file is
//! the package. A directory with two such pairs is refused, naming both. A
//! root file without a manifest is a package too, but only named on the
//! command line, as a directory of loose scripts would otherwise be
//! ambiguous.

use std::path::{Path, PathBuf};

use crate::{manifest, run::Failure};

/// The root file of the package `path` names, or that the current
/// directory is in when there is none.
pub fn root(path: Option<&Path>) -> Result<PathBuf, Failure> {
    let start = match path {
        Some(path) => path.to_path_buf(),
        None => std::env::current_dir().map_err(|error| Failure::NoPackage {
            start: PathBuf::from("."),
            reason: error.to_string(),
        })?,
    };
    if start.is_dir() {
        return search(&start);
    }
    match start.extension().and_then(|e| e.to_str()) {
        Some("hxl") => Ok(start),
        Some("toml") => {
            if !start.is_file() {
                return Err(Failure::Manifest { path: start, reason: "not found".to_string() });
            }
            Ok(start.with_extension("hxl"))
        }
        _ if !start.exists() => Err(Failure::NoRoot { path: start }),
        _ => Err(Failure::NotAPackage { path: start }),
    }
}

/// The root file of the package of `dir`: the first directory from `dir`
/// up that holds one manifest beside its root file.
fn search(dir: &Path) -> Result<PathBuf, Failure> {
    let start = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let mut current = Some(start.as_path());
    while let Some(here) = current {
        match roots_in(here)?.as_slice() {
            [] => current = here.parent(),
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
    Err(Failure::NoPackage {
        start,
        reason: "neither it nor a directory above it holds a manifest `name.toml` beside a root file `name.hxl`"
            .to_string(),
    })
}

/// The root files in `dir` that have a manifest beside them, sorted.
fn roots_in(dir: &Path) -> Result<Vec<PathBuf>, Failure> {
    let entries = std::fs::read_dir(dir).map_err(|error| Failure::NoPackage {
        start: dir.to_path_buf(),
        reason: error.to_string(),
    })?;
    let mut roots = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("toml") || !path.is_file() {
            continue;
        }
        let root = path.with_extension("hxl");
        if root.is_file() && (manifest::of(&root) == path) {
            roots.push(root);
        }
    }
    roots.sort();
    Ok(roots)
}
