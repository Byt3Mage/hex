//! The manifest of a package, `game.toml` beside `game.hxl` (spec 4.1.8):
//!
//! ```toml
//! dependencies = ["std", "../math/math.hxl"]
//!
//! [link.vulkan]
//! windows = "vulkan-1"
//!
//! [set.game]
//! NUM_THREADS = 8
//! sound.VOICES = 64
//! ```
//!
//! A dependency is the path of a root file, or the name of a library: that of a file in
//! the folder `library`, which is found where this crate was built.
//!
//! What `set` gives is for a program of which the package is the root (spec 14.1.9). Each table
//! is a package or a module, and each value is for the constant with its path.

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use toml::{Table, Value};

use hex_compiler::config::Settings;

use crate::Failure;

#[derive(Debug, Default)]
pub struct Manifest {
    /// The root file of each
    pub dependencies: Vec<PathBuf>,
    /// What a linked library is called on this operating system, by its name in
    /// the source
    pub links: HashMap<String, String>,
    pub settings: Settings,
}

/// The folder that has `base` and `std`.
pub fn libraries() -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repository = here.ancestors().nth(2).expect("the crate is in `crates/hexc`");
    repository.join("library")
}

/// The root file of the library `name`, or why there is none.
fn library(name: &str) -> Result<PathBuf, String> {
    let folder = libraries();
    let root = folder.join(format!("{name}.hxl"));
    let folder_shown = folder.display();
    match (folder.is_dir(), root.is_file()) {
        (true, true) => Ok(root),
        (true, false) => Err(format!(
            "there is no library `{name}` in `{folder_shown}`; any other package is named by the path of its root file"
        )),
        (false, _) => Err(format!(
            "the libraries were in `{folder_shown}`, which is gone; install `hexc` again from where they are now"
        )),
    }
}

/// The manifest of the package whose root file is `root`. A package needs none.
pub fn of(root: &Path) -> Result<Manifest, Failure> {
    let path = root.with_extension("toml");
    let mut manifest = Manifest::default();
    let Ok(text) = std::fs::read_to_string(&path) else { return Ok(manifest) };
    let wrong = |reason: String| Failure::Manifest { path: path.clone(), reason };
    let table: Table = text
        .parse()
        .map_err(|error: toml::de::Error| wrong(error.message().to_string()))?;
    for (key, value) in &table {
        match (key.as_str(), value) {
            ("dependencies", Value::Array(all)) => {
                for own in all {
                    let Value::String(own) = own else {
                        return Err(wrong(
                            "a dependency is a text: the path of a root file, or the name of a library".to_string(),
                        ));
                    };
                    manifest.dependencies.push(match own.ends_with(".hxl") {
                        true => path.with_file_name("").join(own),
                        false => library(own).map_err(&wrong)?,
                    });
                }
            }
            ("link", Value::Table(all)) => {
                for (name, names) in all {
                    match names.get(std::env::consts::OS) {
                        Some(Value::String(own)) => _ = manifest.links.insert(name.clone(), own.clone()),
                        None if names.is_table() => {}
                        _ => return Err(wrong(format!("`link.{name}` gives a name for each operating system"))),
                    }
                }
            }
            ("set", Value::Table(all)) => settings(all, "", &mut manifest.settings).map_err(&wrong)?,
            ("dependencies", _) => return Err(wrong("`dependencies` is a list".to_string())),
            _ => return Err(wrong(format!("there is no key `{key}`"))),
        }
    }
    Ok(manifest)
}

/// Adds each value in `table` to `found`, by the path that is after `path`.
fn settings(table: &Table, path: &str, found: &mut Settings) -> Result<(), String> {
    for (name, value) in table {
        let path = if path.is_empty() { name.clone() } else { format!("{path}::{name}") };
        let text = match value {
            Value::Table(inner) => {
                settings(inner, &path, found)?;
                continue;
            }
            Value::String(text) => text.clone(),
            Value::Integer(number) => number.to_string(),
            Value::Float(number) => number.to_string(),
            Value::Boolean(is_true) => is_true.to_string(),
            Value::Array(_) | Value::Datetime(_) => {
                return Err(format!("the value of `{path}` is a number, a text, `true`, or `false`"));
            }
        };
        found.insert(path, text);
    }
    Ok(())
}
