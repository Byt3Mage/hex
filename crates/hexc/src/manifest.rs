//! The manifest of a package, `game.toml` beside `game.hxl` (spec 4.1.8):
//!
//! ```toml
//! dependencies = ["std", "../math/math.hxl"]
//!
//! [link.vulkan]
//! windows = "vulkan-1"
//! ```

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use toml::{Table, Value};

use crate::Failure;

#[derive(Debug, Default)]
pub struct Manifest {
    pub dependencies: Vec<Dependency>,
    /// What a linked library is called on this operating system, by its name in
    /// the source
    pub links: HashMap<String, String>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Dependency {
    /// One that comes with the compiler
    Library(String),
    /// By its root file
    Package(PathBuf),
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
                            "a dependency is a text: the path of a root file, or `std`".to_string(),
                        ));
                    };
                    manifest.dependencies.push(match own.ends_with(".hxl") {
                        true => Dependency::Package(path.with_file_name("").join(own)),
                        false => Dependency::Library(own.clone()),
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
            ("dependencies", _) => return Err(wrong("`dependencies` is a list".to_string())),
            _ => return Err(wrong(format!("there is no key `{key}`"))),
        }
    }
    Ok(manifest)
}
