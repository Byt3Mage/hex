//! A package's manifest: the TOML file beside its root file, named after
//! it, such as `game.toml` beside `game.hxl`. It holds one key:
//!
//! ```toml
//! dependencies = ["../math/math.hxl", "vendor/physics/physics.hxl"]
//! ```
//!
//! Each dependency is the path of its root file, relative to the manifest.

use std::path::{Path, PathBuf};

use crate::run::Failure;

/// The root files of the dependencies the manifest at `path` lists, or none
/// when there is no manifest.
pub fn dependencies(path: &Path) -> Result<Vec<PathBuf>, Failure> {
    let Ok(text) = std::fs::read_to_string(path) else { return Ok(Vec::new()) };
    let bad = |reason: String| Failure::Manifest { path: path.to_path_buf(), reason };
    let table: toml::Table = text
        .parse()
        .map_err(|error: toml::de::Error| bad(error.message().to_string()))?;
    let dir = path.parent().unwrap_or(Path::new(""));
    let mut roots = Vec::new();
    for (key, value) in &table {
        match (key.as_str(), value) {
            ("dependencies", toml::Value::Array(items)) => {
                for item in items {
                    let toml::Value::String(root) = item else {
                        return Err(bad(
                            "each dependency is the path of its root file, as a string".to_string()
                        ));
                    };
                    roots.push(dir.join(root));
                }
            }
            ("dependencies", _) => return Err(bad("`dependencies` is a list of root file paths".to_string())),
            (other, _) => return Err(bad(format!("unknown key `{other}`"))),
        }
    }
    Ok(roots)
}

/// The manifest of the package whose root file is `root`: `name.toml`
/// beside `name.hxl`.
pub fn of(root: &Path) -> PathBuf {
    root.with_extension("toml")
}
