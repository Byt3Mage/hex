//! `hexc new path`: a package in a directory of its own, named after it.

use std::{
    fs,
    path::{Path, PathBuf},
};

use crate::{Failure, load};

/// Makes the package, and gives its root file. A directory that is there already
/// is left as it is.
pub fn package(dir: &Path) -> Result<PathBuf, Failure> {
    let name = dir.file_name().ok_or_else(|| Failure::BadName(dir.to_path_buf()))?;
    let root = dir.join(name).with_extension("hxl");
    load::name(&root)?;
    if dir.exists() {
        return Err(Failure::Exists(dir.to_path_buf()));
    }
    let failed = |path: &Path, error: std::io::Error| Failure::File {
        path: path.to_path_buf(),
        reason: error.to_string(),
    };
    fs::create_dir_all(dir).map_err(|error| failed(dir, error))?;
    let main = "use std::print;\n\npub fn main() {\n    print(\"Hello!\\n\");\n}\n";
    let files = [
        (root.clone(), main),
        (root.with_extension("toml"), "dependencies = [\"std\"]\n"),
        (dir.join(".gitignore"), ".hex/\n"),
    ];
    for (path, text) in files {
        fs::write(&path, text).map_err(|error| failed(&path, error))?;
    }
    Ok(root)
}
