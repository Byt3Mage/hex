//! The build cache (spec 12.2.8): the unit of every package `hex` compiles,
//! kept as a library file in the directory `.hex` beside the root file, as
//! `.hex/name.hxlib`. A later build takes a package's unit from there when
//! it still fits (`hex_lang::driver::library::fits`), so a package whose
//! sources and dependencies have not changed is not compiled again.
//!
//! The cache is never needed. A file that cannot be read, or that does not
//! fit, is passed over and the package is compiled; a file that cannot be
//! written is not kept. Deleting the directory only makes the next build
//! compile every package.

use std::path::{Path, PathBuf};

use hex_lang::driver::library::EXTENSION;
use hex_link::LibraryFile;

/// Whether a build reads and keeps units in the cache.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    /// The cache beside the root file is used.
    Beside,
    /// Every package is compiled, and nothing is kept.
    Off,
}

/// The cache directory of the program whose root file is `root`.
pub struct Dir(PathBuf);

impl Dir {
    /// The directory `.hex` beside `root`.
    pub fn beside(root: &Path) -> Dir {
        Dir(root.parent().unwrap_or(Path::new("")).join(".hex"))
    }

    /// The library file kept for the package `name`, if one can be read.
    pub fn read(&self, name: &str) -> Option<LibraryFile> {
        let bytes = std::fs::read(self.path(name)).ok()?;
        LibraryFile::decode(&bytes).ok()
    }

    /// Keeps `file` for its package, replacing any kept before.
    pub fn write(&self, file: &LibraryFile) {
        // A cache that cannot be written, or a file too large to encode,
        // only means the next build compiles this package again.
        if let Ok(bytes) = file.encode()
            && std::fs::create_dir_all(&self.0).is_ok()
        {
            let _ = std::fs::write(self.path(&file.name), bytes);
        }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name).with_extension(EXTENSION)
    }
}
