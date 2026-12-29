//! Source files and where they come from. A `SourceMap` holds every file the
//! compiler has loaded, each under a `FileId`, and reads through a
//! `FileSystem` so tests can supply files from memory.

use std::{
    cell::OnceCell,
    path::{Path, PathBuf},
};

use hex_syntax::fx::HashMap;

/// Identifies one source file loaded into a `SourceMap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FileId(u32);

impl FileId {
    /// The root file of `core`
    pub const FIRST: FileId = FileId(0);

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

hex_syntax::idx!(FileId);

/// Where source text comes from, so the compiler can run against the real
/// file system or an in-memory one.
pub trait FileSystem {
    /// The contents of `path`, or `None` if it cannot be read.
    fn bytes(&self, path: &Path) -> Option<Vec<u8>>;

    /// The contents of `path`, or `None` if it cannot be read as UTF-8 text.
    fn read(&self, path: &Path) -> Option<String> {
        String::from_utf8(self.bytes(path)?).ok()
    }

    /// The files and directories directly in the directory `dir`, sorted by
    /// name; none when `dir` is not a directory.
    fn entries(&self, dir: &Path) -> Vec<DirEntry>;
}

/// A file or directory directly inside a directory.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DirEntry {
    pub name: String,
    pub is_dir: bool,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct OsFileSystem;

impl FileSystem for OsFileSystem {
    fn bytes(&self, path: &Path) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }

    fn entries(&self, dir: &Path) -> Vec<DirEntry> {
        let Ok(read) = std::fs::read_dir(dir) else { return Vec::new() };
        let mut entries: Vec<DirEntry> = read
            .filter_map(Result::ok)
            .filter_map(|entry| {
                let name = entry.file_name().into_string().ok()?;
                let is_dir = entry.file_type().ok()?.is_dir();
                Some(DirEntry { name, is_dir })
            })
            .collect();
        entries.sort();
        entries
    }
}

#[derive(Clone, Debug, Default)]
pub struct MemoryFileSystem {
    files: HashMap<PathBuf, Vec<u8>>,
}

impl MemoryFileSystem {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, path: impl Into<PathBuf>, contents: impl Into<Vec<u8>>) {
        self.files.insert(path.into(), contents.into());
    }
}

impl FileSystem for MemoryFileSystem {
    fn bytes(&self, path: &Path) -> Option<Vec<u8>> {
        self.files.get(path).cloned()
    }

    /// The entries of `dir` that the stored files' paths imply: a file
    /// stored directly in it, or a directory holding a stored file.
    fn entries(&self, dir: &Path) -> Vec<DirEntry> {
        let mut entries: Vec<DirEntry> = self
            .files
            .keys()
            .filter_map(|path| {
                let rest = path.strip_prefix(dir).ok()?;
                let mut parts = rest.components();
                let name = parts.next()?.as_os_str().to_str()?.to_string();
                Some(DirEntry { name, is_dir: parts.next().is_some() })
            })
            .collect();
        entries.sort();
        entries.dedup();
        entries
    }
}

#[derive(Clone, Debug)]
pub struct SourceFile {
    pub path: PathBuf,
    pub text: String,
    /// True when the file could not be read and `text` is empty.
    pub missing: bool,
    /// The offset after each line break, found when a line is first asked for.
    breaks: OnceCell<Vec<u32>>,
}

impl SourceFile {
    /// The line that the byte `offset` is on, counted from 1.
    pub fn line(&self, offset: u32) -> u32 {
        let breaks = self.breaks.get_or_init(|| {
            let breaks = self.text.bytes().enumerate().filter(|&(_, byte)| byte == b'\n');
            breaks.map(|(at, _)| (at as u32) + 1).collect()
        });
        (breaks.partition_point(|&at| at <= offset) as u32) + 1
    }
}

/// Every source file the compiler has loaded, each read at most once.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    by_path: HashMap<PathBuf, FileId>,
}

impl SourceMap {
    fn insert(&mut self, path: &Path, text: String, missing: bool) -> FileId {
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFile {
            path: path.to_path_buf(),
            text,
            missing,
            breaks: OnceCell::new(),
        });
        self.by_path.insert(path.to_path_buf(), id);
        id
    }

    /// Loads `path` through `fs`, or returns the file already loaded from it.
    /// Returns `None`, and records nothing, if the file cannot be read.
    pub fn load(&mut self, fs: &dyn FileSystem, path: &Path) -> Option<FileId> {
        if let Some(&id) = self.by_path.get(path) {
            return (!self.files[id.index()].missing).then_some(id);
        }
        let text = fs.read(path)?;
        Some(self.insert(path, text, false))
    }

    /// Registers an empty stand-in for a file that could not be read, so its
    /// diagnostics still have a file to point at.
    pub fn add_missing(&mut self, path: &Path) -> FileId {
        if let Some(&id) = self.by_path.get(path) {
            return id;
        }
        self.insert(path, String::new(), true)
    }

    /// Adds a file that the compiler made, which stands for the one at `path`.
    pub(crate) fn add_made(&mut self, path: &Path, text: String) -> FileId {
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFile {
            path: path.to_path_buf(),
            text,
            missing: false,
            breaks: OnceCell::new(),
        });
        id
    }

    pub fn get(&self, id: FileId) -> &SourceFile {
        &self.files[id.index()]
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}
