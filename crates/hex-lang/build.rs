//! Names the compiler being built, for library files (spec 12.2.5): a hash
//! of every source it is built from, the `core` package in `packages/`
//! included, and of the crates
//! whose formats and constants its output depends on: the VM's instruction
//! set, the linker's unit, and the runtime's layout of memory. Any change
//! to them gives another name, so a library file built by an older compiler
//! is compiled again from its sources rather than trusted.

use std::{
    env, fs,
    path::{Path, PathBuf},
};

/// The directories whose files make up the name, from this crate's.
const SOURCES: &[&str] = &[
    "src",
    "packages",
    "../hex-vm/src",
    "../hex-link/src",
    "../hex-runtime/src",
];

fn main() {
    let crate_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("cargo sets the manifest directory"));
    let mut files = Vec::new();
    for dir in SOURCES {
        let dir = crate_dir.join(dir);
        println!("cargo:rerun-if-changed={}", dir.display());
        collect(&dir, &mut files);
    }
    files.sort();
    let mut hash = Fnv::new();
    for path in &files {
        let relative = path.strip_prefix(&crate_dir).unwrap_or(path);
        hash.part(relative.to_string_lossy().replace('\\', "/").as_bytes());
        // Line endings do not change what the compiler does.
        let text = fs::read(path).expect("the compiler's sources are readable");
        let text: Vec<u8> = text.into_iter().filter(|&byte| byte != b'\r').collect();
        hash.part(&text);
    }
    println!("cargo:rustc-env=HEX_COMPILER=hex-{:032x}", hash.0);
}

/// Adds every file under `dir` to `files`.
fn collect(dir: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        match path.is_dir() {
            true => collect(&path, files),
            false => files.push(path),
        }
    }
}

/// 128-bit FNV-1a, each part prefixed by its length.
struct Fnv(u128);

impl Fnv {
    fn new() -> Fnv {
        Fnv(0x6c62_272e_07bb_0142_62b8_2175_6295_c58d)
    }

    fn part(&mut self, bytes: &[u8]) {
        const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
        for &byte in (bytes.len() as u64).to_le_bytes().iter().chain(bytes) {
            self.0 = (self.0 ^ u128::from(byte)).wrapping_mul(PRIME);
        }
    }
}
