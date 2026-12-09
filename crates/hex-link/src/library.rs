//! Library files (spec 12.2.5): a package's source files and its unit, with
//! a header saying what built the unit from what.
//!
//! The source travels with the unit because other packages compile code of
//! the library's into their own modules: its generic instances, the bodies
//! they inline, and the functions they call at compile time. The unit holds
//! the library's own module, linked as built. The header is what tells
//! whether that unit still fits: the compiler that built it, the hash of
//! the sources it was built from, and the hash of every package those
//! sources could name, directly or not.
//!
//! ```text
//! file:    [magic "HXLB"][version: u16] [compiler: str] [name: str] [sources: u128]
//!          [dependencies: str*] [hashes: (str, u128)*] [files: (str, str)*] [unit]
//! ```
//!
//! Numbers, strings and lists are written as `codec` writes them, and the
//! unit as `Unit::encode` writes it after its own magic and version.

use alloc::{string::String, vec::Vec};

use crate::{
    codec::{self, DecodeError, EncodeError, Reader, Writer},
    unit::Unit,
};

/// The first bytes of a library file.
const MAGIC: &[u8; 4] = b"HXLB";

/// The version of the format, which changes whenever its layout does.
pub const VERSION: u16 = 1;

/// A package's source files, its unit, and what the unit was built from.
#[derive(Clone, Debug)]
pub struct LibraryFile {
    /// The compiler that built the unit, as the compiler names itself.
    pub compiler: String,
    /// The package's name.
    pub name: String,
    /// The hash of `files` (`source_hash`).
    pub sources: u128,
    /// The names of the packages the package lists as its dependencies.
    pub dependencies: Vec<String>,
    /// The name and source hash of every package the package's sources
    /// could name when the unit was built, directly or not, by name.
    pub hashes: Vec<(String, u128)>,
    /// The package's files, each by its path under the package's directory,
    /// the root file first.
    pub files: Vec<(String, String)>,
    pub unit: Unit,
}

impl LibraryFile {
    /// The file as bytes, or `EncodeError::TooLong` when a list or string
    /// is too long for the format.
    pub fn encode(&self) -> Result<Vec<u8>, EncodeError> {
        let mut w = Writer::default();
        w.bytes.extend_from_slice(MAGIC);
        w.u16(VERSION);
        w.str(&self.compiler);
        w.str(&self.name);
        w.u128(self.sources);
        w.list(&self.dependencies, |w, name| w.str(name));
        w.list(&self.hashes, |w, (name, hash)| {
            w.str(name);
            w.u128(*hash);
        });
        w.list(&self.files, |w, (path, text)| {
            w.str(path);
            w.str(text);
        });
        w.u16(codec::VERSION);
        w.unit(&self.unit);
        w.finish()
    }

    /// The library file `bytes` encode.
    pub fn decode(bytes: &[u8]) -> Result<LibraryFile, DecodeError> {
        let mut r = Reader::new(bytes);
        r.magic(MAGIC, "library file")?;
        r.version(VERSION)?;
        let compiler = r.str()?;
        let name = r.str()?;
        let sources = r.u128()?;
        let dependencies = r.list(Reader::str)?;
        let hashes = r.list(|r| Ok((r.str()?, r.u128()?)))?;
        let files = r.list(|r| Ok((r.str()?, r.str()?)))?;
        r.version(codec::VERSION)?;
        let unit = r.unit()?;
        r.end()?;
        Ok(LibraryFile {
            compiler,
            name,
            sources,
            dependencies,
            hashes,
            files,
            unit,
        })
    }
}

/// The hash of a package's files, each a path and its text, in the order
/// given: 128-bit FNV-1a over each path and text with its length, so no two
/// different lists of files run together into the same bytes.
pub fn source_hash<'f>(files: impl IntoIterator<Item = (&'f str, &'f str)>) -> u128 {
    const OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
    let mut hash = OFFSET;
    let mut mix = |bytes: &[u8]| {
        for &byte in bytes {
            hash = (hash ^ u128::from(byte)).wrapping_mul(PRIME);
        }
    };
    for (path, text) in files {
        for part in [path, text] {
            mix(&(part.len() as u64).to_le_bytes());
            mix(part.as_bytes());
        }
    }
    hash
}
