//! Compiled units, the library files that carry them, and the linker that
//! joins them into a program hex-vm runs.
//!
//! A compiler turns each package into a [`Unit`]: a hex-vm module, the
//! shapes of the heap objects its code allocates, where its code names
//! those shapes, the paths of the resources it declares, and the type ids
//! it uses. A unit is self-contained, so it can be compiled, kept and
//! loaded on its own: [`Unit::encode`] writes one as bytes, and a
//! [`LibraryFile`] carries one with its package's source.
//!
//! Linking takes the units and the [`Bindings`] of the host they run under:
//!
//! ```text
//! let image = Image::new(units)?;             // one shape table for every unit
//! let program = image.program();              // the VM's views of each module
//! let set = program.link(&bindings)?;         // verified, imports and syscalls resolved
//! let mut runtime = Runtime::new(set.view(), Config::default(), image.shapes(), &bindings)?;
//! ```
//!
//! - [`Image::new`] merges the units' shape tables into one, keeping each
//!   shape once, and rewrites every shape id in the units' code to its id
//!   in the merged table.
//! - [`Image::program`] lends each module's import, export and syscall
//!   tables in the borrowed form the VM reads.
//! - [`Program::link`] checks the resources the units declare against the
//!   ones the bindings provide, verifies every module and the bindings'
//!   module of natives, and links them into a `ModuleSetBuf`. A missing or
//!   mismatched native or syscall is named by its path.
//!
//! The VM borrows every module it runs, so the image owns the units, the
//! program owns the tables that borrow them, and the set borrows both; the
//! three live side by side in the embedder's code.
//!
//! - `module`: `ModuleBuf`, a module in owned form.
//! - `codec`: units as bytes.
//! - `library`: library files, and the hash of a package's sources.
//! - `shape`: heap object shapes, as compilers describe them.
//! - `unit`: `Unit`, and the instruction a unit names a shape with.
//! - `image`: `Image` and `Program`, the linker itself.
//! - `error`: why linking fails.

#![no_std]

extern crate alloc;

#[cfg(test)]
extern crate std;

pub mod codec;
pub mod error;
pub mod image;
pub mod library;
pub mod module;
pub mod shape;
pub mod unit;

#[cfg(test)]
mod tests;

use hex_vm::{RawModule, Syscalls, word};

pub use self::{
    codec::{DecodeError, EncodeError},
    error::LinkError,
    image::{Image, Program},
    library::{LibraryFile, source_hash},
    module::{ExportBuf, FnKind, FunctionBuf, ImportBuf, ModuleBuf, SyscallBuf, Table},
    shape::{ArrayShape, Shape, ShapeId, UnionShape},
    unit::{Unit, load_shape},
};

/// The name of the module a host's natives are exported from. A unit
/// imports a native from it by the native's path.
pub const NATIVE: &str = "native";

/// What a program is linked against: the host's natives, the syscalls it
/// answers ([`Syscalls`]), the resources it provides, and the memory it
/// keeps for itself.
pub trait Bindings: Syscalls {
    /// The module of the host's natives, named [`NATIVE`], each exported
    /// under its path with its signature tag.
    fn natives(&self) -> RawModule<'_>;

    /// The path of every `#[resource]` struct the host provides.
    fn resources(&self) -> impl Iterator<Item = &str>;

    /// The address the program's static data starts at: the first byte
    /// past the memory the host keeps for itself.
    fn data_start(&self) -> word;
}
