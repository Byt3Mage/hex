//! The Hexlang compiler, from the syntax trees of `hex-syntax` onwards.
//!
//! - `source`: the files of a program, and where they are read from.
//! - `db`: everything the compiler knows about a program, and the results of
//!   each stage, computed when first asked for.
//! - `resolve`: what every name refers to.
//! - `target`: what the program is compiled for.
//! - `asm`: assembly blocks, and what the compiler knows of each instruction set.
//! - `types`: what every declaration says in types, and whether it is valid.
//! - `bodies`: the types inside functions, as a tree that leaves nothing to
//!   be inferred.
//! - `mir`: a function as a graph of simple statements, which the checks of
//!   moves and borrows, the interpreter, and the back ends read.
//! - `eval`: runs the MIR at compile time, for constants and `comptime` code.
//! - `c`: the back end that writes C.
//! - `spirv`: the shaders of a program, and the back end that writes them.
//! - `macros`: runs the macros of a program, before the rest of it is checked.
//! - `hooks`: what a program starts with and falls back on.
//! - `library`: the files of `core`.
//! - `diagnostics`: the one type every stage reports errors through.

mod asm;
mod attributes;
mod blocks;
pub mod bodies;
pub mod c;
pub mod config;
pub mod db;
mod describe;
pub mod diagnostics;
pub mod eval;
pub mod hooks;
mod last;
pub mod library;
mod macros;
mod made;
pub mod mir;
pub mod resolve;
pub mod source;
pub mod spirv;
pub mod target;
pub mod types;

/// The samples that the parser is tested with.
#[cfg(test)]
#[path = "../../hex-syntax/tests/samples/mod.rs"]
mod samples;
