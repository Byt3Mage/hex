//! The Hexlang compiler, from the syntax trees of `hex-syntax` onwards.
//!
//! - `source`: the files of a program, and where they are read from.
//! - `db`: everything the compiler knows about a program, and the results of
//!   each stage, computed when first asked for.
//! - `resolve`: what every name refers to.
//! - `diagnostics`: the one type every stage reports errors through.

pub mod db;
pub mod diagnostics;
pub mod resolve;
pub mod source;
