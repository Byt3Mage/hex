//! The Hexlang compiler front end. Source files are lexed and parsed per
//! file (`syntax`), names are collected and resolved per package
//! (`resolve`), bodies are type-checked (`sema`), and checked bodies are
//! lowered to the monomorphic `mir`, the boundary to the back ends, which
//! lay values out in memory as `layout` says. Every step is a memoized
//! query on `db::Db`, built on the small query engine in `query`. Problems
//! from every pass are reported as `diagnostics::Diagnostic`s.

pub mod comptime;
pub mod db;
pub mod diagnostics;
pub mod layout;
pub mod mir;
pub mod query;
pub mod reflect;
pub mod resolve;
pub mod sema;
pub mod source;
pub mod syntax;
