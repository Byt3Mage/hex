//! The TalkScript compiler front end. Source files are lexed and parsed per
//! file (`syntax`), names are collected and resolved per package
//! (`resolve`), and bodies are type-checked (`sema`). Every step is a
//! memoized query on `db::Db`, built on the small query engine in `query`.
//! Problems from every pass are reported as `diagnostics::Diagnostic`s.

pub mod db;
pub mod diagnostics;
pub mod query;
pub mod resolve;
pub mod sema;
pub mod source;
pub mod syntax;
