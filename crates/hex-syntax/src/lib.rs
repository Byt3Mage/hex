//! The front end of Hexlang: source text to syntax tree. Tokens (`token`),
//! the lexer, the flat AST (`ast`), and the parser, with the supporting
//! span, symbol, and child-walking (`visit`) modules. Everything here works
//! on one file at a time; nothing depends on other files or on name
//! resolution.
//!
//! `list`, `index`, `fx`, and `stack` are the containers and helpers the
//! tree is built from, shared with the stages that read it.
//!
//! The grammar is chapter 3 of the language definition. The conformance
//! cases in `conformance/` are its code samples, each of which must parse.

pub mod ast;
pub mod fx;
pub mod index;
pub mod lexer;
pub mod list;
pub mod parser;
pub mod span;
pub mod stack;
pub mod symbol;
pub mod token;
pub mod visit;
