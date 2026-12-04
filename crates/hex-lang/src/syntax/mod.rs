//! Source text to syntax tree: tokens (`token`), the lexer, the flat AST
//! (`ast`), the parser, and the supporting span, symbol and child-walking
//! (`visit`) modules. Everything here works on one file at a time; nothing
//! depends on other files or on name resolution.

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod span;
pub mod symbol;
pub mod token;
pub mod visit;
