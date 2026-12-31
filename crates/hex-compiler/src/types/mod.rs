//! Type checking of declarations: what each one says in types, and whether
//! that is valid. The rules are chapters 5 to 8 of the language definition,
//! and sections 10.3, 10.5, 10.8, 10.13, and 10.17.
//!
//! What is computed, each part once and when first asked for:
//!
//! - `items`: the parameters, signature, fields, or header of a declaration.
//! - `impls`: the table of every impl, by trait and type constructor.
//! - `check`: whether one declaration follows the rules.
//!
//! What they are made of:
//!
//! - `ty`: types, stored once each and named by a `TyId`.
//! - `value`, `values`: the lengths and arguments in types.
//! - `sets`: which values a pattern type has.
//! - `lower`: from the expression that writes a type to the type.
//! - `subst`: putting arguments in place of parameters, and matching.
//! - `calls`: the types and values that functions give.
//! - `given`: the origins of types that compile-time code has as values.
//! - `closures`: what is known of each closure.
//! - `carried`: types with the variables of the borrow check for origins.
//! - `variance`: which origins in a type may grow.
//! - `layout`: the size, the alignment, and the offsets of a type.
//! - `traits`: whether a type implements a trait, with the compiler's own
//!   implementations in `kinds` and `table`.
//! - `ffi`: which types foreign code can take.
//! - `display`: types as they are written, for messages.
//! - `ids`: the canonical name and the id of a type.
//!
//! # Not here
//!
//! Whether an origin outlives another is the borrow checker's to tell.

mod calls;
pub mod carried;
pub mod check;
pub mod closures;
mod comptime;
mod display;
mod errors;
pub mod ffi;
mod given;
mod ids;
pub mod implied;
pub mod impls;
pub(crate) mod intern;
pub mod items;
pub mod kinds;
pub mod layout;
pub(crate) mod lower;
pub mod sets;
pub mod sized;
pub mod subst;
mod table;
#[cfg(test)]
mod tests;
pub mod traits;
pub mod ty;
pub mod value;
pub mod values;
pub mod variance;

pub(crate) use calls::{Calls, Site};
pub use errors::TypeErrorKind;
