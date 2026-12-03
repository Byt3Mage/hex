//! Semantic analysis: gives every item a type signature, checks every body
//! into a typed tree (THIR), and reports type errors. It does not check
//! moves, monomorphise or desugar; those belong to MIR and its lowering.
//!
//! Modules, in the order data flows through them:
//!
//! - `ty`: the type representation (`TyKind`, interned as `TyId`).
//! - `poly`: integer polynomials for array lengths and const arguments.
//! - `lower_ty`: types written in the source, turned into `TyId`s.
//! - `items`: the signature queries (generics, functions, types, traits,
//!   impl headers).
//! - `subst`: replacing generic parameters with arguments.
//! - `impls`: the impl table, and the checks on each impl.
//! - `traits`: whether a type implements a trait, the `Copy` rule, and
//!   what associated types stand for.
//! - `infer`: inference variables and unification, for checking bodies.
//! - `tables`: the language facts kept as rows (intrinsics, attributes,
//!   the traits the compiler implements itself).
//! - `errors`: every type error and its message.
//! - `display`: types as text, for messages and tests.

pub mod display;
pub mod errors;
pub mod impls;
pub mod infer;
pub mod items;
pub mod lower_ty;
pub mod poly;
pub mod subst;
pub mod tables;
pub mod traits;
pub mod ty;

#[cfg(test)]
mod items_tests;
#[cfg(test)]
mod traits_tests;
