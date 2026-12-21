//! Semantic analysis: gives every item a type signature, checks every body
//! into a typed tree (THIR), and reports type errors. It does not check
//! moves, monomorphise or desugar; those belong to MIR and its lowering.
//!
//! Modules, in the order data flows through them:
//!
//! - `ty`: the type representation (`TyKind`, interned as `TyId`).
//! - `intern`: storage that keeps each distinct value or list once.
//! - `poly`: integer polynomials for array lengths and const arguments.
//! - `comptime_form`: what a comptime value inside a type computes, which
//!   identifies it.
//! - `lower_ty`: types written in the source, turned into `TyId`s.
//! - `alias`: constants with parameters that stand for a type, substituted
//!   where they are used.
//! - `assoc_ty`: associated types written in types, `T::Output` and
//!   `(S as Trait)::Output`.
//! - `items`: the signature queries (generics, functions, types, traits,
//!   impl headers).
//! - `subst`: replacing generic parameters with arguments.
//! - `predicates`: `where` predicates, computed for each set of arguments.
//! - `sized`: which types can be held by value.
//! - `impls`: the impl table, and the checks on each impl.
//! - `traits`: whether a type implements a trait, the `Copy` rule, and
//!   what associated types stand for.
//! - `objects`: which trait methods a trait object can call, and when an
//!   `any(..)` implements a trait itself.
//! - `infer`: inference variables and unification, for checking bodies.
//! - `coerce`: the implicit conversions at places with an expected type.
//! - `check`: body checking, which builds a body's typed tree, `thir::Thir`.
//! - `thir`: the typed tree of a body, which MIR lowering reads.
//! - `thir_fmt`: typed trees as text, for tests and debugging.
//! - `exhaust`: whether patterns cover every value of a type.
//! - `tables`: the language facts kept as rows (intrinsics, special
//!   builtins, attributes, the traits the compiler implements itself,
//!   operators, casts).
//! - `errors`: every type error and its message.
//! - `display`: types as text, for messages and tests.

pub mod alias;
pub mod assoc_ty;
pub mod attrs;
pub mod check;
pub mod coerce;
pub mod comptime_form;
pub mod display;
pub mod errors;
pub mod exhaust;
pub mod impls;
pub mod infer;
pub mod intern;
pub mod items;
pub mod lower_ty;
pub mod matching;
pub mod objects;
pub mod poly;
pub mod predicates;
pub mod sized;
pub mod subst;
pub mod tables;
pub mod thir;
pub mod thir_fmt;
pub mod traits;
pub mod ty;
pub mod values;

#[cfg(test)]
pub(crate) mod test_support;
#[cfg(test)]
mod tests;
