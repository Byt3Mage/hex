//! MIR, the mid-level representation: one `Body` per function instance,
//! with every generic argument filled in. It is the boundary between the
//! front end and the back ends. Move checking and escape analysis run on
//! it, the comptime interpreter executes it, and each back end (hex
//! bytecode first) translates it.
//!
//! A body is a control-flow graph. Its blocks hold statements and end in
//! one terminator. Values live in locals, and a `Place` names a location:
//! a local or a constant, followed by projections such as a
//! field or a dereference. Statements assign an `Rvalue` to a place, or
//! check a condition and trap when it fails.
//!
//! MIR keeps the language's types (`sema::ty::TyId`) and nothing about
//! memory layout, so the interpreter and every back end share it. What a
//! back end needs to know is explicit: every check that can trap is a
//! `Stmt::Check`, every call names its callee, and every conversion names
//! its rule.
//!
//! Modules:
//!
//! - `instance`: a function, constant, closure or glue body with its
//!   generic arguments, interned as `InstanceId`.
//! - `body`: bodies, locals and blocks.
//! - `place`: places and projections.
//! - `operand`: operands and constants.
//! - `stmt`: statements, rvalues and terminators.
//! - `types`: the type of a place, an operand or a projection.
//! - `builder`: bodies written through structured control flow.
//! - `builtins`: what the trait methods the compiler implements lower to.
//! - `simplify`: the graph of a finished body, without jumps to jumps or
//!   blocks nothing reaches.
//! - `lower`: building a body from a checked one (the `mir_body` query).
//! - `resolve`: which body a call runs, once types are concrete.
//! - `mono`: every instance and vtable a program needs, from its roots.
//! - `bitcast`: the check that each `bitcast` keeps the layout.
//! - `sized`: values with no size that an instance's arguments make its
//!   body hold.
//! - `vtable`: the vtables behind trait objects and the routes through
//!   them.
//! - `compare`: `==` and `Ord::cmp` for every type.
//! - `glue`: bodies the compiler writes itself, such as `Eq` for `?T`.
//! - `moves`: move checking, the one MIR pass that reports errors.
//! - `inline`: the body the VM back end compiles, with calls of small
//!   functions inlined and references to locals forwarded.
//! - `optimize`: that body with constants folded, checks that cannot fail
//!   deleted, and assignments nothing reads removed.
//! - `visit`: every place a statement or terminator names, to rewrite.
//! - `escape`: where each local lives: registers, shadow stack or heap.
//! - `errors`: the errors MIR passes report.
//! - `verify`: the invariants every body keeps, checked of every instance
//!   body before it runs, and again once it is inlined and optimized.
//! - `fmt`: bodies as text, for tests and debugging.
//! - `tables`: language facts kept as rows (trap codes, intrinsics that
//!   are MIR operations, intrinsics that keep their arguments).

pub mod bitcast;
pub mod body;
pub mod builder;
pub mod builtins;
pub mod compare;
pub mod errors;
pub mod escape;
pub mod fmt;
pub mod glue;
pub mod inline;
pub mod instance;
pub mod lower;
pub mod mono;
pub mod moves;
pub mod operand;
pub mod optimize;
pub mod place;
pub mod resolve;
pub mod simplify;
pub mod sized;
pub mod stmt;
pub mod tables;
pub mod types;
pub mod verify;
pub mod visit;
pub mod vtable;

#[cfg(test)]
mod tests;

pub use crate::sema::tables::traps::Trap;
pub use body::{Block, BlockId, Body, Local, LocalDecl, LocalKind, Lowering};
pub use instance::{Instance, InstanceId, Instances, Item};
pub use operand::{Const, Operand};
pub use place::{Base, Place, Proj};
pub use stmt::{BinOp, Callee, Rvalue, Stmt, Terminator, UnOp};
