//! The errors found on MIR: misuse of moved values. Each is reported at the
//! span of the statement that misuses the value.
//!
//! # How to add an error
//!
//! Add a variant with its `#[error(...)]` message here, and report it from
//! the MIR pass that finds it.

use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MirErrorKind {
    #[error("`{name}` is used after it was moved")]
    UseAfterMove { name: String },
    #[error("`{name}` is used before it is assigned")]
    UseBeforeAssign { name: String },
    #[error("cannot move out of a value behind a reference; take it with `@take`, `@replace` or `@swap`")]
    MoveOutOfReference,
    #[error("cannot move an element out of an array or `List`; take it with `@take`, `@replace` or `@swap`")]
    MoveOutOfElement,
    #[error("cannot move out of a constant")]
    MoveOutOfConst,
    #[error("cannot assign to a part of `{name}` after `{name}` was moved")]
    AssignToMovedPart { name: String },
    #[error("`{name}` may already be assigned; declare it with `var` to assign it again")]
    AssignedTwice { name: String },
}
