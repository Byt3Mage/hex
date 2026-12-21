//! The errors of compile-time evaluation. Each is reported at the span of
//! the statement that was running, as a `DiagnosticKind::Comptime`.
//!
//! # How to add an error
//!
//! Add a variant with its `#[error(...)]` message here, and return it from
//! the part of the interpreter that finds it.

use thiserror::Error;

use crate::{diagnostics::Reported, sema::tables::traps::Trap, syntax::span::Span};

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ComptimeErrorKind {
    #[error("the code traps at compile time: {} (code {})", .0.name(), .0.code())]
    Trap(Trap),
    #[error("division by zero at compile time")]
    DivideByZero,
    #[error("compile-time evaluation ran more than {limit} steps")]
    StepLimit { limit: u64 },
    #[error("compile-time evaluation nested more than {limit} calls")]
    DepthLimit { limit: usize },
    #[error("{what} is not available at compile time")]
    NotAtCompileTime { what: String },
    #[error("this constant's value depends on itself")]
    ConstCycle,
    /// `@reify` given a description of a type it does not build (spec
    /// 7.8.14), naming the part.
    #[error("`@reify` cannot build {what}")]
    Reify { what: String },
    #[error("a constant's value cannot hold a `&mut`, and a `{ty}` does: constants are never written")]
    MutableInConstant { ty: String },
    #[error("compile-time evaluation reached code that cannot run")]
    Unreachable,
    /// A generic function called at compile time whose instance cannot be
    /// used: a `where` predicate fails, or checking it for its arguments
    /// found an error.
    #[error("`{instance}` cannot be used here: {reason}")]
    BadInstance { instance: String, reason: String },
    /// The evaluation needed code that has errors of its own, which are
    /// reported where they are; this one is not reported again.
    #[error("compile-time evaluation needs code that has errors")]
    Broken(Reported),
    /// A state the compiler believes cannot happen, kept with the database
    /// as an internal error (`Db::internal_error`), which reports it.
    #[error("internal compiler error: {what}")]
    Internal { what: &'static str, reported: Reported },
}

/// An error and the span of the statement that was running. The span is
/// in the file of the body that was running, `file`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComptimeError {
    pub kind: ComptimeErrorKind,
    pub file: Option<crate::source::FileId>,
    pub span: Span,
}
