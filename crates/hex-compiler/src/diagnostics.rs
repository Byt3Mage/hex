//! The type every stage reports errors through. Each stage has its own error
//! enum with its messages, and `DiagnosticKind` wraps them, so a caller sees
//! one list for a package.
//!
//! # How to add a diagnostic
//!
//! Add a variant with its `#[error(...)]` message to the error enum of the
//! stage that finds the problem, and report it there. A new stage adds one
//! variant to `DiagnosticKind`.

use hex_syntax::{lexer::LexErrorKind, parser::ParseErrorKind, span::Span};
use thiserror::Error;

use crate::{resolve::ResolveErrorKind, source::FileId};

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DiagnosticKind {
    #[error(transparent)]
    Lex(LexErrorKind),
    #[error(transparent)]
    Parse(ParseErrorKind),
    #[error(transparent)]
    Resolve(ResolveErrorKind),
    #[error("source file is larger than 4 GiB")]
    SourceTooLarge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub file: FileId,
    pub span: Span,
    pub kind: DiagnosticKind,
}

impl Diagnostic {
    pub fn resolve(file: FileId, span: Span, kind: ResolveErrorKind) -> Diagnostic {
        Diagnostic { file, span, kind: DiagnosticKind::Resolve(kind) }
    }
}
