//! The type every stage reports errors through. Each stage has its own error
//! enum with its messages, and `DiagnosticKind` wraps them, so a caller sees
//! one list for a package.
//!
//! # How to add a diagnostic
//!
//! Add a variant with its `#[error(...)]` message to the error enum of the
//! stage that finds the problem, and report it there. A new stage adds one
//! variant to `DiagnosticKind`.
//!
//! # Reported errors
//!
//! A `Reported` proves that an error is in some list of diagnostics. The
//! error type is made only from one, so a type that stands in for a mistake
//! always comes with a message, and is never reported again.

use hex_syntax::{lexer::LexErrorKind, parser::ParseErrorKind, span::Span};
use thiserror::Error;

use crate::{resolve::ResolveErrorKind, source::FileId, types::TypeErrorKind};

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DiagnosticKind {
    #[error(transparent)]
    Lex(LexErrorKind),
    #[error(transparent)]
    Parse(ParseErrorKind),
    #[error(transparent)]
    Resolve(ResolveErrorKind),
    #[error(transparent)]
    Type(TypeErrorKind),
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

    pub fn ty(file: FileId, span: Span, kind: TypeErrorKind) -> Diagnostic {
        Diagnostic { file, span, kind: DiagnosticKind::Type(kind) }
    }
}

/// The proof that an error was reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Reported(());

impl Reported {
    /// Adds `diagnostic` to `list`.
    pub fn report(list: &mut Vec<Diagnostic>, diagnostic: Diagnostic) -> Reported {
        list.push(diagnostic);
        Reported(())
    }

    /// The proof for an error an earlier stage reported in `list`, if it did.
    pub fn earlier(list: &[Diagnostic]) -> Option<Reported> {
        (!list.is_empty()).then_some(Reported(()))
    }
}
