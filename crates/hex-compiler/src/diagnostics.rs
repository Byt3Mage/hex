//! The type every stage reports errors and warnings through. Each stage has its own error
//! enum with its messages, and `DiagnosticKind` wraps them, so a caller sees
//! one list for a package.
//!
//! # How to add a diagnostic
//!
//! Add a variant with its `#[error(...)]` message to the error enum of the
//! stage that finds the problem, and report it there. A new stage adds one
//! variant to `DiagnosticKind`. A warning goes in an enum of its own, whose
//! variant `Diagnostic::severity` tells from the errors.
//!
//! # Reported errors
//!
//! A `Reported` proves that an error is in some list of diagnostics. The
//! error type is made only from one, so a type that stands in for a mistake
//! always comes with a message, and is never reported again.

use hex_syntax::{lexer::LexErrorKind, parser::ParseErrorKind, span::Span};
use thiserror::Error;

use crate::{
    bodies::{BodyErrorKind, BodyWarningKind},
    eval::EvalErrorKind,
    hooks::HookErrorKind,
    mir::MirErrorKind,
    resolve::ResolveErrorKind,
    source::FileId,
    types::TypeErrorKind,
};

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
    #[error(transparent)]
    Body(BodyErrorKind),
    #[error(transparent)]
    BodyWarning(BodyWarningKind),
    #[error(transparent)]
    Mir(MirErrorKind),
    #[error(transparent)]
    Eval(EvalErrorKind),
    #[error(transparent)]
    Hook(HookErrorKind),
    /// What a shader cannot have (spec 14.9.3), or what keeps it from being made
    #[error("{0}")]
    Shader(String),
    /// What `note` shows (spec 7.7.43).
    #[error("{0}")]
    Note(String),
    #[error("source file is larger than 4 GiB")]
    SourceTooLarge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    /// The program is wrong, and is not built.
    Error,
    /// The program means what the language says, which may not be what was
    /// intended. It is built all the same.
    Warning,
    /// The program asked to have this shown.
    Note,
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

    pub fn body(file: FileId, span: Span, kind: BodyErrorKind) -> Diagnostic {
        Diagnostic { file, span, kind: DiagnosticKind::Body(kind) }
    }

    pub fn mir(file: FileId, span: Span, kind: MirErrorKind) -> Diagnostic {
        Diagnostic { file, span, kind: DiagnosticKind::Mir(kind) }
    }

    pub fn body_warning(file: FileId, span: Span, kind: BodyWarningKind) -> Diagnostic {
        Diagnostic {
            file,
            span,
            kind: DiagnosticKind::BodyWarning(kind),
        }
    }

    pub fn severity(&self) -> Severity {
        match self.kind {
            DiagnosticKind::BodyWarning(_) => Severity::Warning,
            DiagnosticKind::Note(_) => Severity::Note,
            _ => Severity::Error,
        }
    }
}

/// The proof that an error was reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Reported(());

impl Reported {
    /// Adds `diagnostic` to `list`.
    pub fn report(list: &mut Vec<Diagnostic>, diagnostic: Diagnostic) -> Reported {
        debug_assert_eq!(diagnostic.severity(), Severity::Error, "a warning proves no error");
        list.push(diagnostic);
        Reported(())
    }

    /// The proof for an error an earlier stage reported in `list`, if it did.
    pub fn earlier(list: &[Diagnostic]) -> Option<Reported> {
        let is_error = |diagnostic: &Diagnostic| diagnostic.severity() == Severity::Error;
        list.iter().any(is_error).then_some(Reported(()))
    }
}
