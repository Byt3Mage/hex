//! The diagnostic type every pass reports through. Each pass has its own
//! error enum with its messages (`LexErrorKind`, `ParseErrorKind`,
//! `ResolveErrorKind`, `SemaErrorKind`, `MirErrorKind`, `ComptimeErrorKind`
//! and `CodegenErrorKind`), and `DiagnosticKind` wraps them so the driver
//! sees one list per package.
//!
//! # How to add a diagnostic
//!
//! Add a variant with its `#[error(...)]` message to the error enum of the
//! pass that detects the problem, and report it at the offending span from
//! that pass. Nothing here changes unless a whole new pass is added, which
//! gets its own `DiagnosticKind` variant.

use thiserror::Error;

use crate::{
    codegen::errors::CodegenErrorKind,
    comptime::errors::ComptimeErrorKind,
    mir::errors::MirErrorKind,
    resolve::ResolveErrorKind,
    sema::errors::SemaErrorKind,
    source::FileId,
    syntax::{lexer::LexErrorKind, parser::ParseErrorKind, span::Span},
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
    Sema(SemaErrorKind),
    #[error(transparent)]
    Mir(MirErrorKind),
    #[error(transparent)]
    Comptime(ComptimeErrorKind),
    #[error(transparent)]
    Codegen(CodegenErrorKind),
    #[error("source file is larger than 4 GiB")]
    SourceTooLarge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// `None` only for problems that belong to no file, such as a package
    /// whose root file is missing.
    pub file: Option<FileId>,
    pub span: Span,
    pub kind: DiagnosticKind,
}

impl Diagnostic {
    pub fn resolve(file: FileId, span: Span, kind: ResolveErrorKind) -> Self {
        Self {
            file: Some(file),
            span,
            kind: DiagnosticKind::Resolve(kind),
        }
    }

    pub fn sema(file: FileId, span: Span, kind: SemaErrorKind) -> Self {
        Self {
            file: Some(file),
            span,
            kind: DiagnosticKind::Sema(kind),
        }
    }

    pub fn comptime(file: FileId, span: Span, kind: ComptimeErrorKind) -> Self {
        Self {
            file: Some(file),
            span,
            kind: DiagnosticKind::Comptime(kind),
        }
    }

    pub fn mir(file: FileId, span: Span, kind: MirErrorKind) -> Self {
        Self {
            file: Some(file),
            span,
            kind: DiagnosticKind::Mir(kind),
        }
    }

    /// A code generation problem, at the definition it concerns when there
    /// is one.
    pub fn codegen(at: Option<(FileId, Span)>, kind: CodegenErrorKind) -> Self {
        Self {
            file: at.map(|(file, _)| file),
            span: at.map_or(Span::default(), |(_, span)| span),
            kind: DiagnosticKind::Codegen(kind),
        }
    }
}
