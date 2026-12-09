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
//!
//! # Internal errors
//!
//! A state the compiler believes cannot happen is reported, never panicked
//! on or covered with a stand-in value, as `DiagnosticKind::Internal`
//! through `Db::internal_error`, so it stops the compile like any other
//! reported error.
//!
//! # Reported errors
//!
//! A `Reported` is the proof that an error was reported, and `Reports` is
//! the only maker of one: it keeps every diagnostic it gives a proof for,
//! and the driver reports all it keeps, whatever query found them and
//! whatever file they are in (`Db::diagnostics`). The error type
//! (`Types::error`), an error node in a typed body, and a body kept from
//! running are made only from a proof, so each always comes with a
//! diagnostic that stops the compile, and nothing can stand in for what
//! the compiler failed to work out without saying so.

use thiserror::Error;

use crate::{
    codegen::errors::CodegenErrorKind,
    comptime::errors::ComptimeErrorKind,
    mir::errors::MirErrorKind,
    resolve::ResolveErrorKind,
    sema::{
        errors::SemaErrorKind,
        ty::{Arg, TyId, Types},
    },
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
    /// A bug in the compiler: `what` names the state it reached that it
    /// believes cannot happen, and `detail`, when there is one, what it
    /// found there.
    #[error("internal compiler error: {what}{}", detail.as_deref().map_or(String::new(), |d| format!(": {d}")))]
    Internal {
        what: &'static str,
        detail: Option<Box<str>>,
    },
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

    /// An internal error (see the module doc), where the compiler was
    /// working when it met it.
    pub fn internal(at: Option<(FileId, Span)>, what: &'static str) -> Self {
        Self {
            file: at.map(|(file, _)| file),
            span: at.map_or(Span::default(), |(_, span)| span),
            kind: DiagnosticKind::Internal { what, detail: None },
        }
    }

    /// `internal`, with what was found there.
    pub fn internal_detail(at: Option<(FileId, Span)>, what: &'static str, detail: String) -> Self {
        Self {
            file: at.map(|(file, _)| file),
            span: at.map_or(Span::default(), |(_, span)| span),
            kind: DiagnosticKind::Internal { what, detail: Some(detail.into()) },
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

/// The proof that an error has been reported (see the module doc). Every
/// proof is equal to every other, so a type or value that holds one
/// compares, hashes and orders by its other parts alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[must_use = "a `Reported` proves an error was reported; drop it only once nothing is made from the failure"]
pub struct Reported(());

impl Reported {
    /// The proof an erroneous type carries: a type holding the error type
    /// was made from a proof. `None` for a type with no error in it.
    pub fn carried(types: &Types, ty: TyId) -> Option<Reported> {
        types.contains_error(ty).then_some(Reported(()))
    }

    /// `carried` for a type or a value argument: a value holding the error
    /// value was made from a proof too (`Poly::error`).
    pub fn carried_arg(types: &Types, arg: Arg) -> Option<Reported> {
        types.arg_contains_error(arg).then_some(Reported(()))
    }
}

/// Every diagnostic given a proof so far, each once: the only maker of
/// `Reported`. The database holds one (`Db::report`). A package reports
/// its own queries' diagnostics and those found outside any query
/// (`outside`); the driver then fails the compile on anything else kept,
/// so no proof stands for a diagnostic nobody sees.
#[derive(Default)]
pub struct Reports {
    kept: Vec<Diagnostic>,
    outside: Vec<Diagnostic>,
}

impl Reports {
    /// Keeps `diagnostic`, adds it to `sink`, the list of the query that
    /// found it, and gives the proof that it is reported. Each is added
    /// once to either.
    pub fn report(&mut self, sink: &mut Vec<Diagnostic>, diagnostic: Diagnostic) -> Reported {
        if !sink.contains(&diagnostic) {
            sink.push(diagnostic.clone());
        }
        self.vouch(diagnostic)
    }

    /// Keeps `diagnostic`, which a query's list already holds, and gives
    /// the proof that it is reported.
    pub fn vouch(&mut self, diagnostic: Diagnostic) -> Reported {
        if !self.kept.contains(&diagnostic) {
            self.kept.push(diagnostic);
        }
        Reported(())
    }

    /// Keeps `diagnostic`, found where no query's list holds it, which
    /// every package reports, and gives the proof that it is reported.
    pub fn keep(&mut self, diagnostic: Diagnostic) -> Reported {
        if !self.outside.contains(&diagnostic) {
            self.outside.push(diagnostic.clone());
        }
        self.vouch(diagnostic)
    }

    /// Everything kept so far, in the order it was found.
    pub fn all(&self) -> &[Diagnostic] {
        &self.kept
    }

    /// What was found outside any query's list.
    pub fn outside(&self) -> &[Diagnostic] {
        &self.outside
    }
}
