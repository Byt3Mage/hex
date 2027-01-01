//! Macros (spec 7.10): functions of a program that run while it is compiled, and give code.
//!
//! What a macro gives is a list of **tokens** (`code`). Each knows where it is written, and
//! has a **mark**, which says whose code it is, so that what a name means never depends on
//! where it is put (`names`).
//!
//! The macros of a package run before anything else in it is checked (`expand`). That gives
//! each file that has calls anew, with what they gave in their place, and all later stages
//! read only that: they know of no macros. A few ask where something in such a file is
//! written, or whose it is, which is here.
//!
//! - `code`: tokens, and files that are made of them.
//! - `expand`: which calls run, in what order, and what is put where.
//! - `item`: the `Item` that a macro is given for a declaration.
//! - `names`: what a name in the code of a macro means.
//! - `print`: the files of a package after its macros ran, to be read.
//!
//! What `core::macros` has the compiler do is in `eval::macros`.

mod code;
mod expand;
mod item;
mod names;
mod print;
#[cfg(test)]
mod tests;

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    span::Span,
    symbol::Symbol,
};

pub(crate) use code::{Built, Gap, Piece, Token, Written};
pub(crate) use item::{Given, part_of};
pub(crate) use names::Marked;
pub(crate) use print::has_tokens;

use crate::{
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind, Severity},
    resolve::{DefId, PackageId},
    source::FileId,
};
use code::{List, Made};

/// Whose code a token is. All that is written in one `quote` has a mark of its own each time
/// that the quote is run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Mark(u32);

impl Mark {
    /// What the program itself has, at a call too.
    pub const NONE: Mark = Mark(0);
}

/// What is known of a mark.
#[derive(Clone, Copy, Debug)]
struct Quoted {
    /// The mark of the quote around it, whose names it sees too.
    parent: Mark,
    /// The module that the quote is written in.
    home: DefId,
    /// The macro that ran, as it was called.
    name: Symbol,
}

/// A run of a `quote`.
#[derive(Clone, Copy, Debug)]
struct Quote {
    /// The number of the one around it, or 0
    around: u32,
    /// The macro that runs, as it was called
    name: Symbol,
    /// Where it is written
    file: FileId,
    home: DefId,
}

/// Where a macro is called, as it is shown.
#[derive(Clone, Copy, Debug)]
struct Place {
    file: FileId,
    span: Span,
}

/// A call that is running.
#[derive(Clone, Copy, Debug)]
struct Running {
    name: Symbol,
    /// Its `@name`
    at: Written,
    /// The whole call
    place: Place,
    module: DefId,
    /// The constant that has what it gives
    made: Option<DefId>,
}

/// Everything that is known of the macros of a program.
#[derive(Default)]
pub(crate) struct Macros {
    lists: Vec<List>,
    /// By the number of the mark, less one
    quoted: Vec<Quoted>,
    /// By their number, less one
    quotes: Vec<Quote>,
    /// The mark that a quote gives what has the other mark already.
    mark_of: HashMap<(u32, Mark), Mark>,
    /// The lists that something was read of, as the parser reads them.
    built: HashMap<u32, Built>,
    /// By their number, less one
    places: Vec<Place>,
    made: HashMap<FileId, Rc<Made>>,
    /// The tokens of the other files that were read.
    lexed: HashMap<FileId, Rc<hex_syntax::lexer::LexOutput>>,
    /// What is known of the declarations that macros are given.
    pub(crate) given: Vec<Given>,
    running: Vec<Running>,
    /// The package as it is written, whose macros run now.
    version: Option<PackageId>,
    /// The file that stands for each of a package, once its macros ran.
    expanded: HashMap<PackageId, HashMap<FileId, FileId>>,
    /// What is said of the calls that gave some of a file, and of the tokens of the file that
    /// it is made of.
    said: HashMap<FileId, Vec<Diagnostic>>,
    /// The packages whose declarations are not all there, since a macro failed.
    broken: HashSet<PackageId>,
    /// The module of the finished package that stands for one of the package as written.
    same: std::cell::RefCell<HashMap<(DefId, PackageId), DefId>>,
    /// The names that the code of a macro looked for in a module, and did not find there.
    missed: std::cell::RefCell<HashSet<(DefId, Symbol)>>,
}

impl Macros {
    fn made(&self, file: FileId) -> Option<&Rc<Made>> {
        if self.made.is_empty() { None } else { self.made.get(&file) }
    }

    fn quoted(&self, mark: Mark) -> Option<&Quoted> {
        self.quoted.get(mark.0.checked_sub(1)? as usize)
    }

    /// The package as it is written, whose macros run now.
    pub fn version(&self) -> Option<PackageId> {
        self.version
    }

    pub fn is_broken(&self, package: PackageId) -> bool {
        self.broken.contains(&package)
    }

    /// Starts a run of a quote, which is in the one numbered `around`, if any.
    /// It is written in `file`, in the module `home`.
    pub fn quote(&mut self, around: u32, file: FileId, home: DefId) -> u32 {
        let Some(running) = self.running.last() else { return 0 };
        self.quotes.push(Quote { around, name: running.name, file, home });
        self.quotes.len() as u32
    }

    fn quote_of(&self, quote: u32) -> Option<Quote> {
        self.quotes.get(quote.checked_sub(1)? as usize).copied()
    }

    /// The mark of what the quote numbered `quote` holds with the mark `own`.
    fn mark(&mut self, quote: u32, own: Mark) -> Mark {
        if let Some(&known) = self.mark_of.get(&(quote, own)) {
            return known;
        }
        let Some(Quote { around, name, home, .. }) = self.quote_of(quote) else { return own };
        let home = self.quoted(own).map_or(home, |own| own.home);
        let parent = if around == 0 { Mark::NONE } else { self.mark(around, own) };
        self.quoted.push(Quoted { parent, home, name });
        let mark = Mark(self.quoted.len() as u32);
        self.mark_of.insert((quote, own), mark);
        mark
    }

    /// Whether a name with the mark `mark` sees a variable that is declared with the mark
    /// `declared` (spec 7.10.8).
    pub fn sees(&self, mark: Mark, declared: Mark) -> bool {
        if mark == declared {
            return true;
        }
        let mut around = mark;
        while let Some(quoted) = self.quoted(around) {
            around = quoted.parent;
            if (around != Mark::NONE) && (around == declared) {
                return true;
            }
        }
        false
    }

    fn place(&mut self, file: FileId, span: Span) -> u32 {
        self.places.push(Place { file, span });
        self.places.len() as u32
    }
}

impl Db {
    fn is_made(&self, file: FileId) -> bool {
        self.macros.made(file).is_some()
    }

    /// Whose code is at `at` in `file`.
    pub(crate) fn mark_at(&self, file: FileId, at: u32) -> Mark {
        self.macros.made(file).map_or(Mark::NONE, |made| made.written(at).mark)
    }

    /// Where what `span` of `file` holds is written, in a file that the program has.
    fn written(&self, file: FileId, span: Span) -> Written {
        match self.macros.made(file) {
            Some(made) => made.written_whole(span),
            None => Written { file, span, mark: Mark::NONE, call: 0 },
        }
    }

    fn shown(&self, written: Written) -> Place {
        let own = Place { file: written.file, span: written.span };
        if written.mark == Mark::NONE {
            return own;
        }
        let place = written
            .call
            .checked_sub(1)
            .and_then(|at| self.macros.places.get(at as usize));
        place.copied().unwrap_or(own)
    }

    /// Where something about what `span` of `file` holds is shown: where it is written, or,
    /// for the code of a macro, where the macro is called.
    pub(crate) fn shown_at(&self, file: FileId, span: Span) -> (FileId, Span) {
        let Place { file, span } = self.shown(self.written(file, span));
        (file, span)
    }

    /// The name of the file, the line, and the column that `span` of `file` is shown at. What is in
    /// the code of a macro counts as its caller's.
    pub(crate) fn line_and_column(&self, file: FileId, span: Span) -> (String, u32, u32) {
        let (file, span) = self.shown_at(file, span);
        let source = self.sources.get(file);
        let before = &source.text[..span.start as usize];
        let line = before.rfind('\n').map_or(0, |at| at + 1);
        let column = before[line..].chars().count() + 1;
        (
            source.path.display().to_string(),
            source.line(span.start),
            column as u32,
        )
    }

    /// The line that `span` of `file` is shown on.
    pub(crate) fn line_at(&self, file: FileId, span: Span) -> u32 {
        let (file, span) = self.shown_at(file, span);
        self.sources.get(file).line(span.start)
    }

    /// What `span` of `file` holds, as it is written: a call of a macro, and not what it gave.
    pub(crate) fn source_text(&self, file: FileId, span: Span) -> String {
        let written = self.written(file, span);
        let (file, span) = if written.mark == Mark::NONE { (written.file, written.span) } else { (file, span) };
        self.sources.get(file).text[span.range()].to_string()
    }

    /// Moves `error` to where it is shown. Where that is not where it is written, there is a
    /// note of that, but for the code of `core`, which is as a part of the language.
    pub(crate) fn show_written(&self, error: &mut Diagnostic) -> Option<Diagnostic> {
        self.macros.made(error.file)?;
        let written = self.written(error.file, error.span);
        let place = self.shown(written);
        (error.file, error.span) = (place.file, place.span);
        let quoted = self.macros.quoted(written.mark)?;
        if (error.severity() != Severity::Error) || (self.def(quoted.home).package == Db::CORE) {
            return None;
        }
        let text = format!(
            "it is in the code that `@{}` gives, which is written here",
            self.text(quoted.name)
        );
        Some(Diagnostic {
            file: written.file,
            span: written.span,
            kind: DiagnosticKind::Note(text),
        })
    }
}
