//! Tokens that macros read and give, and the files that are made of them.

use std::{path::Path, rc::Rc};

use hex_syntax::{
    ast::Ast,
    lexer::{self, DocComment, LexOutput, tokenize},
    parser::{Group, Holds, ParseError, Part as ReadPart, parse_grouped, parse_part},
    span::Span,
    stack,
    symbol::{Interner, Symbol},
    token::{self, TokenKind},
    tt,
};

use super::{Db, Mark};
use crate::{
    db::ParsedFile,
    diagnostics::{Diagnostic, DiagnosticKind},
    source::FileId,
};

/// Where some code is written, and whose it is.
#[derive(Clone, Copy, Debug)]
pub struct Written {
    /// A file that the program has, and never one that is made.
    pub file: FileId,
    pub span: Span,
    pub mark: Mark,
    /// The number of the place that the code of a macro is shown at, once it is put
    /// somewhere, or 0.
    pub call: u32,
}

/// What was before a token where it is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Gap {
    None,
    Space,
    Line,
}

impl Gap {
    pub fn of(text: &str) -> Gap {
        match text {
            "" => Gap::None,
            _ if text.contains('\n') => Gap::Line,
            _ => Gap::Space,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: TokenKind,
    /// Its text, when that is not what is written there.
    pub text: Option<Symbol>,
    pub at: Written,
    pub gap: Gap,
}

#[derive(Clone, Copy, Debug)]
pub enum Piece {
    Token(Token),
    /// A `///` line, which is before a token
    Doc(Token),
    /// Before an expression that a `$` there put in, which stays one
    Open(Written),
    Close,
}

/// Tokens that a macro has, by the number of the list. That of none is 0.
#[derive(Default)]
pub(super) struct List {
    parts: Vec<Part>,
    /// All of its tokens, once anything asks for them
    all: Option<Rc<[Piece]>>,
    is_expr: Option<bool>,
}

enum Part {
    Pieces(Vec<Piece>),
    List(u32),
    /// What the `$` there puts in
    Put {
        list: u32,
        at: Written,
        gap: Gap,
    },
}

/// Where a run of the text of a made file comes from.
#[derive(Clone, Copy, Debug)]
struct Origin {
    /// Where it starts in the made file
    start: u32,
    at: Written,
    /// Each byte of it is the one so far into `at`.
    is_text: bool,
}

/// What is known of a file that is made of tokens.
#[derive(Default)]
pub(super) struct Made {
    /// In the order of the file, with no gaps
    origins: Vec<Origin>,
    /// Where each group is in the text, and where the `$` that put it in is
    groups: Vec<(Group, Span, Written)>,
    /// What calls gave
    pub results: Vec<Span>,
    /// Where each call that failed would have put something, and where it is written
    pub failed: Vec<(u32, FileId, Span)>,
}

impl Made {
    fn origin(&self, at: u32) -> Option<&Origin> {
        let index = self.origins.partition_point(|origin| origin.start <= at);
        self.origins.get(index.checked_sub(1)?)
    }

    /// Where the byte `at` comes from. One that is made for the file comes from what is
    /// before it.
    pub fn written(&self, at: u32) -> Written {
        let Some(origin) = self.origin(at) else {
            return self.origins.first().map_or(NOWHERE, |origin| origin.at);
        };
        if !origin.is_text {
            return origin.at;
        }
        let from = (origin.at.span.start + (at - origin.start)).min(origin.at.span.end);
        Written { span: Span::new(from, from), ..origin.at }
    }

    /// Where all of `span` comes from. An expression of a macro's code that starts or ends
    /// with what a `$` put in is that code all the same.
    pub fn written_whole(&self, span: Span) -> Written {
        let first = self.written(span.start);
        if span.is_empty() {
            return first;
        }
        let ends = self.written(span.end - 1);
        let last = match self.origin(span.end - 1) {
            Some(origin) if origin.is_text => ends.span.start + 1,
            _ => ends.span.end,
        };
        let last = Written { span: Span::new(ends.span.start, last), ..ends };
        // Those that are less than all of it, the outermost first
        let mut inside = self
            .groups
            .iter()
            .filter(|(_, own, _)| (span.start <= own.start) && (own.end <= span.end) && (*own != span));
        let first = inside
            .clone()
            .find(|(_, own, _)| own.start == span.start)
            .map_or(first, |&(.., at)| at);
        let last = inside
            .find(|(_, own, _)| own.end == span.end)
            .map_or(last, |&(.., at)| at);
        if first.mark == last.mark {
            // Where it goes on elsewhere, only the start is shown.
            let is_one = (first.file == last.file) && (first.span.start <= last.span.end);
            let end = if is_one { last.span.end } else { first.span.end };
            let end = end.max(first.span.start + 1);
            return Written { span: Span::new(first.span.start, end), ..first };
        }
        // Only a macro puts what others wrote beside its own, so it is that one's code.
        let whose = if first.mark == Mark::NONE { last } else { first };
        let start = self.origins.partition_point(|origin| origin.start <= span.start).max(1) - 1;
        let own = self.origins[start..]
            .iter()
            .take_while(|origin| origin.start < span.end);
        let own = own.filter(|origin| (origin.at.mark == whose.mark) && (origin.at.file == whose.file));
        let whole = own.map(|origin| origin.at.span).reduce(Span::to);
        Written { span: whole.unwrap_or(whose.span), ..whose }
    }
}

const NOWHERE: Written = Written {
    file: FileId::FIRST,
    span: Span::new(0, 0),
    mark: Mark::NONE,
    call: 0,
};

/// Tokens put one after another, as a file has them.
#[derive(Default)]
struct Builder {
    text: String,
    lexed: LexOutput,
    made: Made,
    /// How far in the line of the call is that a result is of
    indent: usize,
    /// The lines that brackets around are opened on, of which each is once in what is after it
    brackets: Vec<Bracket>,
    /// How many lines there are before this one
    lines: u32,
    /// The groups that are not closed, by the number of the first token
    open: Vec<(u32, Written)>,
}

/// A bracket that is not closed.
#[derive(Clone, Copy)]
struct Bracket {
    line: u32,
    /// Whether it is the last on its line, so that lines after it are further in
    counts: bool,
}

/// Tokens as the parser reads them.
pub struct Built {
    pub text: String,
    pub lexed: LexOutput,
    made: Made,
    /// The number of the piece that each token is
    pub pieces: Vec<u32>,
}

impl Builder {
    fn at(&self) -> u32 {
        self.text.len() as u32
    }

    fn count(&self) -> u32 {
        self.lexed.tokens.len() as u32
    }

    fn origin(&mut self, at: Written, is_text: bool) {
        let start = self.at();
        self.made.origins.push(Origin { start, at, is_text });
    }

    fn is_after_open(&self) -> bool {
        let last = self.lexed.tokens.last().map(|token| token.kind);
        matches!(last, Some(tt!['('] | tt!['['] | tt!['{']))
    }

    fn is_after_comma(&self) -> bool {
        self.lexed.tokens.last().is_some_and(|token| token.kind == tt![,])
    }

    /// Whether no space is before a token of the kind `next`, though one may be where it is
    /// written, which can be beside other tokens.
    fn is_tight(&self, next: TokenKind) -> bool {
        let last = self.lexed.tokens.last().map(|token| token.kind);
        matches!(next, tt![')'] | tt![']'] | tt![,] | tt![;] | tt![:]) || matches!(last, Some(tt!['('] | tt!['[']))
    }

    /// Starts a new line, as far in as the brackets around it say.
    fn line(&mut self) {
        while self.text.ends_with(' ') {
            self.text.pop();
        }
        if !self.text.is_empty() && !self.text.ends_with('\n') {
            self.text.push('\n');
        }
        self.lines += 1;
        let by = self.indent + (4 * self.brackets.iter().filter(|own| own.counts).count());
        self.text.extend(std::iter::repeat_n(' ', by));
    }

    /// Adds `text`, a token of the kind `kind`.
    fn token(&mut self, kind: TokenKind, text: &str, interner: &mut Interner) {
        let start = self.at();
        self.text.push_str(text);
        self.lexed
            .tokens
            .push(token::Token { kind, span: Span::new(start, self.at()) });
        // The value of a literal is the same wherever it is.
        if matches!(
            kind,
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![c_str_lit]
        ) && let Ok(read) = tokenize(text, interner)
            && let Some(&own) = read.literals.first()
        {
            self.lexed.literals.push(lexer::Literal { start, ..own });
        }
    }

    /// Adds the text at `span` of `file`, with its tokens and all that is known of them.
    fn copy(&mut self, db: &mut Db, file: FileId, span: Span) {
        if span.is_empty() {
            return;
        }
        let lexed = db.lexed(file);
        let (from, first) = (self.at(), self.count());
        let moved = |own: Span| Span::new((own.start - span.start) + from, (own.end - span.start) + from);
        let inside = |own: Span| (span.start <= own.start) && (own.end <= span.end);
        let start = lexed.tokens.partition_point(|token| token.span.start < span.start);
        let end = lexed.tokens.partition_point(|token| token.span.end <= span.end);
        let end = end.min(lexed.tokens.len() - 1).max(start);
        for token in &lexed.tokens[start..end] {
            self.lexed
                .tokens
                .push(token::Token { span: moved(token.span), ..*token });
        }
        let docs = lexed.docs.iter().filter(|doc| inside(doc.span));
        let renumbered = |token: u32| (token.max(start as u32) - start as u32) + first;
        self.lexed.docs.extend(docs.map(|doc| DocComment {
            span: moved(doc.span),
            token: renumbered(doc.token),
        }));
        let literals = lexed.literals.partition_point(|own| own.start < span.start);
        for &own in lexed.literals[literals..].iter().take_while(|own| own.start < span.end) {
            let start = (own.start - span.start) + from;
            self.lexed.literals.push(lexer::Literal { start, ..own });
        }
        self.text.push_str(span.text(&db.sources.get(file).text));
        let Some(made) = db.macros.made(file) else {
            let at = Written { file, span, mark: Mark::NONE, call: 0 };
            self.made.origins.push(Origin { start: from, at, is_text: true });
            return;
        };
        let first_origin = made
            .origins
            .partition_point(|own| own.start <= span.start)
            .saturating_sub(1);
        for (index, own) in made.origins.iter().enumerate().skip(first_origin) {
            if own.start >= span.end {
                break;
            }
            let end = made.origins.get(index + 1).map_or(span.end, |next| next.start);
            let cut = span.start.saturating_sub(own.start);
            let mut at = own.at;
            if own.is_text {
                let from = at.span.start + cut;
                at.span = Span::new(from.min(at.span.end), (from + (end - own.start - cut)).min(at.span.end));
            }
            let start = (own.start.max(span.start) - span.start) + from;
            self.made.origins.push(Origin { start, at, is_text: own.is_text });
        }
        for &(group, own, at) in made.groups.iter().filter(|(_, own, _)| inside(*own)) {
            let group = Group {
                start: renumbered(group.start),
                end: renumbered(group.end),
                ..group
            };
            self.made.groups.push((group, moved(own), at));
        }
        self.made
            .results
            .extend(made.results.iter().filter(|own| inside(**own)).map(|&own| moved(own)));
        let failed = made.failed.iter().filter(|own| inside(Span::new(own.0, own.0)));
        self.made
            .failed
            .extend(failed.map(|&(at, file, call)| ((at - span.start) + from, file, call)));
    }

    /// Adds `pieces`, and gives the number of the piece that each token of them is.
    fn pieces(&mut self, pieces: &[Piece], db: &mut Db) -> Vec<u32> {
        let mut numbers = Vec::with_capacity(pieces.len());
        // The first starts where the call did.
        let mut is_first = true;
        for (index, piece) in pieces.iter().enumerate() {
            let is_after_doc = (index > 0) && matches!(pieces[index - 1], Piece::Doc(_));
            match *piece {
                Piece::Token(own) => {
                    let closes = matches!(own.kind, tt![')'] | tt![']'] | tt!['}']);
                    if closes {
                        self.brackets.pop();
                    }
                    match own.gap {
                        _ if std::mem::take(&mut is_first) => {}
                        _ if is_after_doc => self.line(),
                        // Nothing is between the two.
                        _ if closes && self.is_after_open() => {}
                        Gap::None if self.is_after_comma() && !self.is_tight(own.kind) && (own.kind != tt![>]) => {
                            self.text.push(' ')
                        }
                        Gap::None => {}
                        Gap::Space if self.is_tight(own.kind) => {}
                        Gap::Space => self.text.push(' '),
                        Gap::Line => self.line(),
                    }
                    if matches!(own.kind, tt!['('] | tt!['['] | tt!['{']) {
                        if let Some(last) = self.brackets.last_mut() {
                            last.counts &= last.line != self.lines;
                        }
                        self.brackets.push(Bracket { line: self.lines, counts: true });
                    }
                    self.origin(own.at, own.text.is_none());
                    let text = db.token_text(&own).to_string();
                    self.token(own.kind, &text, &mut db.interner);
                    numbers.push(index as u32);
                }
                Piece::Doc(own) => {
                    self.line();
                    self.origin(own.at, own.text.is_none());
                    let start = self.at();
                    let text = db.token_text(&own).to_string();
                    self.text.push_str(&text);
                    let doc = DocComment {
                        span: Span::new(start, self.at()),
                        token: self.count(),
                    };
                    self.lexed.docs.push(doc);
                    self.text.push('\n');
                    is_first = false;
                }
                Piece::Open(at) => {
                    self.open.push((self.count(), at));
                }
                Piece::Close => {
                    if let Some((start, at)) = self.open.pop()
                        && let Some(first) = self.lexed.tokens.get(start as usize)
                    {
                        let group = Group { start, end: self.count(), holds: Holds::Expr };
                        self.made
                            .groups
                            .push((group, Span::new(first.span.start, self.at()), at));
                    }
                }
            }
        }
        numbers
    }

    /// Adds what a call gave, which holds `holds`.
    fn result(&mut self, pieces: &[Piece], holds: Holds, indent: usize, call: Written, db: &mut Db) {
        self.indent = indent;
        self.brackets.clear();
        let (start, from) = (self.count(), self.at());
        self.pieces(pieces, db);
        let group = Group { start, end: self.count(), holds };
        let span = Span::new(from, self.at());
        self.made.groups.push((group, span, call));
        self.made.results.push(span);
    }

    fn finish(mut self) -> (String, LexOutput, Made) {
        let end = self.at();
        self.lexed
            .tokens
            .push(token::Token { kind: tt![eof], span: Span::new(end, end) });
        // An outer group before those in it, as `written_whole` needs them.
        self.made
            .groups
            .sort_by_key(|(group, ..)| (group.start, std::cmp::Reverse(group.end)));
        // One between two parts was in both.
        self.made.failed.dedup();
        (self.text, self.lexed, self.made)
    }
}

/// What a `Builder` is given for a file: some of another file as it is, and what calls gave.
pub(super) enum Section<'a> {
    Copy(Span),
    /// A call that failed, which nothing takes the place of
    Failed(Span),
    /// `pieces`, which hold `holds`, for the call at `call`. One that is no part of a line
    /// starts its own.
    Result {
        pieces: &'a [Piece],
        holds: Holds,
        call: Written,
        /// How far in the line is that the call is on
        indent: usize,
        is_own_line: bool,
    },
}

impl Db {
    // ---------------------------------------------------------------------
    // Reading files

    pub(super) fn lexed(&mut self, file: FileId) -> Rc<LexOutput> {
        if let Some(known) = self.macros.lexed.get(&file) {
            return known.clone();
        }
        let lexed = tokenize(&self.sources.get(file).text, &mut self.interner).unwrap_or_default();
        let lexed = Rc::new(lexed);
        self.macros.lexed.insert(file, lexed.clone());
        lexed
    }

    /// The tokens at `span` of `file`.
    pub(crate) fn pieces_at(&mut self, file: FileId, span: Span) -> Vec<Piece> {
        let lexed = self.lexed(file);
        let made = self.macros.made(file).cloned();
        let start = lexed.tokens.partition_point(|token| token.span.start < span.start);
        let end = lexed.tokens.partition_point(|token| token.span.end <= span.end);
        let end = end.min(lexed.tokens.len().saturating_sub(1)).max(start);
        let text = &self.sources.get(file).text;
        let mut out = Vec::with_capacity(end - start);
        // Where what was read last ends
        let mut last = start.checked_sub(1).map_or(0, |at| lexed.tokens[at].span.end);
        let mut docs = lexed.docs.iter().filter(|doc| doc.span.start >= span.start).peekable();
        let groups = made.as_ref().map_or(&[][..], |made| &made.groups);
        let is_whole = |own: &Span| (span.start <= own.start) && (own.end <= span.end) && !own.is_empty();
        let groups: Vec<&(Group, Span, Written)> = groups
            .iter()
            .filter(|(group, own, _)| is_whole(own) && (group.holds == Holds::Expr))
            .collect();
        let mut opens = groups.iter().peekable();
        let mut closes: Vec<u32> = groups.iter().map(|(_, own, _)| own.end).collect();
        closes.sort_unstable();
        let mut closes = closes.into_iter().peekable();
        let mut named = Vec::new();
        let written = |span: Span| match &made {
            Some(made) => made.token(span),
            None => (Written { file, span, mark: Mark::NONE, call: 0 }, true),
        };
        let doc_piece = |at: Written| Piece::Doc(Token { kind: tt![eof], text: None, at, gap: Gap::Line });
        for (index, token) in lexed.tokens[start..end].iter().enumerate() {
            while let Some(doc) = docs.next_if(|doc| doc.token as usize == (start + index)) {
                out.push(doc_piece(written(doc.span).0));
                last = doc.span.end;
            }
            while let Some((_, _, at)) = opens.next_if(|(_, own, _)| own.start == token.span.start) {
                out.push(Piece::Open(*at));
            }
            let (at, is_text) = written(token.span);
            let gap = Gap::of(&text[(last as usize)..(token.span.start as usize)]);
            if !is_text {
                named.push((out.len(), token.span));
            }
            out.push(Piece::Token(Token { kind: token.kind, text: None, at, gap }));
            last = token.span.end;
            while closes.next_if(|&end| end == token.span.end).is_some() {
                out.push(Piece::Close);
            }
        }
        // Those before a `$`, which comes next
        out.extend(
            docs.take_while(|doc| doc.span.end <= span.end)
                .map(|doc| doc_piece(written(doc.span).0)),
        );
        for (index, span) in named {
            let text = self.interner.intern(span.text(&self.sources.get(file).text));
            if let Piece::Token(token) = &mut out[index] {
                token.text = Some(text);
            }
        }
        out
    }

    pub(crate) fn token_text(&self, token: &Token) -> &str {
        match token.text {
            Some(text) => self.interner.resolve(text),
            None => token.at.span.text(&self.sources.get(token.at.file).text),
        }
    }

    // ---------------------------------------------------------------------
    // Lists

    /// A list of `pieces`.
    pub(crate) fn list(&mut self, pieces: Vec<Piece>) -> u32 {
        if pieces.is_empty() {
            return 0;
        }
        self.macros.lists.push(List {
            parts: vec![Part::Pieces(pieces)],
            ..List::default()
        });
        self.macros.lists.len() as u32
    }

    /// The tokens of `text`, which is not what is written at `at`.
    pub(crate) fn made_pieces(&mut self, text: &str, at: Written) -> Vec<Piece> {
        let Ok(lexed) = tokenize(text, &mut self.interner) else { return Vec::new() };
        let mut last = 0;
        let mut out = Vec::new();
        for token in lexed.tokens.iter().filter(|token| token.kind != tt![eof]) {
            let gap = Gap::of(&text[last..(token.span.start as usize)]);
            last = token.span.end as usize;
            let text = Some(self.interner.intern(token.span.text(text)));
            out.push(Piece::Token(Token { kind: token.kind, text, at, gap }));
        }
        out
    }

    pub(crate) fn made_list(&mut self, text: &str, at: Written) -> u32 {
        let pieces = self.made_pieces(text, at);
        self.list(pieces)
    }

    /// A list that is added to.
    pub(crate) fn new_list(&mut self) -> u32 {
        self.macros.lists.push(List::default());
        self.macros.lists.len() as u32
    }

    fn add(&mut self, list: u32, part: Part) {
        if let Some(own) = list
            .checked_sub(1)
            .and_then(|at| self.macros.lists.get_mut(at as usize))
        {
            own.parts.push(part);
        }
    }

    pub(crate) fn joined(&mut self, first: u32, second: u32) -> u32 {
        match (first, second) {
            (0, other) | (other, 0) => other,
            _ => {
                let list = self.new_list();
                self.add(list, Part::List(first));
                self.add(list, Part::List(second));
                list
            }
        }
    }

    /// Adds what is written at `span` in the quote numbered `quote`.
    pub(crate) fn add_quoted(&mut self, list: u32, quote: u32, span: Span) {
        let Some(own) = self.macros.quote_of(quote) else { return };
        let mut pieces = self.pieces_at(own.file, span);
        for piece in &mut pieces {
            if let Piece::Token(Token { at, .. }) | Piece::Doc(Token { at, .. }) | Piece::Open(at) = piece {
                at.mark = self.macros.mark(quote, at.mark);
            }
        }
        self.add(list, Part::Pieces(pieces));
    }

    /// Adds the list `put` for the `$` at `span` in the quote numbered `quote`.
    pub(crate) fn add_put(&mut self, list: u32, quote: u32, put: u32, span: Span) {
        let Some(own) = self.macros.quote_of(quote) else { return };
        let dollar = self.pieces_at(own.file, Span::new(span.start, span.start + 1));
        let Some(Piece::Token(dollar)) = dollar.into_iter().find(|piece| matches!(piece, Piece::Token(_))) else {
            return;
        };
        let mark = self.macros.mark(quote, dollar.at.mark);
        let at = Written { mark, ..self.written(own.file, span) };
        self.add(list, Part::Put { list: put, at, gap: dollar.gap });
    }

    /// A `///` line that says `line`.
    pub(crate) fn doc_list(&mut self, line: &str, at: Written) -> u32 {
        let text = Some(self.interner.intern(&format!("/// {line}")));
        self.list(vec![Piece::Doc(Token { kind: tt![eof], text, at, gap: Gap::Line })])
    }

    /// All tokens of `list`.
    pub(crate) fn all_of(&mut self, list: u32) -> Rc<[Piece]> {
        let Some(at) = list.checked_sub(1).map(|at| at as usize) else { return Rc::default() };
        let Some(own) = self.macros.lists.get_mut(at) else { return Rc::default() };
        if let Some(all) = &own.all {
            return all.clone();
        }
        let parts = std::mem::take(&mut own.parts);
        let mut out = Vec::new();
        // What was before each `$` since the last token, where nothing took its place.
        let mut before = Gap::None;
        stack::deep(|| {
            for part in &parts {
                let start = out.len();
                match part {
                    Part::Pieces(pieces) => out.extend_from_slice(pieces),
                    &Part::List(list) => self.append(list, &mut out),
                    &Part::Put { list, at, gap } => {
                        let is_one = self.is_expr(list);
                        let pieces = self.all_of(list);
                        if is_one {
                            out.push(Piece::Open(at));
                        }
                        out.extend_from_slice(&pieces);
                        // What was before the `$` is before what takes its place.
                        let mut put = out[start..].iter_mut();
                        match put.find(|piece| matches!(piece, Piece::Token(_))) {
                            Some(Piece::Token(first)) => first.gap = gap,
                            _ => {
                                before = before.max(gap);
                                continue;
                            }
                        }
                        if is_one {
                            out.push(Piece::Close);
                        }
                    }
                }
                let mut added = out[start..].iter_mut();
                if let Some(Piece::Token(first)) = added.find(|piece| matches!(piece, Piece::Token(_))) {
                    first.gap = first.gap.max(std::mem::replace(&mut before, Gap::None));
                }
            }
        });
        let all: Rc<[Piece]> = out.into();
        self.macros.lists[at].all = Some(all.clone());
        all
    }

    /// Adds the tokens of `list` to `out`, and keeps nothing.
    fn append(&mut self, list: u32, out: &mut Vec<Piece>) {
        let own = &self.macros.lists[(list - 1) as usize];
        if own.all.is_none()
            && let [Part::List(first), Part::List(second)] = own.parts[..]
        {
            stack::deep(|| {
                self.append(first, out);
                self.append(second, out);
            });
            return;
        }
        out.extend_from_slice(&self.all_of(list));
    }

    /// Whether `list` is one expression that could fall apart: it has more than one token.
    pub(crate) fn is_expr(&mut self, list: u32) -> bool {
        let Some(at) = list.checked_sub(1).map(|at| at as usize) else { return false };
        if let Some(known) = self.macros.lists[at].is_expr {
            return known;
        }
        let pieces = self.all_of(list);
        let mut kinds = pieces.iter().filter_map(|piece| match piece {
            Piece::Token(token) => Some(token.kind),
            _ => None,
        });
        // One token is never apart from itself, and all but the range `..` go anywhere.
        let may_fall_apart = kinds.next() == Some(tt![..]) || kinds.next().is_some();
        let is_expr = may_fall_apart && {
            let mut built = self.built(&pieces);
            let read = self.read(&mut built, 0, ReadPart::Expr);
            read.is_ok_and(|(end, _)| end == built.pieces.len())
        };
        self.macros.lists[at].is_expr = Some(is_expr);
        is_expr
    }

    // ---------------------------------------------------------------------
    // Making files

    /// `pieces`, to be parsed.
    pub(crate) fn built(&mut self, pieces: &[Piece]) -> Built {
        let mut builder = Builder::default();
        let numbers = builder.pieces(pieces, self);
        let (text, lexed, made) = builder.finish();
        Built { text, lexed, made, pieces: numbers }
    }

    /// The code in `list` as one line of text, as it is written but for its comments.
    pub(crate) fn source_of_list(&mut self, list: u32) -> String {
        let all = self.all_of(list);
        let mut pieces: Vec<Piece> = all
            .iter()
            .copied()
            .filter(|piece| !matches!(piece, Piece::Doc(_)))
            .collect();
        for piece in &mut pieces {
            if let Piece::Token(Token { gap: gap @ Gap::Line, .. }) = piece {
                *gap = Gap::Space;
            }
        }
        self.built(&pieces).text
    }

    /// `list`, to be parsed.
    pub(crate) fn take_built(&mut self, list: u32) -> Built {
        match self.macros.built.remove(&list) {
            Some(built) => built,
            None => {
                let pieces = self.all_of(list);
                self.built(&pieces)
            }
        }
    }

    pub(crate) fn keep_built(&mut self, list: u32, built: Built) {
        self.macros.built.insert(list, built);
    }

    /// The tokens of `list`, about which errors are shown at `span` of `file`.
    pub(crate) fn list_shown(&mut self, list: u32, file: FileId, span: Span) -> u32 {
        let call = self.macros.place(file, span);
        let mut pieces = self.all_of(list).to_vec();
        for piece in &mut pieces {
            if let Piece::Token(Token { at, .. }) | Piece::Doc(Token { at, .. }) | Piece::Open(at) = piece
                && (at.call == 0)
            {
                at.call = call;
            }
        }
        self.list(pieces)
    }

    /// Parses the `part` that starts with the token numbered `from` of `built`, and gives the
    /// number of the token after it.
    pub(crate) fn read(&mut self, built: &mut Built, from: usize, part: ReadPart) -> Result<(usize, Ast), ParseError> {
        let groups = built.made.groups.iter().map(|&(group, ..)| group).collect();
        parse_part(&built.text, &mut built.lexed, groups, from, part, &mut self.interner)
    }

    /// The file `path` made of `sections`, which are of the file `from`. `said` is what is
    /// said of it already.
    pub(super) fn make_file(
        &mut self,
        path: &Path,
        from: FileId,
        sections: &[Section],
        said: Vec<Diagnostic>,
    ) -> FileId {
        let mut builder = Builder::default();
        for section in sections {
            match *section {
                Section::Copy(span) => builder.copy(self, from, span),
                Section::Failed(span) => builder.made.failed.push((builder.at(), from, span)),
                Section::Result { pieces, holds, call, indent, is_own_line } => {
                    if is_own_line && !pieces.is_empty() {
                        builder.indent = indent;
                        builder.brackets.clear();
                        builder.line();
                    }
                    builder.result(pieces, holds, indent, call, self);
                }
            }
        }
        let (text, lexed, made) = builder.finish();
        self.keep_file(path, text, lexed, made, said)
    }

    /// The file `path` made of `pieces` alone.
    pub(super) fn make_piece_file(&mut self, path: &Path, pieces: &[Piece]) -> FileId {
        let Built { text, lexed, made, .. } = self.built(pieces);
        self.keep_file(path, text, lexed, made, Vec::new())
    }

    fn keep_file(&mut self, path: &Path, text: String, lexed: LexOutput, made: Made, said: Vec<Diagnostic>) -> FileId {
        let groups = made.groups.iter().map(|&(group, ..)| group).collect();
        let parsed = parse_grouped(&text, lexed.clone(), groups, &mut self.interner);
        let file = self.sources.add_made(path, text);
        let errors = parsed.errors.iter().map(|error| Diagnostic {
            file,
            span: error.span,
            kind: DiagnosticKind::Parse(error.kind),
        });
        let diagnostics = said.iter().cloned().chain(errors).collect();
        self.macros.said.insert(file, said);
        self.set_ast(file, ParsedFile { file, ast: parsed.ast, diagnostics });
        self.macros.lexed.insert(file, Rc::new(lexed));
        self.macros.made.insert(file, Rc::new(made));
        file
    }
}

impl Made {
    /// Where each expression is that a macro put together with something else.
    pub fn group_spans(&self) -> impl Iterator<Item = Span> + '_ {
        let groups = self.groups.iter().filter(|(group, ..)| group.holds == Holds::Expr);
        groups.map(|&(_, span, _)| span)
    }

    /// Where the token at `span` comes from, and whether its text is what is written there.
    fn token(&self, span: Span) -> (Written, bool) {
        let Some(origin) = self.origin(span.start) else { return (NOWHERE, true) };
        if !origin.is_text {
            return (origin.at, false);
        }
        let from = origin.at.span.start + (span.start - origin.start);
        let span = Span::new(from, from + span.len());
        (Written { span, ..origin.at }, true)
    }
}
