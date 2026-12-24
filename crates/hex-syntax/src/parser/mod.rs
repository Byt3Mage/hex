//! Recursive-descent parser from the lexer's tokens to the flat `Ast` of one
//! file. Every node is stored in an `Ast` arena and is referred to by id. Parsing
//! never stops at an error, which is recorded and replaced by an `Error` node
//! so later passes see a complete tree.
//!
//! This module holds the parser state, token access, diagnostics,
//! speculation (snapshots and rewinds), and error recovery. The grammar is
//! split by concern: `items`, `blocks`, `patterns`, `exprs` (operators),
//! `primary` (postfix and atoms), `control` (control flow and closures),
//! `origins`, and `asm`.
//!
//! The grammar itself is section 3 of the language definition. Each rule
//! is parsed by the method of the same name (`fn_decl`, `range_expr`,
//! `pattern_atom`), whose doc comment quotes the rule; `type` is `ty`.
//! Where a construct is chosen by its first token, a table picks it:
//! `items::ITEMS` (declaration keywords), `primary::PRIMARY` and
//! `primary::POSTFIX` (expression atoms and postfixes), `ops` (prefix,
//! binary, comparison, and compound-assignment operators), and `asm::ISAS`
//! (the operand parser of each instruction set). `dispatch` builds the
//! tables keyed by token.
//!
//! # How to add syntax
//!
//! 1. Change the grammar in the language definition first.
//! 2. Add the AST node in `ast.rs`, and any new token in
//!    `token.rs` and the lexer.
//! 3. Write the rule as a method named after it, quoting the rule.
//! 4. If it starts with a token of its own, add a row to the table above
//!    that leads to it; an operator is a row in `ops` and needs no method.
//! 5. Report children in `visit::for_each_child`, then follow the
//!    compile errors through name resolution and type checking.
//!
//! # How to add a parse diagnostic
//!
//! Add a variant with its message to `ParseErrorKind` and report it with
//! `Parser::error` at the offending span. `DiagnosticKind::Parse` carries it
//! to the driver unchanged.

mod asm;
mod blocks;
mod control;
mod dispatch;
mod exprs;
mod format;
mod items;
mod ops;
mod origins;
mod patterns;
mod primary;

use crate::fx::HashMap;

use thiserror::Error;

use super::{
    ast::*,
    lexer::{LexOutput, LitValue},
    span::Span,
    symbol::{Interner, Symbol},
    token::{Token, TokenKind},
};
use crate::tt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ParseErrorKind {
    #[error("expected {expected}, found {found}")]
    Expected { expected: &'static str, found: TokenKind },
    #[error("invalid tuple field index")]
    InvalidFieldIndex,
    #[error("comparison operators cannot be chained; use parentheses")]
    ChainedComparison,
    #[error("an inclusive range must have an end")]
    InclusiveRangeWithoutEnd,
    #[error("a count range {0} must have a start")]
    CountWithoutStart(TokenKind),
    #[error("`()` is not a value; the void value is `{{}}`")]
    UnitValue,
    #[error("`_` is only a pattern, not an expression")]
    UnderscoreExpr,
    #[error("return types are written `: R`, not `-> R`")]
    ArrowReturnType,
    #[error("what follows a number directly must name a number type that fits it, as in `5u8` and `2.0f32`")]
    NumberSuffix,
    #[error("`**` only repeats an element, as in `[e ** N]`; to multiply by what `b` points at, write `a * (*b)`")]
    RepeatOutsideArray,
    #[error("there is no `enum`; write `union`, whose variants may all be without a payload")]
    NoEnum,
    #[error("only a variant of a named union with a tag has a value")]
    VariantValue,
    #[error("a variant with a payload has no value of its own")]
    PayloadVariantValue,
    #[error("a variant is visible wherever its union is, so it takes no `pub`")]
    VariantVisibility,
    #[error("`...` comes last: it stands for every field not named")]
    DefaultNotLast,
    #[error("a `comptime` pattern is the whole pattern of a match arm, or names the variant of a union there")]
    ComptimePattern,
    #[error("a trait has at most one `derive` block")]
    SecondDerive,
    #[error("the qualifiers of a function are written once each, in the order `unsafe notrap extern`")]
    QualifierOrder,
    #[error("`notrap` and `extern` qualify only functions")]
    FnQualifier,
    #[error("a raw union has no tag, so it takes no tag type")]
    RawUnionTag,
    #[error("the value of a declaration with an `else` cannot end in `}}`; put it in parentheses")]
    DeclElseBrace,
    #[error("a leading `mut` already makes every binding of the pattern mutable")]
    MutTwice,
    #[error("a pattern of an array or slice holds at most one `..`")]
    SecondRest,
    #[error("there is no postfix `?`; propagate with `try e`")]
    PostfixQuestion,
    #[error("only `while`, `for` and `loop` take labels")]
    LabelNotOnLoop,
    #[error("there is no `++=`; write `a = a ++ b`")]
    ConcatAssign,
    #[error("a counted range is not a pattern; write `lo..hi` or `lo..=hi`")]
    CountedRangePattern,
    #[error("there is no prefix `!`; logic is written `not`")]
    BangNot,
    #[error("there is no {symbol} operator; logic is written {word}")]
    SymbolLogic { symbol: TokenKind, word: TokenKind },
    #[error("a doc comment must come before an item, field or variant")]
    MisplacedDocComment,
    #[error("a declaration is a statement; module-level data is a `const` or a `static`")]
    DeclAtModuleLevel,
    #[error("module attributes `#![...]` come before every item of the module")]
    MisplacedModuleAttrs,
    #[error("a struct cannot mix named and positional fields")]
    MixedFields,
    #[error("union fields must be named")]
    UnnamedUnionField,
    #[error("a field needs a name, and `_` is not one")]
    UnderscoreField,
    #[error("{what} carry no user attributes")]
    UserAttrsHere { what: &'static str },
    #[error("a closure with a return type needs a block body")]
    ClosureReturnNeedsBlock,
    #[error("a comptime parameter cannot contain a `mut` binding")]
    ComptimeMutParam,
    #[error("function parameters need a type")]
    MissingParamType,
    #[error("only a trait's constant may leave out its value")]
    ConstWithoutValue,
    #[error("a constant with parameters needs a type and a value")]
    ParamConstIncomplete,
    #[error("only a module-level constant takes parameters other than origins")]
    ParamConstMember,
    #[error("unknown instruction set; it is one of `x86_64`, `aarch64`, `arm`, `riscv32`, and `riscv64`")]
    UnknownIsa,
    #[error(
        "`mod name;` is not needed: a module's file is found by its path, as `name.hxl` in the directory named after this module's file"
    )]
    ModWithoutBody,
    #[error("unmatched `}}` in a format string; write `}}}}` for a brace")]
    UnmatchedFormatBrace,
    #[error("this `{{` in a format string is never closed; write `{{{{` for a brace")]
    UnclosedFormatPiece,
    #[error("a `{{}}` in a format string cannot hold `\"` or `\\`; compute the value in a variable first")]
    QuoteInFormatPiece,
    #[error("a `{{}}` in a format string needs an expression")]
    EmptyFormatPiece,
    #[error(
        "invalid format spec; a spec is `[[fill]align][+][#][0][width][.precision][kind]`, where the kind is one of `?`, `x`, `X`, `b`, `o`, and `e`"
    )]
    InvalidFormatSpec,
    #[error("{0}")]
    InFormatPiece(crate::lexer::LexErrorKind),
    /// A state the parser believes cannot happen (see `diagnostics`).
    #[error("internal compiler error: {what}")]
    Internal { what: &'static str },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("{kind}")]
pub struct ParseError {
    pub kind: ParseErrorKind,
    pub span: Span,
}

#[derive(Debug, Default)]
pub struct ParseOutput {
    pub ast: Ast,
    pub errors: Vec<ParseError>,
}

/// Parses one file. `lexed` must come from `lexer::tokenize(src)`; lexer
/// errors are not repeated here, and `Error` tokens parse as error nodes.
pub fn parse(src: &str, lexed: LexOutput, interner: &mut Interner) -> ParseOutput {
    let mut parser = Parser::new(src, &lexed.tokens, lexed.literals, interner);
    parser.ast.attrs = parser.inner_attrs();
    parser.ast.root = parser.items(false);
    parser.report_unused_docs();
    ParseOutput { ast: parser.ast, errors: parser.errors }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Restrictions {
    /// `Name {` does not start a struct literal, and `{` does not start a
    /// range end, so the brace opens the body of `if`, `while`, `for`, `match`,
    /// `impl`, or a function.
    no_struct: bool,
    /// `>`, `>=`, `>>` and `>>=` are not operators, so they can close `<...>`.
    no_gt: bool,
}

impl Restrictions {
    const NONE: Self = Self { no_struct: false, no_gt: false };
    const NO_STRUCT: Self = Self { no_struct: true, no_gt: false };
    const NO_GT: Self = Self { no_struct: false, no_gt: true };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ItemContext {
    Module,
    Block,
    Trait,
    Impl,
}

#[derive(Debug)]
struct DocGroup {
    spans: Vec<Span>,
    used: bool,
}

#[derive(Clone, Copy)]
struct Snapshot {
    pos: usize,
    last_end: u32,
    errors: usize,
    ast: AstMark,
    splits: usize,
    docs: usize,
    attempts: usize,
}

struct Parser<'a> {
    src: &'a str,
    /// The lexer's tokens without doc comments, ending in exactly one `Eof`.
    tokens: Vec<Token>,
    /// The value of each literal token, by the offset it starts at.
    literals: HashMap<u32, LitValue>,
    docs: Vec<DocGroup>,
    /// Maps a token index to the doc group directly before it.
    doc_at: HashMap<usize, usize>,
    /// Doc groups marked used, in order, so a rewind can unmark them.
    doc_log: Vec<usize>,
    pos: usize,
    /// End offset of the last consumed token, or of the consumed half of a split token.
    last_end: u32,
    ast: Ast,
    errors: Vec<ParseError>,
    /// Every error reported, including ones suppressed as duplicates, so a
    /// speculative parse can tell whether it failed.
    attempts: usize,
    interner: &'a mut Interner,
    /// Tokens replaced by `>`-splitting, so a rewind can restore them.
    split_log: Vec<(usize, Token)>,
    /// The name given to identifiers that failed to parse.
    missing: Symbol,
    /// Inside an `asm` block, where a field name may be a vector arrangement
    /// such as `4s`.
    in_asm: bool,
    /// The pattern about to be read is a whole match arm's, where `comptime`
    /// may stand.
    arm_pattern: bool,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, raw: &[Token], literals: HashMap<u32, LitValue>, interner: &'a mut Interner) -> Self {
        let mut tokens = Vec::with_capacity(raw.len() + 1);
        let mut docs = Vec::new();
        let mut doc_at = HashMap::default();
        let mut pending: Vec<Span> = Vec::new();
        for token in raw {
            if token.kind == tt![doc_comment] {
                pending.push(token.span);
                continue;
            }
            if !pending.is_empty() {
                doc_at.insert(tokens.len(), docs.len());
                docs.push(DocGroup { spans: std::mem::take(&mut pending), used: false });
            }
            if token.kind == tt![eof] {
                break;
            }
            tokens.push(*token);
        }
        let end = src.len() as u32;
        tokens.push(Token { kind: tt![eof], span: Span::new(end, end) });
        let missing = interner.intern("");
        Self {
            src,
            tokens,
            literals,
            docs,
            doc_at,
            doc_log: Vec::new(),
            pos: 0,
            last_end: 0,
            ast: Ast::default(),
            errors: Vec::new(),
            attempts: 0,
            interner,
            split_log: Vec::new(),
            missing,
            in_asm: false,
            arm_pattern: false,
        }
    }

    fn token(&self) -> Token {
        self.tokens[self.pos]
    }

    fn peek(&self) -> TokenKind {
        self.tokens[self.pos].kind
    }

    /// The kind of the token `n` after the cursor, or `Eof` past the end.
    fn nth(&self, n: usize) -> TokenKind {
        let last = self.tokens.len() - 1;
        self.tokens[(self.pos + n).min(last)].kind
    }

    /// Where the bracket `n` tokens after the cursor is closed: how far after
    /// the cursor the token past its match is. `None` when it never is.
    fn past_group(&self, mut n: usize) -> Option<usize> {
        let mut depth: u32 = 0;
        loop {
            match self.nth(n) {
                tt!['('] | tt!['['] | tt!['{'] => depth += 1,
                tt![')'] | tt![']'] | tt!['}'] => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return Some(n + 1);
                    }
                }
                tt![eof] => return None,
                _ => {}
            }
            n += 1;
        }
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.peek() == kind
    }

    fn start(&self) -> u32 {
        self.token().span.start
    }

    fn span_from(&self, start: u32) -> Span {
        Span::new(start, self.last_end.max(start))
    }

    fn advance(&mut self) -> Token {
        let token = self.token();
        if token.kind != tt![eof] {
            self.pos += 1;
            self.last_end = token.span.end;
        }
        token
    }

    fn advance_if(&mut self, kind: TokenKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: TokenKind) -> bool {
        if self.advance_if(kind) {
            return true;
        }
        if self.at(tt![**]) {
            // Read past what it was meant to multiply by, so what encloses
            // the expression still closes.
            self.error_expected(kind.describe());
            self.advance();
            self.expr();
            return self.advance_if(kind);
        }
        self.error_expected(kind.describe());
        false
    }

    fn at_gt(&self) -> bool {
        matches!(self.peek(), tt![>] | tt![>>] | tt![>=] | tt![>>=])
    }

    /// Consumes the first `&` of a `&&`, leaving the second as the current
    /// token.
    fn split_amp(&mut self) {
        let token = self.token();
        if let Some((first, rest)) = token.split_first_amp() {
            self.split_log.push((self.pos, token));
            self.tokens[self.pos] = rest;
            self.last_end = first.span.end;
        }
    }

    /// Consumes the first `*` of a `**`, leaving the second as the current
    /// token.
    fn split_star(&mut self) {
        let token = self.token();
        if let Some((first, rest)) = token.split_first_star() {
            self.split_log.push((self.pos, token));
            self.tokens[self.pos] = rest;
            self.last_end = first.span.end;
        }
    }

    /// Whether the cursor is at the logic word `word`, consuming it. The
    /// symbol other languages use for it, `symbol`, is reported and read as
    /// the word, so the rest still checks.
    fn advance_logic(&mut self, word: TokenKind, symbol: TokenKind) -> bool {
        if self.advance_if(word) {
            return true;
        }
        if !self.at(symbol) {
            return false;
        }
        let span = self.token().span;
        self.error(ParseErrorKind::SymbolLogic { symbol, word }, span);
        self.advance();
        true
    }

    /// Consumes one `>`, splitting it off `>>`, `>=` or `>>=` if needed.
    fn advance_gt(&mut self) -> bool {
        if self.advance_if(tt![>]) {
            return true;
        }
        let token = self.token();
        match token.split_first_gt() {
            Some((first, rest)) => {
                self.split_log.push((self.pos, token));
                self.tokens[self.pos] = rest;
                self.last_end = first.span.end;
                true
            }
            None => false,
        }
    }

    fn text(&self, span: Span) -> &'a str {
        &self.src[span.range()]
    }

    // ---------------------------------------------------------------------
    // Diagnostics, docs and backtracking

    fn error(&mut self, kind: ParseErrorKind, span: Span) {
        self.attempts += 1;
        if self.errors.last().is_some_and(|last| last.span.start == span.start) {
            return;
        }
        self.errors.push(ParseError { kind, span });
    }

    fn error_expected(&mut self, expected: &'static str) {
        let token = self.token();
        if token.kind == tt![error] {
            return;
        }
        if token.kind == tt![suffixed] {
            self.error(ParseErrorKind::NumberSuffix, token.span);
            return;
        }
        if token.kind == tt![**] {
            self.error(ParseErrorKind::RepeatOutsideArray, token.span);
            return;
        }
        self.error(ParseErrorKind::Expected { expected, found: token.kind }, token.span);
    }

    /// Pushes the doc comments directly before the current token onto the
    /// `Span` list being built.
    fn push_docs(&mut self) {
        let Some(&group) = self.doc_at.get(&self.pos) else {
            return;
        };
        if self.docs[group].used {
            return;
        }
        self.docs[group].used = true;
        self.doc_log.push(group);
        for &span in &self.docs[group].spans {
            self.ast.push(span);
        }
    }

    /// The doc comments directly before the current token.
    fn take_docs(&mut self) -> List<Span> {
        let at = self.ast.begin::<Span>();
        self.push_docs();
        self.ast.finish(at)
    }

    fn report_unused_docs(&mut self) {
        let unused: Vec<Span> = self
            .docs
            .iter()
            .filter(|group| !group.used)
            .map(|group| group.spans[0].to(group.spans[group.spans.len() - 1]))
            .collect();
        for span in unused {
            self.errors
                .push(ParseError { kind: ParseErrorKind::MisplacedDocComment, span });
        }
        self.errors.sort_by_key(|error| error.span.start);
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            pos: self.pos,
            last_end: self.last_end,
            errors: self.errors.len(),
            ast: self.ast.mark(),
            splits: self.split_log.len(),
            docs: self.doc_log.len(),
            attempts: self.attempts,
        }
    }

    fn restore(&mut self, snap: Snapshot) {
        self.pos = snap.pos;
        self.last_end = snap.last_end;
        self.errors.truncate(snap.errors);
        self.ast.rewind(snap.ast);
        while self.split_log.len() > snap.splits {
            let (index, token) = self.split_log.pop().expect("length checked");
            self.tokens[index] = token;
        }
        while self.doc_log.len() > snap.docs {
            let group = self.doc_log.pop().expect("length checked");
            self.docs[group].used = false;
        }
    }

    // ---------------------------------------------------------------------
    // Node construction

    fn new_expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.ast.alloc_expr(Expr { kind, span })
    }

    fn error_expr(&mut self) -> ExprId {
        let at = self.start();
        self.new_expr(ExprKind::Error, Span::new(at, at))
    }

    fn new_pat(&mut self, kind: PatKind, span: Span) -> PatId {
        self.ast.alloc_pat(Pat { kind, span })
    }

    fn new_stmt(&mut self, kind: StmtKind, span: Span) -> StmtId {
        self.ast.alloc_stmt(Stmt { kind, span })
    }

    /// Consumes the token at the cursor and gives its text as a name.
    fn advance_name(&mut self) -> Ident {
        let span = self.advance().span;
        let text = self.text(span);
        Ident { name: self.interner.intern(text), span }
    }

    fn ident(&mut self) -> Ident {
        let token = self.token();
        if token.kind == tt![ident] {
            self.advance_name()
        } else {
            self.error_expected("identifier");
            Ident {
                name: self.missing,
                span: Span::new(token.span.start, token.span.start),
            }
        }
    }

    /// A path segment: an identifier, or `package` or `super`, which only
    /// paths hold. Those keywords become an `Ident` spelled as the keyword,
    /// which no identifier can be, so name resolution knows them by name.
    fn path_ident(&mut self) -> Ident {
        let token = self.token();
        if matches!(token.kind, tt![package] | tt![super]) {
            return self.advance_name();
        }
        self.ident()
    }

    /// `vis = 'pub' [ '(' ( 'super' | 'package' ) ')' ]`, or private when
    /// there is no `pub`.
    fn visibility(&mut self) -> Visibility {
        if !self.advance_if(tt![pub]) {
            return Visibility::Private;
        }
        if !(self.at(tt!['(']) && matches!(self.nth(1), tt![super] | tt![package])) {
            return Visibility::Pub;
        }
        self.advance();
        let vis = match self.advance().kind {
            tt![super] => Visibility::PubSuper,
            _ => Visibility::PubPackage,
        };
        self.expect(tt![')']);
        vis
    }

    /// Parses `item (, item)* ,?` up to and including `close`.
    fn comma_list<T: AstListed>(&mut self, close: TokenKind, item: impl FnMut(&mut Self) -> T) -> List<T> {
        let at = self.ast.begin::<T>();
        self.comma_items(close, item);
        self.ast.finish(at)
    }

    /// Parses `item (, item)* ,?` up to and including `close`, pushing each
    /// item onto the list of `T`s being built.
    fn comma_items<T: AstListed>(&mut self, close: TokenKind, mut item: impl FnMut(&mut Self) -> T) {
        while !self.at(close) && !self.at(tt![eof]) {
            let before = self.pos;
            let value = item(self);
            self.ast.push(value);
            if !self.advance_if(tt![,]) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        self.expect(close);
    }

    // ---------------------------------------------------------------------
    // Recovery

    /// Whether the cursor is at a token that starts an item.
    fn at_item_keyword(&self) -> bool {
        let token = self.peek();
        dispatch::rule(&items::ITEMS, token).is_some() || matches!(token, tt![pub] | tt![#])
    }

    /// Skips the offending token, then to the next likely item start, past a
    /// `;`, or to an unmatched `}`.
    fn recover_item(&mut self) {
        let mut depth: u32 = 0;
        match self.peek() {
            tt![eof] | tt!['}'] => return,
            tt![;] => {
                self.advance();
                return;
            }
            tt!['('] | tt!['['] | tt!['{'] => depth += 1,
            _ => {}
        }
        self.advance();
        loop {
            match self.peek() {
                tt![eof] => return,
                tt!['('] | tt!['['] | tt!['{'] => depth += 1,
                tt![')'] | tt![']'] => depth = depth.saturating_sub(1),
                tt!['}'] => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                    if depth == 0 {
                        self.advance();
                        return;
                    }
                }
                tt![;] if depth == 0 => {
                    self.advance();
                    return;
                }
                _ if (depth == 0) && self.at_item_keyword() => return,
                _ => {}
            }
            self.advance();
        }
    }

    /// Skips to the end of the current statement: past a `;`, or to an unmatched `}`.
    fn recover_stmt(&mut self) {
        let mut depth: u32 = 0;
        loop {
            match self.peek() {
                tt![eof] => return,
                tt!['('] | tt!['['] | tt!['{'] => depth += 1,
                tt![')'] | tt![']'] => depth = depth.saturating_sub(1),
                tt!['}'] => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                }
                tt![;] if depth == 0 => {
                    self.advance();
                    return;
                }
                _ => {}
            }
            self.advance();
        }
    }
}

#[cfg(test)]
mod tests;
