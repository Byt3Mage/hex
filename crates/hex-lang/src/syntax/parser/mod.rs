//! Recursive-descent parser from the lexer's tokens to the flat `Ast` of one
//! file. Every node is stored in an `Ast` arena and is referred to by id. Parsing
//! never stops at an error, which is recorded and replaced by an `Error` node
//! so later passes see a complete tree.
//!
//! This module holds the parser state, token access, diagnostics,
//! speculation (snapshots and rewinds) and error recovery. The grammar is
//! split by concern: `items`, `blocks`, `patterns`, `exprs` (operators),
//! `primary` (postfix and atoms) and `control` (control flow and closures),
//! with operator tables in `ops`.
//!
//! # How to add a parse diagnostic
//!
//! Add a variant with its message to `ParseErrorKind` and report it with
//! `Parser::error` at the offending span. `DiagnosticKind::Parse` carries it
//! to the driver unchanged.

mod blocks;
mod control;
mod exprs;
mod items;
mod ops;
mod patterns;
mod primary;

use std::collections::HashMap;

use thiserror::Error;

use super::{
    ast::*,
    span::Span,
    symbol::{Interner, Symbol},
    token::{Token, TokenKind},
};
use crate::tt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ParseErrorKind {
    #[error("expected {expected}, found {found}")]
    Expected { expected: &'static str, found: TokenKind },
    #[error("integer literal is too large")]
    IntTooLarge,
    #[error("invalid tuple field index")]
    InvalidFieldIndex,
    #[error("comparison operators cannot be chained; use parentheses")]
    ChainedComparison,
    #[error("an inclusive range must have an end")]
    InclusiveRangeWithoutEnd,
    #[error("`()` is not a value; the void value is `{{}}`")]
    UnitValue,
    #[error("`_` is only a pattern, not an expression")]
    UnderscoreExpr,
    #[error("return types are written `: R`, not `-> R`")]
    ArrowReturnType,
    #[error("a doc comment must come before an item, field or variant")]
    MisplacedDocComment,
    #[error("`let` and `var` are statements; module-level data uses `const`, and there are no mutable globals")]
    LocalAtModuleLevel,
    #[error("a struct cannot mix named and positional fields")]
    MixedFields,
    #[error("union fields must be named")]
    UnnamedUnionField,
    #[error("a closure with a return type needs a block body")]
    ClosureReturnNeedsBlock,
    #[error("a comptime parameter cannot contain a `var` binding")]
    ComptimeVarParam,
    #[error("function parameters need a type")]
    MissingParamType,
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

/// Parses one file. `tokens` must come from `lexer::tokenize(src)`; lexer
/// errors are not repeated here, and `Error` tokens parse as error nodes.
pub fn parse(src: &str, tokens: &[Token], interner: &mut Interner) -> ParseOutput {
    let mut parser = Parser::new(src, tokens, interner);
    let root = parser.parse_module_items(false);
    parser.ast.root = root;
    parser.report_unused_docs();
    ParseOutput { ast: parser.ast, errors: parser.errors }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Restrictions {
    /// `Name {` does not start a struct literal, and `{` does not start a
    /// range end, so the brace opens the body of `if`, `while`, `for`, `match`,
    /// `impl` or a function.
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
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, raw: &[Token], interner: &'a mut Interner) -> Self {
        let mut tokens = Vec::with_capacity(raw.len() + 1);
        let mut docs = Vec::new();
        let mut doc_at = HashMap::new();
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
        }
    }

    fn token(&self) -> Token {
        self.tokens[self.pos]
    }

    fn peek(&self) -> TokenKind {
        self.tokens[self.pos].kind
    }

    fn nth(&self, n: usize) -> TokenKind {
        let last = self.tokens.len() - 1;
        self.tokens[(self.pos + n).min(last)].kind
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
        self.error_expected(kind.describe());
        false
    }

    fn at_gt(&self) -> bool {
        matches!(self.peek(), tt![>] | tt![>>] | tt![>=] | tt![>>=])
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
        self.error(ParseErrorKind::Expected { expected, found: token.kind }, token.span);
    }

    /// Takes the doc comments directly before the current token.
    fn take_docs(&mut self) -> Vec<Span> {
        let Some(&group) = self.doc_at.get(&self.pos) else {
            return Vec::new();
        };
        if self.docs[group].used {
            return Vec::new();
        }
        self.docs[group].used = true;
        self.doc_log.push(group);
        self.docs[group].spans.clone()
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

    fn expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.ast.alloc_expr(Expr { kind, span })
    }

    fn error_expr(&mut self) -> ExprId {
        let at = self.start();
        self.expr(ExprKind::Error, Span::new(at, at))
    }

    fn pat(&mut self, kind: PatKind, span: Span) -> PatId {
        self.ast.alloc_pat(Pat { kind, span })
    }

    fn stmt(&mut self, kind: StmtKind, span: Span) -> StmtId {
        self.ast.alloc_stmt(Stmt { kind, span })
    }

    fn ident(&mut self) -> Ident {
        let token = self.token();
        if token.kind == tt![ident] {
            self.advance();
            let text = self.text(token.span);
            let name = self.interner.intern(text);
            Ident { name, span: token.span }
        } else {
            self.error_expected("identifier");
            Ident {
                name: self.missing,
                span: Span::new(token.span.start, token.span.start),
            }
        }
    }

    /// Parses `item (, item)* ,?` up to and including `close`.
    fn comma_list<T>(&mut self, close: TokenKind, mut item: impl FnMut(&mut Self) -> T) -> Vec<T> {
        let mut items = Vec::new();
        while !self.at(close) && !self.at(tt![eof]) {
            let before = self.pos;
            items.push(item(self));
            if !self.advance_if(tt![,]) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        self.expect(close);
        items
    }

    // ---------------------------------------------------------------------
    // Recovery

    fn at_item_keyword(&self) -> bool {
        matches!(
            self.peek(),
            tt![fn]
                | tt![struct]
                | tt![union]
                | tt![enum]
                | tt![trait]
                | tt![impl]
                | tt![const]
                | tt![use]
                | tt![mod]
                | tt![pub]
                | tt![#]
                | tt![var]
                | tt![let]
        )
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
