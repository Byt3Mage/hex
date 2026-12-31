//! Recursive-descent parser from the lexer's tokens to the flat `Ast` of one
//! file. Every node is stored in an `Ast` arena and is referred to by id. Parsing
//! never stops at an error, which is recorded and replaced by an `Error` node
//! so later passes see a complete tree.
//!
//! This module holds the parser state, token access, diagnostics,
//! speculation (snapshots and rewinds), and error recovery. The grammar is
//! split by concern: `items`, `blocks`, `patterns`, `exprs` (operators),
//! `primary` (postfix and atoms), `control` (control flow and closures),
//! `quote` (the code of macros), `groups` (what holds such code together), and
//! `asm`.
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
mod groups;
mod items;
mod ops;
mod patterns;
mod primary;
mod quote;

use thiserror::Error;

use super::{
    ast::*,
    lexer::{DocComment, LexOutput, Literal},
    span::Span,
    symbol::{Interner, Symbol},
    token::{Token, TokenKind},
};
use crate::tt;

pub use groups::{Group, Holds};
pub use quote::CORE;

use groups::Groups;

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
    #[error("this range has every value, so it needs a start or an end here")]
    RangeWithoutBounds,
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
    #[error("the qualifiers of a function are written once each, in the order `unsafe extern`")]
    QualifierOrder,
    #[error("`extern` qualifies only functions")]
    FnQualifier,
    #[error("`_` comes last: it stands for every value not listed")]
    OpenNotLast,
    #[error("`_` opens only a named union with a tag and no payloads to values not listed")]
    OpenUnion,
    #[error("a field list goes after the reference type of a function's parameter, as in `w: &mut World::{{players}}`")]
    FieldListHere,
    #[error("only a function declared in an `extern` block takes `...`")]
    VariadicHere,
    #[error("what an `extern` block declares is defined elsewhere, so it has no {what} here")]
    ForeignDefined { what: &'static str },
    #[error("a static needs a value")]
    StaticWithoutValue,
    #[error("a raw union has no tag, so it takes no tag type")]
    RawUnionTag,
    #[error("the value of a declaration with an `else` cannot end in `}}`; put it in parentheses")]
    DeclElseBrace,
    #[error("a leading `mut` already makes every binding of the pattern mutable")]
    MutTwice,
    #[error("a pattern of an array or slice holds at most one `..`")]
    SecondRest,
    #[error("there is no `?` after an expression; `try e` returns a failure, and `T!E` is a result type")]
    PostfixQuestion,
    #[error(
        "there is no `!` after a value; write `x catch @panic(\"why\")`, or test for it with a pattern, as in `if v! := x`"
    )]
    PostfixBang,
    #[error("a result type does not chain; use parentheses")]
    ChainedResult,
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
    #[error("only a named type has a `comptime` block; the function that gives this type can check the same")]
    BlockInAnonymous,
    #[error("a `comptime` block declares nothing, so it has no attributes and no `pub`")]
    BlockMarks,
    #[error("a field needs a name, and `_` is not one")]
    UnderscoreField,
    #[error("{what} carry no user attributes")]
    UserAttrsHere { what: &'static str },
    #[error("a closure with a return type needs a block body")]
    ClosureReturnNeedsBlock,
    #[error("a comptime parameter cannot contain a `mut` binding")]
    ComptimeMutParam,
    #[error("what `comptime` declares never changes; declare the name again to give it another value")]
    ComptimeMutDecl,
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
    #[error("this bracket is never closed")]
    NeverClosed,
    #[error("`$` is only allowed in a `quote`, where it puts in something that the macro has")]
    InsertOutsideQuote,
    #[error("expected a name, `(`, `for`, or `if` after `$`")]
    ExpectedInsert,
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
    parse_grouped(src, lexed, Vec::new(), interner)
}

/// `parse`, for tokens that `groups` hold together.
pub fn parse_grouped(src: &str, lexed: LexOutput, groups: Vec<Group>, interner: &mut Interner) -> ParseOutput {
    let mut parser = Parser::new(src, lexed, groups, interner);
    parser.ast.attrs = parser.inner_attrs();
    parser.ast.root = parser.items(false);
    parser.report_unused_docs();
    ParseOutput { ast: parser.ast, errors: parser.errors }
}

/// What a macro may read of the tokens that it is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// The longest expression, or type
    Expr,
    Path,
    Pattern,
    /// A declaration, with what stands above it
    Item,
}

/// The `part` that the token of `lexed` numbered `from` starts. Gives the number of the token
/// after it, and the tree, whose `root` is the declaration when that is what was asked for.
pub fn parse_part(
    src: &str,
    lexed: &mut LexOutput,
    groups: Vec<Group>,
    from: usize,
    part: Part,
    interner: &mut Interner,
) -> Result<(usize, Ast), ParseError> {
    let mut parser = Parser::new(src, std::mem::take(lexed), groups, interner);
    parser.pos = from;
    match part {
        Part::Expr => _ = parser.expr(),
        Part::Path => _ = parser.path(),
        Part::Pattern => _ = parser.pattern(),
        Part::Item => {
            let at = parser.ast.begin::<ItemId>();
            if let Some(item) = parser.item(ItemContext::Module) {
                parser.ast.push(item);
            }
            parser.ast.root = parser.ast.finish(at);
        }
    }
    while let Some((index, token)) = parser.split_log.pop() {
        parser.tokens[index] = token;
    }
    lexed.tokens = parser.tokens;
    lexed.docs = parser.docs;
    lexed.literals = parser.literals;
    match parser.errors.first() {
        Some(&error) => Err(error),
        None => Ok((parser.pos, parser.ast)),
    }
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
    /// The braces of `extern "C" { ... }`.
    Foreign,
}

#[derive(Clone, Copy)]
struct Snapshot {
    pos: usize,
    last_end: u32,
    errors: usize,
    ast: AstMark,
    splits: usize,
    documented: usize,
    attempts: usize,
}

struct Parser<'a> {
    src: &'a str,
    /// The lexer's tokens, ending in exactly one `Eof`.
    tokens: Vec<Token>,
    /// The values of the literal tokens, by where each starts.
    literals: Vec<Literal>,
    docs: Vec<DocComment>,
    /// The tokens whose doc comments something took, in ascending order.
    documented: Vec<u32>,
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
    /// The brace that opens the innermost `quote` that the cursor is in what puts in.
    in_quote: Option<Span>,
    groups: Groups,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, lexed: LexOutput, groups: Vec<Group>, interner: &'a mut Interner) -> Self {
        let missing = interner.intern("");
        Self {
            src,
            tokens: lexed.tokens,
            literals: lexed.literals,
            docs: lexed.docs,
            documented: Vec::new(),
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
            in_quote: None,
            groups: Groups::new(groups),
        }
    }

    /// The token at the cursor. What a group holds ends as a file does.
    #[inline]
    fn token(&self) -> Token {
        let token = self.tokens[self.pos];
        if self.pos == self.groups.limit() {
            let at = token.span.start;
            return Token { kind: tt![eof], span: Span::new(at, at) };
        }
        token
    }

    #[inline]
    fn peek(&self) -> TokenKind {
        if self.pos == self.groups.limit() { tt![eof] } else { self.tokens[self.pos].kind }
    }

    /// The kind of the token `n` after the cursor, or `Eof` past the end.
    fn nth(&self, n: usize) -> TokenKind {
        let (at, last) = (self.pos + n, self.tokens.len() - 1);
        if at >= self.groups.limit() { tt![eof] } else { self.tokens[at.min(last)].kind }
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
        if self.at_field_list() {
            self.error(ParseErrorKind::FieldListHere, self.token().span);
            self.field_list();
            return self.advance_if(kind);
        }
        self.error_expected(kind.describe());
        false
    }

    fn at_gt(&self) -> bool {
        matches!(self.peek(), tt![>] | tt![>>] | tt![>=] | tt![>>=])
    }

    /// Consumes the first character of a token that is several (`Token::split`),
    /// and leaves the rest as the current token.
    fn advance_split(&mut self, first: TokenKind) -> bool {
        let token = self.token();
        let Some((first, rest)) = token.split(first) else {
            return false;
        };
        self.split_log.push((self.pos, token));
        self.tokens[self.pos] = rest;
        self.last_end = first.span.end;
        true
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
        self.advance_if(tt![>]) || self.advance_split(tt![>])
    }

    /// Whether a field list `::{` comes next.
    fn at_field_list(&self) -> bool {
        self.at(tt![::]) && (self.nth(1) == tt!['{'])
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
    /// `Span` list being built, unless they were taken before.
    fn push_docs(&mut self) {
        let token = self.pos as u32;
        let first = self.docs.partition_point(|doc| doc.token < token);
        let has_docs = self.docs.get(first).is_some_and(|doc| doc.token == token);
        if !has_docs || (self.documented.last() == Some(&token)) {
            return;
        }
        self.documented.push(token);
        for doc in self.docs[first..].iter().take_while(|doc| doc.token == token) {
            self.ast.push(doc.span);
        }
    }

    /// The doc comments directly before the current token.
    fn take_docs(&mut self) -> List<Span> {
        let at = self.ast.begin::<Span>();
        self.push_docs();
        self.ast.finish(at)
    }

    /// Reports the doc comments nothing took, each run of them once.
    fn report_unused_docs(&mut self) {
        for docs in self.docs.chunk_by(|a, b| a.token == b.token) {
            if self.documented.binary_search(&docs[0].token).is_err() {
                let span = docs[0].span.to(docs[docs.len() - 1].span);
                let kind = ParseErrorKind::MisplacedDocComment;
                self.errors.push(ParseError { kind, span });
            }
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
            documented: self.documented.len(),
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
        self.documented.truncate(snap.documented);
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
