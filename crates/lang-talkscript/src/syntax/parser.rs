use std::collections::HashMap;

use thiserror::Error;

use crate::syntax::{
    ast::*,
    span::Span,
    symbol::Interner,
    token::{Token, TokenKind},
};
use crate::tt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ParseErrorKind {
    #[error("expected {expected}, found {found}")]
    Expected { expected: &'static str, found: TokenKind },
    #[error("integer literal is too large")]
    IntTooLarge,
    #[error("invalid float literal")]
    InvalidFloat,
    #[error("invalid field index")]
    InvalidFieldIndex,
    #[error("comparison operators cannot be chained; use parentheses")]
    ChainedComparison,
    #[error("an inclusive range must have an end")]
    InclusiveRangeWithoutEnd,
    #[error("`self` must be the first parameter")]
    SelfNotFirst,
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

/// Parses one file. `tokens` must come from `lexer::tokenize(src)`.
pub fn parse(src: &str, tokens: &[Token], interner: &mut Interner) -> ParseOutput {
    let mut parser = Parser::new(src, tokens, interner);
    parser.parse_source();
    ParseOutput { ast: parser.ast, errors: parser.errors }
}

#[derive(Clone, Copy, Debug, Default)]
struct Restrictions {
    /// `Name {` does not start a struct literal.
    no_struct_lit: bool,
    /// `>`, `>=`, `>>`, `>>=` are not operators; they close an angle list.
    no_gt: bool,
}

impl Restrictions {
    const NONE: Self = Self { no_struct_lit: false, no_gt: false };
    const NO_STRUCT: Self = Self { no_struct_lit: true, no_gt: false };
    const NO_GT: Self = Self { no_struct_lit: false, no_gt: true };
}

#[derive(Clone, Copy)]
struct Snapshot {
    pos: usize,
    last_end: u32,
    errors: usize,
    exprs: usize,
    pats: usize,
    stmts: usize,
    items: usize,
    splits: usize,
}

#[derive(Clone, Copy)]
enum Comparison {
    Bin(BinOp),
    Is,
}

/// Highest binary precedence level handled by `parse_bin`; see `bin_op`.
const LAST_BIN_LEVEL: u8 = 5;

struct Parser<'a> {
    src: &'a str,
    tokens: Vec<Token>,
    /// Doc comment spans keyed by the index of the token they precede.
    docs: HashMap<usize, Vec<Span>>,
    pos: usize,
    /// End offset of the last consumed token, or of the consumed half of a split token.
    last_end: u32,
    ast: Ast,
    errors: Vec<ParseError>,
    interner: &'a mut Interner,
    /// Original tokens replaced by `>`-splitting, for undoing on backtrack.
    split_log: Vec<(usize, Token)>,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, raw: &[Token], interner: &'a mut Interner) -> Self {
        let mut tokens = Vec::with_capacity(raw.len() + 1);
        let mut docs = HashMap::new();
        let mut pending: Vec<Span> = Vec::new();
        for token in raw {
            if token.kind == tt![doc_comment] {
                pending.push(token.span);
                continue;
            }
            if !pending.is_empty() {
                docs.insert(tokens.len(), std::mem::take(&mut pending));
            }
            tokens.push(*token);
        }
        if tokens.last().map(|token| token.kind) != Some(tt![eof]) {
            let end = src.len() as u32;
            tokens.push(Token { kind: tt![eof], span: Span::new(end, end) });
        }
        Self {
            src,
            tokens,
            docs,
            pos: 0,
            last_end: 0,
            ast: Ast::default(),
            errors: Vec::new(),
            interner,
            split_log: Vec::new(),
        }
    }

    // -----------------------------------------------------------------------
    // Token cursor
    // -----------------------------------------------------------------------

    fn peek(&self) -> Token {
        self.tokens[self.pos]
    }

    fn kind(&self) -> TokenKind {
        self.tokens[self.pos].kind
    }

    fn nth(&self, n: usize) -> TokenKind {
        self.tokens.get(self.pos + n).map_or(tt![eof], |token| token.kind)
    }

    fn matches(&self, kind: TokenKind) -> bool {
        self.kind() == kind
    }

    fn start(&self) -> u32 {
        self.peek().span.start
    }

    fn advance(&mut self) -> Token {
        let token = self.peek();
        if token.kind != tt![eof] {
            self.pos += 1;
            self.last_end = token.span.end;
        }
        token
    }

    fn consume(&mut self, kind: TokenKind) -> bool {
        if self.matches(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    /// Consumes a `>`, splitting it off `>>`, `>=`, or `>>=` if necessary.
    fn consume_gt(&mut self) -> bool {
        if self.consume(tt![>]) {
            return true;
        }
        let token = self.peek();
        let Some((first, rest)) = token.split_first_gt() else {
            return false;
        };
        self.split_log.push((self.pos, token));
        self.tokens[self.pos] = rest;
        self.last_end = first.span.end;
        true
    }

    fn span_from(&self, start: u32) -> Span {
        Span::new(start, self.last_end.max(start))
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            pos: self.pos,
            last_end: self.last_end,
            errors: self.errors.len(),
            exprs: self.ast.exprs.len(),
            pats: self.ast.pats.len(),
            stmts: self.ast.stmts.len(),
            items: self.ast.items.len(),
            splits: self.split_log.len(),
        }
    }

    fn restore(&mut self, snapshot: Snapshot) {
        while self.split_log.len() > snapshot.splits {
            if let Some((index, token)) = self.split_log.pop() {
                self.tokens[index] = token;
            }
        }
        self.pos = snapshot.pos;
        self.last_end = snapshot.last_end;
        self.errors.truncate(snapshot.errors);
        self.ast.exprs.truncate(snapshot.exprs);
        self.ast.pats.truncate(snapshot.pats);
        self.ast.stmts.truncate(snapshot.stmts);
        self.ast.items.truncate(snapshot.items);
    }

    fn error_at(&mut self, kind: ParseErrorKind, span: Span) {
        self.errors.push(ParseError { kind, span });
    }

    /// Reports that `what` was expected at the current token. Suppressed on
    /// lexer error tokens and when an error was already reported at this span.
    fn expected(&mut self, what: &'static str) {
        let token = self.peek();
        if token.kind == tt![error] {
            return;
        }
        if self.errors.last().is_some_and(|error| error.span == token.span) {
            return;
        }
        self.error_at(
            ParseErrorKind::Expected { expected: what, found: token.kind },
            token.span,
        );
    }

    fn expect(&mut self, kind: TokenKind, what: &'static str) -> Option<Token> {
        if self.matches(kind) {
            Some(self.advance())
        } else {
            self.expected(what);
            None
        }
    }

    fn make_ident(&mut self, token: Token) -> Ident {
        Ident {
            name: self.interner.intern(token.span.text(self.src)),
            span: token.span,
        }
    }

    fn ident(&mut self) -> Option<Ident> {
        if self.matches(tt![ident]) {
            let token = self.advance();
            Some(self.make_ident(token))
        } else {
            self.expected("identifier");
            None
        }
    }

    fn take_docs(&mut self) -> Vec<Span> {
        self.docs.remove(&self.pos).unwrap_or_default()
    }

    fn expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.ast.alloc_expr(Expr { kind, span })
    }

    fn pat(&mut self, kind: PatKind, span: Span) -> PatId {
        self.ast.alloc_pat(Pat { kind, span })
    }

    fn at_closer(&self) -> bool {
        matches!(self.kind(), tt![')'] | tt![']'] | tt!['}'] | tt![,] | tt![;] | tt![eof])
    }

    fn at_item_start(&self, in_assoc: bool) -> bool {
        match self.kind() {
            tt![pub] | tt![trait] | tt![impl] | tt![const] | tt![use] | tt![mod] => true,
            tt![fn] | tt![struct] | tt![union] => self.nth(1) == tt![ident],
            tt![enum] => matches!(self.nth(1), tt![ident] | tt!['(']),
            tt![type] => in_assoc,
            _ => false,
        }
    }

    fn at_block_like(&self) -> bool {
        match self.kind() {
            tt!['{'] | tt![if] | tt![match] | tt![while] | tt![for] | tt![loop] => true,
            tt![comptime] => matches!(self.nth(1), tt!['{'] | tt![if]),
            _ => false,
        }
    }

    fn can_start_expr(&self, r: Restrictions) -> bool {
        match self.kind() {
            tt![')'] | tt![']'] | tt!['}'] | tt![,] | tt![;] | tt![=>] | tt![=] | tt![eof] => false,
            tt!['{'] => !r.no_struct_lit,
            tt![>] | tt![>=] | tt![>>] | tt![>>=] => !r.no_gt,
            _ => true,
        }
    }

    fn recover_to_item(&mut self, start_pos: usize, in_assoc: bool) {
        if self.pos == start_pos {
            self.advance();
        }
        let mut depth: u32 = 0;
        loop {
            match self.kind() {
                tt![eof] => return,
                tt!['{'] => depth += 1,
                tt!['}'] => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                }
                _ if (depth == 0) && self.at_item_start(in_assoc) => return,
                _ => {}
            }
            self.advance();
        }
    }

    fn recover_stmt(&mut self, start_pos: usize) {
        if (self.pos == start_pos) && !matches!(self.kind(), tt!['}'] | tt![eof]) {
            self.advance();
        }
        let mut depth: u32 = 0;
        loop {
            match self.kind() {
                tt![eof] => return,
                tt![;] if depth == 0 => {
                    self.advance();
                    return;
                }
                tt!['}'] if depth == 0 => return,
                tt![let] if depth == 0 => return,
                tt!['{'] | tt!['('] | tt!['['] => depth += 1,
                tt!['}'] | tt![')'] | tt![']'] => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.advance();
        }
    }

    /// Skips a malformed list element, stopping before `,`, any closer, `;`,
    /// or an item keyword at nesting depth zero.
    fn skip_to_list_end(&mut self) {
        let mut depth: u32 = 0;
        loop {
            let kind = self.kind();
            if kind == tt![eof] {
                return;
            }
            if (depth == 0) && (self.at_closer() || self.at_item_start(false)) {
                return;
            }
            match kind {
                tt!['('] | tt!['['] | tt!['{'] => depth += 1,
                tt![')'] | tt![']'] | tt!['}'] => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.advance();
        }
    }

    /// Parses `item (, item)* ,? close` after the opening delimiter was consumed.
    fn parse_list<T>(
        &mut self,
        close: TokenKind,
        what: &'static str,
        mut item: impl FnMut(&mut Self) -> Option<T>,
    ) -> Vec<T> {
        let mut items = Vec::new();
        loop {
            if self.consume(close) {
                break;
            }
            if self.matches(tt![eof]) {
                self.expected(what);
                break;
            }
            match item(self) {
                Some(value) => items.push(value),
                None => self.skip_to_list_end(),
            }
            if self.consume(close) {
                break;
            }
            if !self.consume(tt![,]) {
                self.expected(what);
                self.skip_to_list_end();
                if !self.consume(tt![,]) {
                    self.consume(close);
                    break;
                }
            }
        }
        items
    }

    fn parse_source(&mut self) {
        while !self.matches(tt![eof]) {
            if self.matches(tt!['}']) {
                self.expected("item");
                self.advance();
                continue;
            }
            let item = self.parse_item(false);
            self.ast.root.push(item);
        }
    }

    fn parse_item(&mut self, in_assoc: bool) -> ItemId {
        let start_pos = self.pos;
        let docs = self.take_docs();
        let start = self.start();
        let vis = if self.consume(tt![pub]) { Visibility::Pub } else { Visibility::Private };
        let parsed = match self.kind() {
            tt![fn] => self.parse_fn().map(ItemKind::Fn),
            tt![struct] => self.parse_type_decl().map(ItemKind::Struct),
            tt![union] => self.parse_type_decl().map(ItemKind::Union),
            tt![enum] => self.parse_enum_decl().map(ItemKind::Enum),
            tt![trait] => self.parse_trait().map(ItemKind::Trait),
            tt![impl] => self.parse_impl().map(ItemKind::Impl),
            tt![const] => self.parse_const().map(ItemKind::Const),
            tt![use] => self.parse_use().map(ItemKind::Use),
            tt![mod] => self.parse_mod().map(ItemKind::Mod),
            tt![type] if in_assoc => self.parse_assoc_type().map(ItemKind::AssocType),
            _ => {
                self.expected("item");
                None
            }
        };
        let kind = match parsed {
            Some(kind) => kind,
            None => {
                self.recover_to_item(start_pos, in_assoc);
                ItemKind::Error
            }
        };
        self.ast
            .alloc_item(Item { kind, vis, docs, span: self.span_from(start) })
    }

    fn parse_item_list(&mut self, in_assoc: bool) -> Option<Vec<ItemId>> {
        self.expect(tt!['{'], "`{`")?;
        let mut items = Vec::new();
        loop {
            if self.consume(tt!['}']) {
                break;
            }
            if self.matches(tt![eof]) {
                self.expected("`}`");
                break;
            }
            items.push(self.parse_item(in_assoc));
        }
        Some(items)
    }

    fn parse_fn(&mut self) -> Option<FnDecl> {
        self.advance();
        let name = self.ident()?;
        let implicit_params = if self.matches(tt![<]) { self.parse_angle_params()? } else { Vec::new() };
        let params = self.parse_paren_params()?;
        let ret = if self.consume(tt![->]) { Some(self.parse_operand_with(Restrictions::NO_STRUCT)) } else { None };
        let where_clause = self.parse_where();
        let body = if self.matches(tt!['{']) {
            Some(self.parse_block())
        } else {
            self.expect(tt![;], "`;` or a function body")?;
            None
        };
        Some(FnDecl {
            name,
            implicit_params,
            params,
            ret,
            where_clause,
            body,
        })
    }

    fn parse_angle_params(&mut self) -> Option<Vec<Param>> {
        self.advance();
        let mut params = Vec::new();
        loop {
            if self.consume_gt() {
                break;
            }
            let start = self.start();
            let name = self.ident()?;
            let ty = if self.consume(tt![:]) { Some(self.parse_operand_with(Restrictions::NO_GT)) } else { None };
            params.push(Param {
                kind: ParamKind::Named { comptime: false, mutable: false, name, ty },
                span: self.span_from(start),
            });
            if self.consume_gt() {
                break;
            }
            if !self.consume(tt![,]) {
                self.expected("`,` or `>`");
                return None;
            }
        }
        Some(params)
    }

    fn parse_paren_params(&mut self) -> Option<Vec<Param>> {
        self.expect(tt!['('], "`(`")?;
        let mut index: usize = 0;
        let params = self.parse_list(tt![')'], "`,` or `)`", |p| {
            let first = index == 0;
            index += 1;
            p.parse_param(first)
        });
        Some(params)
    }

    fn parse_param(&mut self, first: bool) -> Option<Param> {
        let start = self.start();
        let self_kind = match (self.kind(), self.nth(1), self.nth(2)) {
            (tt![self], _, _) => {
                self.advance();
                Some(SelfKind::Value { mutable: false })
            }
            (tt![mut], tt![self], _) => {
                self.advance();
                self.advance();
                Some(SelfKind::Value { mutable: true })
            }
            (tt![&], tt![self], _) => {
                self.advance();
                self.advance();
                Some(SelfKind::Ref)
            }
            (tt![&], tt![mut], tt![self]) => {
                self.advance();
                self.advance();
                self.advance();
                Some(SelfKind::RefMut)
            }
            _ => None,
        };
        if let Some(kind) = self_kind {
            let span = self.span_from(start);
            if !first {
                self.error_at(ParseErrorKind::SelfNotFirst, span);
            }
            return Some(Param { kind: ParamKind::SelfParam(kind), span });
        }
        let comptime = self.consume(tt![comptime]);
        let mutable = self.consume(tt![mut]);
        let name = self.ident()?;
        self.expect(tt![:], "`:` and a parameter type")?;
        let ty = self.parse_operand_with(Restrictions::NONE);
        Some(Param {
            kind: ParamKind::Named { comptime, mutable, name, ty: Some(ty) },
            span: self.span_from(start),
        })
    }

    fn parse_where(&mut self) -> Vec<ExprId> {
        let mut predicates = Vec::new();
        if !self.consume(tt![where]) {
            return predicates;
        }
        loop {
            predicates.push(self.parse_operand_with(Restrictions::NO_STRUCT));
            if !self.consume(tt![,]) {
                break;
            }
            if matches!(self.kind(), tt!['{'] | tt![;]) {
                break;
            }
        }
        predicates
    }

    fn parse_type_decl(&mut self) -> Option<TypeDecl> {
        self.advance();
        let name = self.ident()?;
        let params = if self.matches(tt!['(']) { self.parse_paren_params()? } else { Vec::new() };
        let where_clause = self.parse_where();
        let fields = self.parse_field_decls()?;
        Some(TypeDecl { name, params, where_clause, fields })
    }

    fn parse_field_decls(&mut self) -> Option<Vec<FieldDecl>> {
        self.expect(tt!['{'], "`{`")?;
        Some(self.parse_list(tt!['}'], "`,` or `}`", |p| p.parse_field_decl()))
    }

    fn parse_field_decl(&mut self) -> Option<FieldDecl> {
        let docs = self.take_docs();
        let start = self.start();
        let vis = if self.consume(tt![pub]) { Visibility::Pub } else { Visibility::Private };
        let name = self.ident()?;
        let ty = if self.consume(tt![:]) { Some(self.parse_operand_with(Restrictions::NONE)) } else { None };
        Some(FieldDecl { docs, vis, name, ty, span: self.span_from(start) })
    }

    fn parse_enum_backing(&mut self) -> Option<Option<ExprId>> {
        if !self.consume(tt!['(']) {
            return Some(None);
        }
        let backing = self.parse_expr();
        self.expect(tt![')'], "`)`")?;
        Some(Some(backing))
    }

    fn parse_variants(&mut self) -> Option<Vec<EnumVariant>> {
        self.expect(tt!['{'], "`{`")?;
        Some(self.parse_list(tt!['}'], "`,` or `}`", |p| p.parse_variant()))
    }

    fn parse_variant(&mut self) -> Option<EnumVariant> {
        let docs = self.take_docs();
        let start = self.start();
        let name = self.ident()?;
        let value = if self.consume(tt![=]) { Some(self.parse_expr()) } else { None };
        Some(EnumVariant { docs, name, value, span: self.span_from(start) })
    }

    fn parse_enum_decl(&mut self) -> Option<EnumDecl> {
        self.advance();
        let backing = self.parse_enum_backing()?;
        let name = self.ident()?;
        let variants = self.parse_variants()?;
        Some(EnumDecl { name, backing, variants })
    }

    fn parse_trait(&mut self) -> Option<TraitDecl> {
        self.advance();
        let name = self.ident()?;
        let params = if self.matches(tt!['(']) { self.parse_paren_params()? } else { Vec::new() };
        let supertraits =
            if self.consume(tt![is]) { Some(self.parse_operand_with(Restrictions::NO_STRUCT)) } else { None };
        let where_clause = self.parse_where();
        let items = self.parse_item_list(true)?;
        Some(TraitDecl { name, params, supertraits, where_clause, items })
    }

    fn parse_impl(&mut self) -> Option<ImplDecl> {
        self.advance();
        let implicit_params = if self.matches(tt![<]) { self.parse_angle_params()? } else { Vec::new() };
        let first = self.parse_operand_with(Restrictions::NO_STRUCT);
        let (trait_ref, self_ty) = if self.consume(tt![for]) {
            (Some(first), self.parse_operand_with(Restrictions::NO_STRUCT))
        } else {
            (None, first)
        };
        let where_clause = self.parse_where();
        let items = self.parse_item_list(true)?;
        Some(ImplDecl {
            implicit_params,
            trait_ref,
            self_ty,
            where_clause,
            items,
        })
    }

    fn parse_assoc_type(&mut self) -> Option<AssocTypeDecl> {
        self.advance();
        let name = self.ident()?;
        let bound = if self.consume(tt![is]) { Some(self.parse_operand_with(Restrictions::NONE)) } else { None };
        let value = if self.consume(tt![=]) { Some(self.parse_operand_with(Restrictions::NONE)) } else { None };
        self.expect(tt![;], "`;`")?;
        Some(AssocTypeDecl { name, bound, value })
    }

    fn parse_const(&mut self) -> Option<ConstDecl> {
        self.advance();
        let name = self.ident()?;
        let ty = if self.consume(tt![:]) { Some(self.parse_operand_with(Restrictions::NONE)) } else { None };
        let value = if self.consume(tt![=]) { Some(self.parse_expr()) } else { None };
        self.expect(tt![;], "`;`")?;
        Some(ConstDecl { name, ty, value })
    }

    fn parse_use(&mut self) -> Option<UseDecl> {
        self.advance();
        let start = self.start();
        let first = self.ident()?;
        let mut path = self.expr(ExprKind::Name(first), first.span);
        while self.consume(tt![::]) {
            let name = self.ident()?;
            path = self.expr(ExprKind::Path { base: path, name }, self.span_from(start));
        }
        let alias = if self.consume(tt![as]) { Some(self.ident()?) } else { None };
        self.expect(tt![;], "`;`")?;
        Some(UseDecl { path, alias })
    }

    fn parse_mod(&mut self) -> Option<ModDecl> {
        self.advance();
        let name = self.ident()?;
        if self.consume(tt![;]) {
            return Some(ModDecl { name, items: None });
        }
        let items = self.parse_item_list(false)?;
        Some(ModDecl { name, items: Some(items) })
    }

    // -----------------------------------------------------------------------
    // Blocks and statements
    // -----------------------------------------------------------------------

    fn parse_block(&mut self) -> Block {
        let start = self.start();
        let mut stmts = Vec::new();
        let mut tail = None;
        if self.expect(tt!['{'], "`{`").is_none() {
            return Block { stmts, tail, span: self.span_from(start) };
        }
        loop {
            if self.consume(tt!['}']) {
                break;
            }
            if self.matches(tt![eof]) {
                self.expected("`}`");
                break;
            }
            if self.consume(tt![;]) {
                continue;
            }

            let stmt_pos = self.pos;
            let stmt_start = self.start();
            if self.matches(tt![let]) {
                stmts.push(self.parse_let());
                continue;
            }
            if self.at_item_start(false) {
                let item = self.parse_item(false);
                let span = self.span_from(stmt_start);
                stmts.push(self.ast.alloc_stmt(Stmt { kind: StmtKind::Item(item), span }));
                continue;
            }
            let block_like = self.at_block_like();
            let expr = if block_like { self.parse_primary(Restrictions::NONE) } else { self.parse_expr() };
            if self.matches(tt!['}']) {
                tail = Some(expr);
                continue;
            }
            let semi = self.consume(tt![;]);
            if !semi && !block_like {
                self.expected("`;` or `}`");
                self.recover_stmt(stmt_pos);
            }
            let span = self.span_from(stmt_start);
            stmts.push(self.ast.alloc_stmt(Stmt { kind: StmtKind::Expr { expr, semi }, span }));
        }
        Block { stmts, tail, span: self.span_from(start) }
    }

    fn parse_let(&mut self) -> StmtId {
        let start_pos = self.pos;
        let start = self.start();
        self.advance();
        let pat = self.parse_pattern();
        let ty = if self.consume(tt![:]) { Some(self.parse_operand_with(Restrictions::NONE)) } else { None };
        let value = if self.consume(tt![=]) { Some(self.parse_expr()) } else { None };
        if self.expect(tt![;], "`;`").is_none() {
            self.recover_stmt(start_pos);
        }
        let span = self.span_from(start);
        self.ast
            .alloc_stmt(Stmt { kind: StmtKind::Let { pat, ty, value }, span })
    }

    // -----------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------

    fn parse_expr(&mut self) -> ExprId {
        self.parse_expr_with(Restrictions::NONE)
    }

    fn parse_expr_with(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let target = self.parse_range(r);
        let Some(op) = assign_op(self.kind(), r) else {
            return target;
        };
        self.advance();
        let value = self.parse_expr_with(r);
        self.expr(ExprKind::Assign { op, target, value }, self.span_from(start))
    }

    /// Expression without assignment, used wherever `=` follows the expression.
    fn parse_operand_with(&mut self, r: Restrictions) -> ExprId {
        self.parse_range(r)
    }

    fn parse_range(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let lhs = if matches!(self.kind(), tt![..] | tt![..=]) { None } else { Some(self.parse_or(r)) };
        let inclusive = match self.kind() {
            tt![..] => false,
            tt![..=] => true,
            _ => {
                return match lhs {
                    Some(expr) => expr,
                    None => self.expr(ExprKind::Error, self.span_from(start)),
                };
            }
        };
        let op_span = self.advance().span;
        let end = if self.can_start_expr(r) { Some(self.parse_or(r)) } else { None };
        if inclusive && end.is_none() {
            self.error_at(ParseErrorKind::InclusiveRangeWithoutEnd, op_span);
        }
        self.expr(ExprKind::Range { start: lhs, end, inclusive }, self.span_from(start))
    }

    fn parse_or(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.parse_and(r);
        while self.consume(tt![or]) {
            let rhs = self.parse_and(r);
            lhs = self.expr(ExprKind::Binary { op: BinOp::Or, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    fn parse_and(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.parse_not(r);
        while self.consume(tt![and]) {
            let rhs = self.parse_not(r);
            lhs = self.expr(ExprKind::Binary { op: BinOp::And, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    fn parse_not(&mut self, r: Restrictions) -> ExprId {
        if !self.matches(tt![not]) {
            return self.parse_comparison(r);
        }
        let start = self.start();
        self.advance();
        let operand = self.parse_not(r);
        self.expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start))
    }

    fn comparison_op(&self, r: Restrictions) -> Option<Comparison> {
        let op = match self.kind() {
            tt![==] => BinOp::Eq,
            tt![!=] => BinOp::Ne,
            tt![<] => BinOp::Lt,
            tt![<=] => BinOp::Le,
            tt![>] if !r.no_gt => BinOp::Gt,
            tt![>=] if !r.no_gt => BinOp::Ge,
            tt![is] => return Some(Comparison::Is),
            _ => return None,
        };
        Some(Comparison::Bin(op))
    }

    fn parse_comparison(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let lhs = self.parse_bin(r, 0);
        let Some(op) = self.comparison_op(r) else {
            return lhs;
        };
        self.advance();
        let rhs = self.parse_bin(r, 0);
        let kind = match op {
            Comparison::Is => ExprKind::Is { subject: lhs, constraint: rhs },
            Comparison::Bin(op) => ExprKind::Binary { op, lhs, rhs },
        };
        let expr = self.expr(kind, self.span_from(start));
        if self.comparison_op(r).is_some() {
            let span = self.peek().span;
            self.error_at(ParseErrorKind::ChainedComparison, span);
            self.advance();
            self.parse_bin(r, 0);
        }
        expr
    }

    fn parse_bin(&mut self, r: Restrictions, level: u8) -> ExprId {
        let start = self.start();
        let mut lhs = self.parse_bin_operand(r, level);
        while let Some(op) = bin_op(level, self.kind(), r) {
            self.advance();
            let rhs = self.parse_bin_operand(r, level);
            lhs = self.expr(ExprKind::Binary { op, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    fn parse_bin_operand(&mut self, r: Restrictions, level: u8) -> ExprId {
        if level == LAST_BIN_LEVEL { self.parse_cast(r) } else { self.parse_bin(r, level + 1) }
    }

    fn parse_cast(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.parse_unary(r);
        while self.consume(tt![as]) {
            let ty = self.parse_unary(r);
            expr = self.expr(ExprKind::Cast { expr, ty }, self.span_from(start));
        }
        expr
    }

    fn parse_unary(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let op = match self.kind() {
            tt![-] => UnOp::Neg,
            tt![~] => UnOp::BitNot,
            tt![*] => UnOp::Star,
            tt![?] => UnOp::Optional,
            tt![&] if self.nth(1) == tt![mut] => UnOp::RefMut,
            tt![&] => UnOp::Ref,
            _ => return self.parse_postfix(r),
        };
        self.advance();
        if op == UnOp::RefMut {
            self.advance();
        }
        let operand = self.parse_unary(r);
        self.expr(ExprKind::Unary { op, operand }, self.span_from(start))
    }

    fn is_struct_lit_base(&self, expr: ExprId) -> bool {
        match &self.ast[expr].kind {
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType => true,
            ExprKind::Call { callee, .. } => {
                matches!(self.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. })
            }
            _ => false,
        }
    }

    fn is_generic_callee(&self, expr: ExprId) -> bool {
        matches!(self.ast[expr].kind, ExprKind::Name(_) | ExprKind::Path { .. })
    }

    fn parse_postfix(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.parse_primary(r);
        loop {
            match self.kind() {
                tt!['('] => {
                    let args = self.parse_call_args();
                    expr = self.expr(
                        ExprKind::Call { callee: expr, implicit_args: Vec::new(), args },
                        self.span_from(start),
                    );
                }
                tt!['['] => {
                    self.advance();
                    let index = self.parse_expr();
                    self.expect(tt![']'], "`]`");
                    expr = self.expr(ExprKind::Index { base: expr, index }, self.span_from(start));
                }
                tt![.] => {
                    self.advance();
                    expr = self.parse_member(expr, start, false);
                }
                tt![?] if self.nth(1) == tt![.] => {
                    self.advance();
                    self.advance();
                    expr = self.parse_member(expr, start, true);
                }
                tt![::] => {
                    self.advance();
                    let Some(name) = self.ident() else {
                        return self.expr(ExprKind::Error, self.span_from(start));
                    };
                    expr = self.expr(ExprKind::Path { base: expr, name }, self.span_from(start));
                }
                tt![<] if self.is_generic_callee(expr) => {
                    let Some(implicit_args) = self.try_implicit_args() else {
                        break;
                    };
                    let args = self.parse_call_args();
                    expr = self.expr(
                        ExprKind::Call { callee: expr, implicit_args, args },
                        self.span_from(start),
                    );
                }
                tt!['{'] if !r.no_struct_lit && self.is_struct_lit_base(expr) => {
                    self.advance();
                    let fields = self.parse_list(tt!['}'], "`,` or `}`", |p| p.parse_field_init());
                    expr = self.expr(ExprKind::StructLit { ty: Some(expr), fields }, self.span_from(start));
                }
                _ => break,
            }
        }
        expr
    }

    fn parse_member(&mut self, base: ExprId, start: u32, optional: bool) -> ExprId {
        match self.kind() {
            tt![ident] => {
                let token = self.advance();
                let method = self.make_ident(token);
                if self.matches(tt!['(']) {
                    let args = self.parse_call_args();
                    return self.expr(
                        ExprKind::MethodCall {
                            receiver: base,
                            method,
                            implicit_args: Vec::new(),
                            args,
                            optional,
                        },
                        self.span_from(start),
                    );
                }
                if self.matches(tt![<])
                    && let Some(implicit_args) = self.try_implicit_args()
                {
                    let args = self.parse_call_args();
                    return self.expr(
                        ExprKind::MethodCall {
                            receiver: base,
                            method,
                            implicit_args,
                            args,
                            optional,
                        },
                        self.span_from(start),
                    );
                }
                self.expr(
                    ExprKind::Field { base, name: FieldName::Named(method), optional },
                    self.span_from(start),
                )
            }
            tt![int_lit] => {
                let token = self.advance();
                let digits: String = token.span.text(self.src).chars().filter(|c| *c != '_').collect();
                let index = match digits.parse::<u32>() {
                    Ok(index) => index,
                    Err(_) => {
                        self.error_at(ParseErrorKind::InvalidFieldIndex, token.span);
                        0
                    }
                };
                self.expr(
                    ExprKind::Field {
                        base,
                        name: FieldName::Index { index, span: token.span },
                        optional,
                    },
                    self.span_from(start),
                )
            }
            _ => {
                self.expected("field or method name");
                self.expr(ExprKind::Error, self.span_from(start))
            }
        }
    }

    /// Speculatively parses `<args>` followed by `(`. Restores all parser
    /// state and returns `None` if that shape is not present.
    fn try_implicit_args(&mut self) -> Option<Vec<ExprId>> {
        let snapshot = self.snapshot();
        self.advance();
        let mut args = Vec::new();
        let closed = loop {
            if self.consume_gt() {
                break true;
            }
            args.push(self.parse_operand_with(Restrictions::NO_GT));
            if self.consume_gt() {
                break true;
            }
            if !self.consume(tt![,]) {
                break false;
            }
        };
        if closed && (self.errors.len() == snapshot.errors) && self.matches(tt!['(']) {
            Some(args)
        } else {
            self.restore(snapshot);
            None
        }
    }

    fn parse_call_args(&mut self) -> Vec<ExprId> {
        self.advance();
        self.parse_list(tt![')'], "`,` or `)`", |p| Some(p.parse_expr()))
    }

    fn parse_field_init(&mut self) -> Option<FieldInit> {
        let name = self.ident()?;
        let value = if self.consume(tt![:]) { Some(self.parse_expr()) } else { None };
        Some(FieldInit { name, value })
    }

    fn parse_primary(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        match self.kind() {
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] => {
                let lit = self.parse_lit();
                self.expr(ExprKind::Lit(lit), lit.span)
            }
            tt![ident] => {
                let token = self.advance();
                let ident = self.make_ident(token);
                self.expr(ExprKind::Name(ident), token.span)
            }
            tt![self] => {
                let token = self.advance();
                self.expr(ExprKind::SelfValue, token.span)
            }
            tt![Self] => {
                let token = self.advance();
                self.expr(ExprKind::SelfType, token.span)
            }
            tt!['('] => {
                self.advance();
                let inner = self.parse_expr();
                self.expect(tt![')'], "`)`");
                inner
            }
            tt!['['] => self.parse_array(start),
            tt!['{'] => {
                let block = self.parse_block();
                let span = block.span;
                self.expr(ExprKind::Block(block), span)
            }
            tt![.] => self.parse_inferred(start),
            tt![if] => self.parse_if(start, false),
            tt![comptime] => {
                self.advance();
                match self.kind() {
                    tt![if] => self.parse_if(start, true),
                    tt!['{'] => {
                        let block = self.parse_block();
                        self.expr(ExprKind::Comptime(block), self.span_from(start))
                    }
                    _ => {
                        self.expected("`{` or `if` after `comptime`");
                        self.expr(ExprKind::Error, self.span_from(start))
                    }
                }
            }
            tt![match] => self.parse_match(start),
            tt![while] => {
                self.advance();
                let cond = self.parse_expr_with(Restrictions::NO_STRUCT);
                let body = self.parse_block();
                self.expr(ExprKind::While { cond, body }, self.span_from(start))
            }
            tt![for] => {
                self.advance();
                let pat = self.parse_pattern();
                self.expect(tt![in], "`in`");
                let iter = self.parse_expr_with(Restrictions::NO_STRUCT);
                let body = self.parse_block();
                self.expr(ExprKind::For { pat, iter, body }, self.span_from(start))
            }
            tt![loop] => {
                self.advance();
                let body = self.parse_block();
                self.expr(ExprKind::Loop { body }, self.span_from(start))
            }
            tt![break] => {
                self.advance();
                let value = if self.can_start_expr(r) { Some(self.parse_expr_with(r)) } else { None };
                self.expr(ExprKind::Break(value), self.span_from(start))
            }
            tt![continue] => {
                self.advance();
                self.expr(ExprKind::Continue, self.span_from(start))
            }
            tt![return] => {
                self.advance();
                let value = if self.can_start_expr(r) { Some(self.parse_expr_with(r)) } else { None };
                self.expr(ExprKind::Return(value), self.span_from(start))
            }
            tt![type] => {
                self.advance();
                let bounds = if self.consume(tt!['(']) {
                    self.parse_list(tt![')'], "`,` or `)`", |p| Some(p.parse_expr()))
                } else {
                    Vec::new()
                };
                self.expr(ExprKind::TypeBound(bounds), self.span_from(start))
            }
            tt![fn] => {
                self.advance();
                if self.expect(tt!['('], "`(`").is_none() {
                    return self.expr(ExprKind::Error, self.span_from(start));
                }
                let params = self.parse_list(tt![')'], "`,` or `)`", |p| Some(p.parse_expr()));
                let ret = if self.consume(tt![->]) { Some(self.parse_unary(r)) } else { None };
                self.expr(ExprKind::FnType { params, ret }, self.span_from(start))
            }
            tt![struct] => {
                self.advance();
                match self.parse_field_decls() {
                    Some(fields) => self.expr(ExprKind::StructType(fields), self.span_from(start)),
                    None => self.expr(ExprKind::Error, self.span_from(start)),
                }
            }
            tt![union] => {
                self.advance();
                match self.parse_field_decls() {
                    Some(fields) => self.expr(ExprKind::UnionType(fields), self.span_from(start)),
                    None => self.expr(ExprKind::Error, self.span_from(start)),
                }
            }
            tt![enum] => {
                self.advance();
                let Some(backing) = self.parse_enum_backing() else {
                    return self.expr(ExprKind::Error, self.span_from(start));
                };
                let Some(variants) = self.parse_variants() else {
                    return self.expr(ExprKind::Error, self.span_from(start));
                };
                self.expr(ExprKind::EnumType { backing, variants }, self.span_from(start))
            }
            tt![error] => {
                let token = self.advance();
                self.expr(ExprKind::Error, token.span)
            }
            _ => {
                self.expected("expression");
                if !self.at_closer() {
                    self.advance();
                }
                self.expr(ExprKind::Error, self.span_from(start))
            }
        }
    }

    fn parse_inferred(&mut self, start: u32) -> ExprId {
        self.advance();
        match self.kind() {
            tt!['{'] => {
                self.advance();
                let fields = self.parse_list(tt!['}'], "`,` or `}`", |p| p.parse_field_init());
                self.expr(ExprKind::StructLit { ty: None, fields }, self.span_from(start))
            }
            tt![ident] => {
                let token = self.advance();
                let name = self.make_ident(token);
                self.expr(ExprKind::InferredVariant(name), self.span_from(start))
            }
            _ => {
                self.expected("`{` or a variant name after `.`");
                self.expr(ExprKind::Error, self.span_from(start))
            }
        }
    }

    fn parse_array(&mut self, start: u32) -> ExprId {
        self.advance();
        if self.consume(tt![']']) {
            return self.expr(ExprKind::Array(Vec::new()), self.span_from(start));
        }
        let first = self.parse_expr();
        if self.consume(tt![;]) {
            let count = self.parse_expr();
            self.expect(tt![']'], "`]`");
            return self.expr(ExprKind::ArrayRepeat { value: first, count }, self.span_from(start));
        }
        let mut elements = vec![first];
        if self.consume(tt![,]) {
            let rest = self.parse_list(tt![']'], "`,` or `]`", |p| Some(p.parse_expr()));
            elements.extend(rest);
        } else {
            self.expect(tt![']'], "`,`, `;`, or `]`");
        }
        self.expr(ExprKind::Array(elements), self.span_from(start))
    }

    /// Parses `if ...` with the current token at `if`. `start` covers a
    /// preceding `comptime` when present.
    fn parse_if(&mut self, start: u32, comptime: bool) -> ExprId {
        self.advance();
        let cond = self.parse_expr_with(Restrictions::NO_STRUCT);
        let then = self.parse_block();
        let else_ = if self.consume(tt![else]) {
            let else_start = self.start();
            Some(match self.kind() {
                tt![if] => self.parse_if(else_start, false),
                tt![comptime] if self.nth(1) == tt![if] => {
                    self.advance();
                    self.parse_if(else_start, true)
                }
                _ => {
                    let block = self.parse_block();
                    let span = block.span;
                    self.expr(ExprKind::Block(block), span)
                }
            })
        } else {
            None
        };
        self.expr(ExprKind::If { comptime, cond, then, else_ }, self.span_from(start))
    }

    fn parse_match(&mut self, start: u32) -> ExprId {
        self.advance();
        let scrutinee = self.parse_expr_with(Restrictions::NO_STRUCT);
        let mut arms = Vec::new();
        if self.expect(tt!['{'], "`{`").is_some() {
            loop {
                if self.consume(tt!['}']) {
                    break;
                }
                if self.matches(tt![eof]) {
                    self.expected("`}`");
                    break;
                }
                let arm_pos = self.pos;
                let arm_start = self.start();
                let pat = self.parse_pattern();
                let guard = if self.consume(tt![if]) { Some(self.parse_expr()) } else { None };
                if self.expect(tt![=>], "`=>`").is_none() {
                    self.skip_to_list_end();
                    if !self.consume(tt![,]) && (self.pos == arm_pos) {
                        self.advance();
                    }
                    continue;
                }
                let block_like = self.at_block_like();
                let body = if block_like { self.parse_primary(Restrictions::NONE) } else { self.parse_expr() };
                arms.push(MatchArm { pat, guard, body, span: self.span_from(arm_start) });
                if self.consume(tt![,]) || self.matches(tt!['}']) || block_like {
                    continue;
                }
                self.expected("`,` or `}`");
                self.skip_to_list_end();
                if !self.consume(tt![,]) && (self.pos == arm_pos) {
                    self.advance();
                }
            }
        }
        self.expr(ExprKind::Match { scrutinee, arms }, self.span_from(start))
    }

    // -----------------------------------------------------------------------
    // Literals
    // -----------------------------------------------------------------------

    /// Parses the current literal token. Callers check the token kind first.
    fn parse_lit(&mut self) -> Lit {
        let token = self.advance();
        let text = token.span.text(self.src);
        let kind = match token.kind {
            tt![true] => LitKind::Bool(true),
            tt![false] => LitKind::Bool(false),
            tt![int_lit] => LitKind::Int(self.decode_int(text, token.span)),
            tt![float_lit] => LitKind::Float(self.decode_float(text, token.span)),
            tt![str_lit] => {
                let decoded = decode_escapes(&text[1..(text.len() - 1)]);
                LitKind::Str(self.interner.intern(&decoded))
            }
            tt![char_lit] => {
                let decoded = decode_escapes(&text[1..(text.len() - 1)]);
                LitKind::Char(decoded.chars().next().unwrap_or('\0'))
            }
            _ => LitKind::Null,
        };
        Lit { kind, span: token.span }
    }

    fn decode_int(&mut self, text: &str, span: Span) -> u128 {
        let (digits, radix) = if let Some(rest) = text.strip_prefix("0x") {
            (rest, 16)
        } else if let Some(rest) = text.strip_prefix("0o") {
            (rest, 8)
        } else if let Some(rest) = text.strip_prefix("0b") {
            (rest, 2)
        } else {
            (text, 10)
        };
        let cleaned: String = digits.chars().filter(|c| *c != '_').collect();
        match u128::from_str_radix(&cleaned, radix) {
            Ok(value) => value,
            Err(_) => {
                self.error_at(ParseErrorKind::IntTooLarge, span);
                0
            }
        }
    }

    fn decode_float(&mut self, text: &str, span: Span) -> f64 {
        let cleaned: String = text.chars().filter(|c| *c != '_').collect();
        match cleaned.parse::<f64>() {
            Ok(value) => value,
            Err(_) => {
                self.error_at(ParseErrorKind::InvalidFloat, span);
                0.0
            }
        }
    }

    // -----------------------------------------------------------------------
    // Patterns
    // -----------------------------------------------------------------------

    fn parse_pattern(&mut self) -> PatId {
        let start = self.start();
        let first = self.parse_pattern_single();
        if !self.matches(tt![|]) {
            return first;
        }
        let mut alternatives = vec![first];
        while self.consume(tt![|]) {
            alternatives.push(self.parse_pattern_single());
        }
        self.pat(PatKind::Or(alternatives), self.span_from(start))
    }

    fn parse_pattern_single(&mut self) -> PatId {
        let start = self.start();
        match self.kind() {
            tt![_] => {
                self.advance();
                self.pat(PatKind::Wild, self.span_from(start))
            }
            tt![mut] => {
                self.advance();
                match self.ident() {
                    Some(name) => self.pat(PatKind::Binding { name, mutable: true }, self.span_from(start)),
                    None => self.pat(PatKind::Error, self.span_from(start)),
                }
            }
            tt![ident] if !matches!(self.nth(1), tt![::] | tt!['{'] | tt!['(']) => {
                let token = self.advance();
                let name = self.make_ident(token);
                self.pat(PatKind::Binding { name, mutable: false }, self.span_from(start))
            }
            tt![ident] | tt![Self] => {
                let ty = self.parse_pattern_path();
                if self.matches(tt!['{']) {
                    self.parse_struct_pattern(Some(ty), start)
                } else {
                    self.pat(PatKind::Const(ty), self.span_from(start))
                }
            }
            tt![.] => {
                self.advance();
                match self.kind() {
                    tt!['{'] => self.parse_struct_pattern(None, start),
                    tt![ident] => {
                        let token = self.advance();
                        let name = self.make_ident(token);
                        self.pat(PatKind::InferredVariant(name), self.span_from(start))
                    }
                    _ => {
                        self.expected("`{` or a variant name after `.`");
                        self.pat(PatKind::Error, self.span_from(start))
                    }
                }
            }
            tt![-]
            | tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![true]
            | tt![false]
            | tt![null] => {
                let Some(low) = self.parse_pat_lit() else {
                    return self.pat(PatKind::Error, self.span_from(start));
                };
                let inclusive = match self.kind() {
                    tt![..] => false,
                    tt![..=] => true,
                    _ => return self.pat(PatKind::Lit(low), self.span_from(start)),
                };
                self.advance();
                match self.parse_pat_lit() {
                    Some(high) => self.pat(
                        PatKind::Range { start: low, end: high, inclusive },
                        self.span_from(start),
                    ),
                    None => self.pat(PatKind::Error, self.span_from(start)),
                }
            }
            _ => {
                self.expected("pattern");
                if !self.at_closer() {
                    self.advance();
                }
                self.pat(PatKind::Error, self.span_from(start))
            }
        }
    }

    /// Parses `Name`, `Self`, `a::b`, and `Ctor(args)` chains naming a type
    /// or constant in a pattern. The current token is an identifier or `Self`.
    fn parse_pattern_path(&mut self) -> ExprId {
        let start = self.start();
        let token = self.advance();
        let mut expr = if token.kind == tt![Self] {
            self.expr(ExprKind::SelfType, token.span)
        } else {
            let ident = self.make_ident(token);
            self.expr(ExprKind::Name(ident), token.span)
        };
        loop {
            if self.consume(tt![::]) {
                let Some(name) = self.ident() else {
                    break;
                };
                expr = self.expr(ExprKind::Path { base: expr, name }, self.span_from(start));
            } else if self.matches(tt!['(']) {
                let args = self.parse_call_args();
                expr = self.expr(
                    ExprKind::Call { callee: expr, implicit_args: Vec::new(), args },
                    self.span_from(start),
                );
            } else {
                break;
            }
        }
        expr
    }

    fn parse_struct_pattern(&mut self, ty: Option<ExprId>, start: u32) -> PatId {
        self.advance();
        let mut fields = Vec::new();
        let mut rest = false;
        loop {
            if self.consume(tt!['}']) {
                break;
            }
            if self.matches(tt![eof]) {
                self.expected("`}`");
                break;
            }
            if self.consume(tt![..]) {
                rest = true;
                if !self.consume(tt!['}']) {
                    self.expected("`}` after `..`");
                    self.skip_to_list_end();
                    self.consume(tt!['}']);
                }
                break;
            }
            let mutable = self.consume(tt![mut]);
            let Some(name) = self.ident() else {
                self.skip_to_list_end();
                if self.consume(tt![,]) {
                    continue;
                }
                self.consume(tt!['}']);
                break;
            };
            let pat = if !mutable && self.consume(tt![:]) { Some(self.parse_pattern()) } else { None };
            fields.push(FieldPat { name, pat, mutable });
            if self.consume(tt!['}']) {
                break;
            }
            if !self.consume(tt![,]) {
                self.expected("`,` or `}`");
                self.skip_to_list_end();
                if self.consume(tt![,]) {
                    continue;
                }
                self.consume(tt!['}']);
                break;
            }
        }
        self.pat(PatKind::Struct { ty, fields, rest }, self.span_from(start))
    }

    fn parse_pat_lit(&mut self) -> Option<PatLit> {
        let negative = self.consume(tt![-]);
        match self.kind() {
            tt![int_lit] | tt![float_lit] => Some(PatLit { lit: self.parse_lit(), negative }),
            tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] if !negative => {
                Some(PatLit { lit: self.parse_lit(), negative: false })
            }
            _ => {
                self.expected(if negative { "numeric literal" } else { "literal" });
                None
            }
        }
    }
}

fn assign_op(kind: TokenKind, r: Restrictions) -> Option<Option<BinOp>> {
    let op = match kind {
        tt![=] => None,
        tt![+=] => Some(BinOp::Add),
        tt![-=] => Some(BinOp::Sub),
        tt![*=] => Some(BinOp::Mul),
        tt![/=] => Some(BinOp::Div),
        tt![%=] => Some(BinOp::Rem),
        tt![&=] => Some(BinOp::BitAnd),
        tt![|=] => Some(BinOp::BitOr),
        tt![^=] => Some(BinOp::BitXor),
        tt![<<=] => Some(BinOp::Shl),
        tt![>>=] if !r.no_gt => Some(BinOp::Shr),
        _ => return None,
    };
    Some(op)
}

/// Binary operators by precedence level, loosest (0) to tightest (`LAST_BIN_LEVEL`).
fn bin_op(level: u8, kind: TokenKind, r: Restrictions) -> Option<BinOp> {
    match (level, kind) {
        (0, tt![|]) => Some(BinOp::BitOr),
        (1, tt![^]) => Some(BinOp::BitXor),
        (2, tt![&]) => Some(BinOp::BitAnd),
        (3, tt![<<]) => Some(BinOp::Shl),
        (3, tt![>>]) if !r.no_gt => Some(BinOp::Shr),
        (4, tt![+]) => Some(BinOp::Add),
        (4, tt![-]) => Some(BinOp::Sub),
        (5, tt![*]) => Some(BinOp::Mul),
        (5, tt![/]) => Some(BinOp::Div),
        (5, tt![%]) => Some(BinOp::Rem),
        _ => None,
    }
}

/// Decodes escapes in a string or char literal body already validated by the lexer.
fn decode_escapes(body: &str) -> String {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('0') => out.push('\0'),
            Some('\\') => out.push('\\'),
            Some('\'') => out.push('\''),
            Some('"') => out.push('"'),
            Some('x') => {
                let high = chars.next().and_then(|d| d.to_digit(16));
                let low = chars.next().and_then(|d| d.to_digit(16));
                if let (Some(high), Some(low)) = (high, low)
                    && let Some(decoded) = char::from_u32((high * 16) + low)
                {
                    out.push(decoded);
                }
            }
            Some('u') => {
                chars.next();
                let mut value: u32 = 0;
                for digit in chars.by_ref() {
                    if digit == '}' {
                        break;
                    }
                    if let Some(v) = digit.to_digit(16) {
                        value = value.saturating_mul(16).saturating_add(v);
                    }
                }
                if let Some(decoded) = char::from_u32(value) {
                    out.push(decoded);
                }
            }
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::lexer::tokenize;

    fn parse_src(src: &str) -> (ParseOutput, Interner) {
        let lexed = tokenize(src).expect("test sources are small");
        assert!(lexed.errors.is_empty(), "lex errors: {:?}", lexed.errors);
        let mut interner = Interner::new();
        let output = parse(src, &lexed.tokens, &mut interner);
        (output, interner)
    }

    fn parse_clean(src: &str) -> (ParseOutput, Interner) {
        let (output, interner) = parse_src(src);
        assert!(output.errors.is_empty(), "parse errors: {:?}", output.errors);
        (output, interner)
    }

    fn first_fn(ast: &Ast) -> &FnDecl {
        match &ast[ast.root[0]].kind {
            ItemKind::Fn(decl) => decl,
            other => panic!("expected fn, got {other:?}"),
        }
    }

    fn body_stmt_expr(ast: &Ast, index: usize) -> &ExprKind {
        let body = first_fn(ast).body.as_ref().expect("fn has a body");
        match &ast[body.stmts[index]].kind {
            StmtKind::Expr { expr, .. } => &ast[*expr].kind,
            other => panic!("expected expression statement, got {other:?}"),
        }
    }

    #[test]
    fn generic_function_with_where_clause() {
        let (output, _) =
            parse_clean("fn max<T: type(Ord)>(a: T, b: T) -> T where T is Ord { if a > b { a } else { b } }");
        let ast = &output.ast;
        let decl = first_fn(ast);
        assert_eq!(decl.implicit_params.len(), 1);
        assert_eq!(decl.params.len(), 2);
        assert_eq!(decl.where_clause.len(), 1);
        assert!(matches!(ast[decl.where_clause[0]].kind, ExprKind::Is { .. }));
        let body = decl.body.as_ref().expect("fn has a body");
        let tail = body.tail.expect("body has a tail");
        match &ast[tail].kind {
            ExprKind::If { cond, else_, .. } => {
                assert!(matches!(ast[*cond].kind, ExprKind::Binary { op: BinOp::Gt, .. }));
                assert!(else_.is_some());
            }
            other => panic!("expected if, got {other:?}"),
        }
    }

    #[test]
    fn condition_does_not_take_struct_literal() {
        let (output, _) = parse_clean("fn f() { if x { y } }");
        let ast = &output.ast;
        let body = first_fn(ast).body.as_ref().expect("fn has a body");
        match &ast[body.tail.expect("tail")].kind {
            ExprKind::If { cond, .. } => assert!(matches!(ast[*cond].kind, ExprKind::Name(_))),
            other => panic!("expected if, got {other:?}"),
        }
    }

    #[test]
    fn struct_literal_in_value_position() {
        let (output, _) = parse_clean("fn f() { let p = List(int) { items: x, len }; }");
        let ast = &output.ast;
        let body = first_fn(ast).body.as_ref().expect("fn has a body");
        match &ast[body.stmts[0]].kind {
            StmtKind::Let { value: Some(value), .. } => match &ast[*value].kind {
                ExprKind::StructLit { ty: Some(ty), fields } => {
                    assert!(matches!(ast[*ty].kind, ExprKind::Call { .. }));
                    assert_eq!(fields.len(), 2);
                    assert!(fields[1].value.is_none());
                }
                other => panic!("expected struct literal, got {other:?}"),
            },
            other => panic!("expected let, got {other:?}"),
        }
    }

    #[test]
    fn implicit_args_versus_comparison() {
        let (output, _) = parse_clean("fn f() { g<int>(1); a < b; }");
        let ast = &output.ast;
        match body_stmt_expr(ast, 0) {
            ExprKind::Call { implicit_args, args, .. } => {
                assert_eq!(implicit_args.len(), 1);
                assert_eq!(args.len(), 1);
            }
            other => panic!("expected call, got {other:?}"),
        }
        assert!(matches!(body_stmt_expr(ast, 1), ExprKind::Binary { op: BinOp::Lt, .. }));
    }

    #[test]
    fn chained_comparison_is_an_error() {
        let (output, _) = parse_src("fn f() { a < b < c; }");
        assert!(
            output
                .errors
                .iter()
                .any(|error| error.kind == ParseErrorKind::ChainedComparison)
        );
    }

    #[test]
    fn precedence_and_compound_assignment() {
        let (output, _) = parse_clean("fn f() { x += a + b * c; for i in 0..n {} }");
        let ast = &output.ast;
        match body_stmt_expr(ast, 0) {
            ExprKind::Assign { op: Some(BinOp::Add), value, .. } => match &ast[*value].kind {
                ExprKind::Binary { op: BinOp::Add, rhs, .. } => {
                    assert!(matches!(ast[*rhs].kind, ExprKind::Binary { op: BinOp::Mul, .. }))
                }
                other => panic!("expected addition, got {other:?}"),
            },
            other => panic!("expected compound assignment, got {other:?}"),
        }
        let body = first_fn(ast).body.as_ref().expect("fn has a body");
        assert_eq!(body.stmts.len(), 1);
        match &ast[body.tail.expect("trailing loop is the tail")].kind {
            ExprKind::For { iter, .. } => {
                assert!(matches!(ast[*iter].kind, ExprKind::Range { .. }))
            }
            other => panic!("expected for, got {other:?}"),
        }
    }

    #[test]
    fn not_binds_looser_than_comparison() {
        let (output, _) = parse_clean("fn f() { not a == b and c; }");
        let ast = &output.ast;
        match body_stmt_expr(ast, 0) {
            ExprKind::Binary { op: BinOp::And, lhs, .. } => match &ast[*lhs].kind {
                ExprKind::Unary { op: UnOp::Not, operand } => {
                    assert!(matches!(ast[*operand].kind, ExprKind::Binary { op: BinOp::Eq, .. }))
                }
                other => panic!("expected not, got {other:?}"),
            },
            other => panic!("expected and, got {other:?}"),
        }
    }

    #[test]
    fn match_with_union_and_inferred_patterns() {
        let (output, _) = parse_clean(
            "fn f() { match e { .{lhs} => 1, .{rhs: 0} => { 2 } .Idle => 3, Either { lhs } => 4, Phase::Run => 5, _ => 6 } }",
        );
        let ast = &output.ast;
        let body = first_fn(ast).body.as_ref().expect("fn has a body");
        match &ast[body.tail.expect("tail")].kind {
            ExprKind::Match { arms, .. } => {
                assert_eq!(arms.len(), 6);
                assert!(matches!(ast[arms[0].pat].kind, PatKind::Struct { ty: None, .. }));
                assert!(matches!(ast[arms[2].pat].kind, PatKind::InferredVariant(_)));
                assert!(matches!(ast[arms[3].pat].kind, PatKind::Struct { ty: Some(_), .. }));
                assert!(matches!(ast[arms[4].pat].kind, PatKind::Const(_)));
                assert!(matches!(ast[arms[5].pat].kind, PatKind::Wild));
            }
            other => panic!("expected match, got {other:?}"),
        }
    }

    #[test]
    fn enum_with_backing() {
        let (output, _) = parse_clean("enum(u8) Phase { Idle, Run, Jump = 10 }");
        let ast = &output.ast;
        match &ast[ast.root[0]].kind {
            ItemKind::Enum(decl) => {
                assert!(decl.backing.is_some());
                assert_eq!(decl.variants.len(), 3);
                assert!(decl.variants[2].value.is_some());
            }
            other => panic!("expected enum, got {other:?}"),
        }
    }

    #[test]
    fn trait_impl_with_methods() {
        let (output, _) =
            parse_clean("impl<T: type(Eq)> Eq for List(T) { fn eq(&self, other: &Self) -> bool { true } }");
        let ast = &output.ast;
        match &ast[ast.root[0]].kind {
            ItemKind::Impl(decl) => {
                assert_eq!(decl.implicit_params.len(), 1);
                assert!(decl.trait_ref.is_some());
                assert!(matches!(ast[decl.self_ty].kind, ExprKind::Call { .. }));
                assert_eq!(decl.items.len(), 1);
                match &ast[decl.items[0]].kind {
                    ItemKind::Fn(method) => {
                        assert!(matches!(method.params[0].kind, ParamKind::SelfParam(SelfKind::Ref)));
                    }
                    other => panic!("expected method, got {other:?}"),
                }
            }
            other => panic!("expected impl, got {other:?}"),
        }
    }

    #[test]
    fn trait_with_assoc_type_and_supertrait() {
        let (output, _) =
            parse_clean("trait Add(Rhs: type) is Eq { type Out is Eq; fn add(self, rhs: Rhs) -> Self::Out; }");
        let ast = &output.ast;
        match &ast[ast.root[0]].kind {
            ItemKind::Trait(decl) => {
                assert_eq!(decl.params.len(), 1);
                assert!(decl.supertraits.is_some());
                assert_eq!(decl.items.len(), 2);
                assert!(matches!(ast[decl.items[0]].kind, ItemKind::AssocType(_)));
            }
            other => panic!("expected trait, got {other:?}"),
        }
    }

    #[test]
    fn literals_are_decoded() {
        let (output, interner) = parse_clean(r#"const S = "a\n\u{41}"; const N = 0xFF_FF; const F = 2.5e1;"#);
        let ast = &output.ast;
        let value = |index: usize| match &ast[ast.root[index]].kind {
            ItemKind::Const(decl) => match &ast[decl.value.expect("const has a value")].kind {
                ExprKind::Lit(lit) => lit.kind,
                other => panic!("expected literal, got {other:?}"),
            },
            other => panic!("expected const, got {other:?}"),
        };
        match value(0) {
            LitKind::Str(symbol) => assert_eq!(interner.resolve(symbol), "a\nA"),
            other => panic!("expected string, got {other:?}"),
        }
        assert_eq!(value(1), LitKind::Int(65535));
        assert_eq!(value(2), LitKind::Float(25.0));
    }

    #[test]
    fn docs_attach_to_items_and_fields() {
        let (output, _) = parse_clean("/// A list.\nstruct List(T: type) {\n    /// Items.\n    items: *[T],\n}");
        let ast = &output.ast;
        let item = &ast[ast.root[0]];
        assert_eq!(item.docs.len(), 1);
        match &item.kind {
            ItemKind::Struct(decl) => {
                assert_eq!(decl.params.len(), 1);
                assert_eq!(decl.fields[0].docs.len(), 1);
                assert!(matches!(
                    ast[decl.fields[0].ty.expect("field type")].kind,
                    ExprKind::Unary { op: UnOp::Star, .. }
                ));
            }
            other => panic!("expected struct, got {other:?}"),
        }
    }

    #[test]
    fn recovers_at_next_item() {
        let (output, _) = parse_src("fn f( { } struct S { a: int }");
        assert!(!output.errors.is_empty());
        let ast = &output.ast;
        assert_eq!(ast.root.len(), 2);
        assert!(matches!(ast[ast.root[0]].kind, ItemKind::Error));
        assert!(matches!(ast[ast.root[1]].kind, ItemKind::Struct(_)));
    }
}
