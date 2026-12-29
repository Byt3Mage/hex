//! Blocks and statements. A block is a list of `Stmt`s plus an optional
//! tail expression; statements are declarations, deferred statements, `asm`
//! blocks, expressions, and items declared inside the block. This module also
//! tells these apart, and decides where a statement that starts with a
//! block-like expression ends.

use super::{Holds, ItemContext, ParseErrorKind, Parser, Restrictions};
use crate::{ast::*, token::TokenKind, tt};

impl Parser<'_> {
    /// Whether a labelled loop starts at the cursor.
    pub(super) fn at_label(&self) -> bool {
        self.label_at(0)
    }

    /// Whether `IDENT ':'` and a loop keyword are `n` tokens after the cursor.
    fn label_at(&self, n: usize) -> bool {
        (self.nth(n) == tt![ident]) && (self.nth(n + 1) == tt![:]) && is_loop(self.nth(n + 2))
    }

    /// True when the cursor starts an expression that ends at its closing
    /// brace when used as a statement.
    pub(super) fn at_block_like(&self) -> bool {
        match self.peek() {
            tt![if] | tt![match] | tt!['{'] => true,
            tt![unsafe] => self.nth(1) == tt!['{'],
            tt![comptime] => {
                matches!(self.nth(1), tt![if] | tt![match] | tt!['{']) || is_loop(self.nth(1)) || self.label_at(1)
            }
            token => is_loop(token) || self.at_label(),
        }
    }

    /// ```text
    /// block_like = block | 'unsafe' block | if_expr | match_expr | loop_expr
    ///            | 'comptime' ( if_expr | match_expr | loop_expr | block ) .
    /// ```
    pub(super) fn block_like(&mut self) -> ExprId {
        if self.at(tt![comptime]) {
            let start = self.start();
            self.advance();
            let operand = self.atom(Restrictions::NONE);
            let span = self.span_from(start);
            return self.new_expr(ExprKind::Unary { op: UnOp::Comptime, operand }, span);
        }
        self.atom(Restrictions::NONE)
    }

    /// ```text
    /// block     = '{' { statement } [ expr ] '}' .
    /// statement = ';' | item | decl_stmt | comptime_stmt | defer_stmt | asm_stmt
    ///           | block_like [ ';' ] | expr ';' .
    /// ```
    pub(super) fn block(&mut self) -> Block {
        crate::stack::deep(|| {
            let start = self.start();
            if !self.expect(tt!['{']) {
                return Block {
                    stmts: List::default(),
                    tail: None,
                    span: self.span_from(start),
                };
            }
            let at = self.ast.begin::<StmtId>();
            let tail = self.statements();
            let stmts = self.ast.finish(at);
            self.expect(tt!['}']);
            Block { stmts, tail, span: self.span_from(start) }
        })
    }

    /// The statements up to a `}` or the end, each pushed onto the `Stmt` list being built, and
    /// the expression after the last of them.
    fn statements(&mut self) -> Option<ExprId> {
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if self.advance_if(tt![;]) {
                continue;
            }
            let before = self.pos;
            let start = self.start();
            if let Some(end) = self.group(Holds::List) {
                self.in_group(end, |p| {
                    if let Some(expr) = p.statements() {
                        let stmt = p.new_stmt(StmtKind::Expr { expr, semi: true }, p.span_from(start));
                        p.ast.push(stmt);
                    }
                });
            } else if self.at_block_item() {
                if let Some(item) = self.item(ItemContext::Block) {
                    let stmt = self.new_stmt(StmtKind::Item(item), self.span_from(start));
                    self.ast.push(stmt);
                }
            } else if self.at(tt![defer]) || self.at(tt![errdefer]) {
                let stmt = self.defer_stmt();
                self.ast.push(stmt);
            } else if self.at(tt![asm]) {
                let stmt = self.asm_stmt();
                self.ast.push(stmt);
            } else if let Some(stmt) = self.comptime_stmt().or_else(|| self.decl_stmt()) {
                self.ast.push(stmt);
            } else {
                let is_block_like = self.at_block_like() && !self.at_whole_group();
                let expr = if is_block_like { self.block_like() } else { self.expr() };
                let semi = self.advance_if(tt![;]);
                if !semi && (self.at(tt!['}']) || self.at(tt![eof])) {
                    return Some(expr);
                }
                if semi {
                    self.stands(expr, Stands::Stmt { end: self.last_end });
                } else if !is_block_like {
                    // Only an expression written as a block-like one ends at its brace.
                    self.error_expected("`;`");
                    self.recover_stmt();
                }
                let stmt = self.new_stmt(StmtKind::Expr { expr, semi }, self.span_from(start));
                self.ast.push(stmt);
            }
            if self.pos == before {
                self.advance();
            }
        }
        None
    }

    /// Whether a group starts at the cursor, before what ends at a brace as a statement, and
    /// is one expression here. Statements that a macro gave may look as one, as `{ f(); }`
    /// and then `.none` do.
    fn at_whole_group(&mut self) -> bool {
        let Some(end) = self.group(Holds::Expr) else { return false };
        let snap = self.snapshot();
        self.block_like();
        let is_whole = self.pos == end;
        self.restore(snap);
        is_whole
    }

    /// ```text
    /// defer_stmt = ( 'defer' | 'errdefer' [ '|' pattern_single '|' ] ) ( block | expr ';' ) .
    /// ```
    /// A block may be followed by `;` as well.
    fn defer_stmt(&mut self) -> StmtId {
        let start = self.start();
        let on_error = self.advance().kind == tt![errdefer];
        let binding = (on_error && self.advance_if(tt![|])).then(|| {
            let pat = self.pattern_single();
            self.expect(tt![|]);
            pat
        });
        let body = if self.at(tt!['{']) {
            let body = self.primary(Restrictions::NONE);
            self.advance_if(tt![;]);
            body
        } else {
            let body = self.expr();
            if !self.expect(tt![;]) {
                self.recover_stmt();
            }
            body
        };
        let span = self.span_from(start);
        self.new_stmt(StmtKind::Defer { on_error, binding, body }, span)
    }

    /// ```text
    /// decl_stmt = [ 'mut' ] pattern ( ':' type [ '=' expr [ 'else' block ] ]
    ///                               | ':=' expr [ 'else' block ] ) ';' .
    /// ```
    /// `None`, with nothing consumed, when the statement is no declaration. It
    /// is one when it starts with `mut`, which starts no expression, or when
    /// the pattern read from its start is followed by `:` or `:=`, which
    /// follow no expression; a label's `:` is the one exception (spec 3.5.12).
    fn decl_stmt(&mut self) -> Option<StmtId> {
        if self.at_label() {
            return None;
        }
        let start = self.start();
        let mutable = self.advance_if(tt![mut]);
        let pat = match mutable {
            true => self.mut_pattern(),
            false => self.try_pattern(&[tt![:], tt![:=]])?,
        };
        let mut ty = None;
        let mut value = None;
        if self.advance_if(tt![:]) {
            let declared = self.ty();
            ty = Some(declared);
            if self.at(tt![=]) {
                value = Some(self.decl_value());
            } else if matches!(self.ast[declared].kind, ExprKind::Block(_)) && !self.at(tt![;]) {
                // `name: { ... }` labels a block, which only loops may have.
                let span = self.ast[pat].span;
                self.error(ParseErrorKind::LabelNotOnLoop, span);
                let kind = StmtKind::Expr { expr: declared, semi: false };
                return Some(self.new_stmt(kind, self.span_from(start)));
            }
        } else if self.at(tt![:=]) {
            value = Some(self.decl_value());
        } else {
            self.error_expected("`:=` or `:`");
        }
        let otherwise = match value {
            Some(value) if self.at(tt![else]) => {
                // An `else` after a `}` would read as belonging to an `if` or
                // a block in the value.
                if self.tokens[self.pos - 1].kind == tt!['}'] {
                    let span = self.ast[value].span;
                    self.error(ParseErrorKind::DeclElseBrace, span);
                }
                self.advance();
                let block_start = self.start();
                let block = self.block();
                Some(self.new_expr(ExprKind::Block(block), self.span_from(block_start)))
            }
            _ => None,
        };
        if !self.expect(tt![;]) {
            self.recover_stmt();
        }
        let kind = StmtKind::Decl { mutable, pat, ty, value, otherwise };
        Some(self.new_stmt(kind, self.span_from(start)))
    }

    /// ```text
    /// comptime_stmt = 'comptime' pattern ( ':' type '=' expr | ':=' expr ) ';' .
    /// ```
    /// `None`, with nothing consumed, when no pattern is after the `comptime`, as before an
    /// expression.
    fn comptime_stmt(&mut self) -> Option<StmtId> {
        if !self.at(tt![comptime]) || self.label_at(1) {
            return None;
        }
        let snap = self.snapshot();
        let start = self.start();
        self.advance();
        let mutable = self.advance_if(tt![mut]);
        let pat = match mutable {
            true => self.pattern(),
            false => match self.try_pattern(&[tt![:], tt![:=]]) {
                Some(pat) => pat,
                None => {
                    self.restore(snap);
                    return None;
                }
            },
        };
        if mutable || self.pat_has_mut(pat) {
            self.error(ParseErrorKind::ComptimeMutDecl, self.span_from(start));
        }
        let ty = self.advance_if(tt![:]).then(|| self.ty());
        let value = match (ty.is_some(), self.peek()) {
            (true, tt![=]) | (false, tt![:=]) => self.decl_value(),
            (has_type, _) => {
                self.error_expected(if has_type { "`=`" } else { "`:=` or `:`" });
                self.new_expr(ExprKind::Error, self.span_from(start))
            }
        };
        if !self.expect(tt![;]) {
            self.recover_stmt();
        }
        Some(self.new_stmt(StmtKind::Comptime { pat, ty, value }, self.span_from(start)))
    }

    /// The value of a declaration, after its `=` or `:=`.
    fn decl_value(&mut self) -> ExprId {
        self.advance();
        self.expr()
    }
}

/// Whether `token` starts a loop.
fn is_loop(token: TokenKind) -> bool {
    matches!(token, tt![while] | tt![for] | tt![loop])
}
