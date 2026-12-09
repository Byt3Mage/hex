//! Blocks and statements. A block is a list of `Stmt`s plus an optional
//! tail expression; statements are `let`/`var` bindings, expressions and
//! items declared inside the block. This module also decides where a
//! statement that starts with a block-like expression ends.

use super::{ItemContext, ParseErrorKind, Parser, Restrictions, dispatch, items::ITEMS};
use crate::{syntax::ast::*, tt};

impl Parser<'_> {
    /// True when the tokens at the cursor start an item rather than an
    /// expression: attributes, `pub`, or a keyword in `items::ITEMS`, which
    /// for a `named` row must be followed by its name (`struct Name`, not
    /// the type `struct {`). An `enum` may put its backing type first, as
    /// in `enum(u8) Name`.
    pub(super) fn at_block_item(&self) -> bool {
        if self.at(tt![#]) || self.at(tt![pub]) {
            return true;
        }
        match dispatch::rule(&ITEMS, self.peek()) {
            Some(rule) if rule.named => self.name_follows(),
            Some(_) => true,
            None => false,
        }
    }

    /// Whether the keyword at the cursor is followed by a name, possibly
    /// after one parenthesized group.
    fn name_follows(&self) -> bool {
        if self.nth(1) == tt![ident] {
            return true;
        }
        if self.nth(1) != tt!['('] {
            return false;
        }
        let mut depth: u32 = 0;
        let mut n = 1;
        loop {
            match self.nth(n) {
                tt!['('] => depth += 1,
                tt![')'] => {
                    depth -= 1;
                    if depth == 0 {
                        return self.nth(n + 1) == tt![ident];
                    }
                }
                tt![eof] => return false,
                _ => {}
            }
            n += 1;
        }
    }

    pub(super) fn at_label(&self) -> bool {
        self.at(tt![ident]) && (self.nth(1) == tt![:]) && matches!(self.nth(2), tt![while] | tt![for] | tt![loop])
    }

    /// True when the cursor starts an expression that ends at its closing
    /// brace when used as a statement.
    pub(super) fn at_block_like(&self) -> bool {
        match self.peek() {
            tt![if] | tt![match] | tt![while] | tt![for] | tt![loop] | tt!['{'] | tt![unsafe] => true,
            tt![comptime] => matches!(self.nth(1), tt![if] | tt![for] | tt![match] | tt!['{']),
            _ => self.at_label(),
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
            let operand = self.primary(Restrictions::NONE);
            let span = self.span_from(start);
            return self.new_expr(ExprKind::Unary { op: UnOp::Comptime, operand }, span);
        }
        self.primary(Restrictions::NONE)
    }

    /// ```text
    /// block     = '{' { statement } [ expr ] '}' .
    /// statement = ';' | item | let_stmt | defer_stmt | block_like [ ';' ] | expr ';' .
    /// ```
    pub(super) fn block(&mut self) -> Block {
        crate::stack::deep(|| {
            let start = self.start();
            let mut tail = None;
            if !self.expect(tt!['{']) {
                return Block {
                    stmts: List::default(),
                    tail,
                    span: self.span_from(start),
                };
            }
            let at = self.ast.begin::<StmtId>();
            loop {
                if self.at(tt!['}']) || self.at(tt![eof]) {
                    break;
                }
                if self.advance_if(tt![;]) {
                    continue;
                }
                let before = self.pos;
                let stmt_start = self.start();
                if self.at_block_item() {
                    if let Some(item) = self.item(ItemContext::Block) {
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Item(item), span);
                        self.ast.push(value);
                    }
                } else if self.at(tt![let]) || self.at(tt![var]) {
                    let value = self.let_stmt();
                    self.ast.push(value);
                } else if self.at(tt![defer]) {
                    let value = self.defer_stmt();
                    self.ast.push(value);
                } else {
                    let block_like = self.at_block_like();
                    let expr = if block_like { self.block_like() } else { self.expr() };
                    if self.advance_if(tt![;]) {
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Expr { expr, semi: true }, span);
                        self.ast.push(value);
                    } else if self.at(tt!['}']) {
                        tail = Some(expr);
                        break;
                    } else {
                        // Only an expression written as a block-like one ends at its
                        // brace; a builtin call that expands into a block does not.
                        if !block_like {
                            self.error_expected("`;`");
                            self.recover_stmt();
                        }
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Expr { expr, semi: false }, span);
                        self.ast.push(value);
                    }
                }
                if self.pos == before {
                    self.advance();
                }
            }
            let stmts = self.ast.finish(at);
            self.expect(tt!['}']);
            Block { stmts, tail, span: self.span_from(start) }
        })
    }

    /// ```text
    /// defer_stmt = 'defer' ( block | expr ';' ) .
    /// ```
    /// A block may be followed by `;` as well.
    fn defer_stmt(&mut self) -> StmtId {
        let start = self.start();
        self.advance();
        let expr = if self.at(tt!['{']) {
            let expr = self.primary(Restrictions::NONE);
            self.advance_if(tt![;]);
            expr
        } else {
            let expr = self.expr();
            if !self.expect(tt![;]) {
                self.recover_stmt();
            }
            expr
        };
        let span = self.span_from(start);
        self.new_stmt(StmtKind::Defer(expr), span)
    }

    /// ```text
    /// let_stmt = ( 'let' | 'var' ) pattern [ ':' type ] [ '=' expr [ 'else' block ] ] ';' .
    /// ```
    /// The value of a `let ... else` cannot end in `}`, so the `else` is never
    /// read as belonging to an `if` or a block in the value.
    pub(super) fn let_stmt(&mut self) -> StmtId {
        let start = self.start();
        let mutable = self.advance().kind == tt![var];
        let pat = self.pattern();
        let ty = if self.advance_if(tt![:]) { Some(self.ty()) } else { None };
        let value_start = self.start();
        let value = if self.advance_if(tt![=]) { Some(self.expr()) } else { None };
        let otherwise = match value {
            Some(_) if self.at(tt![else]) => {
                if self.tokens[self.pos - 1].kind == tt!['}'] {
                    let span = self.span_from(value_start);
                    self.error(ParseErrorKind::LetElseBrace, span);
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
        let span = self.span_from(start);
        self.new_stmt(StmtKind::Let { mutable, pat, ty, value, otherwise }, span)
    }
}
