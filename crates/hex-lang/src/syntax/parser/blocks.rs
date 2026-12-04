//! Blocks and statements. A block is a list of `Stmt`s plus an optional
//! tail expression; statements are `let`/`var` bindings, expressions and
//! items declared inside the block. This module also decides where a
//! statement that starts with a block-like expression ends.

use super::{ItemContext, Parser, Restrictions};
use crate::{syntax::ast::*, tt};

impl Parser<'_> {
    /// True when the tokens at the cursor start an item rather than an
    /// expression, e.g. `struct Name` versus the anonymous type `struct {`.
    pub(super) fn at_block_item(&self) -> bool {
        match self.peek() {
            tt![#] | tt![pub] | tt![trait] | tt![impl] | tt![const] | tt![use] | tt![mod] => true,
            tt![fn] | tt![struct] | tt![union] => self.nth(1) == tt![ident],
            tt![enum] => {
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
            _ => false,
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
            tt![comptime] => matches!(self.nth(1), tt![if] | tt![for] | tt!['{']),
            _ => self.at_label(),
        }
    }

    pub(super) fn is_block_like(&self, expr: ExprId) -> bool {
        match &self.ast[expr].kind {
            ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::Loop { .. } => true,
            ExprKind::Unary { op: UnOp::Comptime, operand } => self.is_block_like(*operand),
            _ => false,
        }
    }

    pub(super) fn parse_block_like(&mut self) -> ExprId {
        if self.at(tt![comptime]) {
            let start = self.start();
            self.advance();
            let operand = self.parse_primary(Restrictions::NONE);
            let span = self.span_from(start);
            return self.expr(ExprKind::Unary { op: UnOp::Comptime, operand }, span);
        }
        self.parse_primary(Restrictions::NONE)
    }

    pub(super) fn parse_block(&mut self) -> Block {
        let start = self.start();
        let mut stmts = Vec::new();
        let mut tail = None;
        if !self.expect(tt!['{']) {
            return Block { stmts, tail, span: self.span_from(start) };
        }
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
                if let Some(item) = self.parse_item(ItemContext::Block) {
                    let span = self.span_from(stmt_start);
                    stmts.push(self.stmt(StmtKind::Item(item), span));
                }
            } else if self.at(tt![let]) || self.at(tt![var]) {
                stmts.push(self.parse_let());
            } else {
                let block_like = self.at_block_like();
                let expr = if block_like { self.parse_block_like() } else { self.parse_expr() };
                if self.advance_if(tt![;]) {
                    let span = self.span_from(stmt_start);
                    stmts.push(self.stmt(StmtKind::Expr { expr, semi: true }, span));
                } else if self.at(tt!['}']) {
                    tail = Some(expr);
                    break;
                } else {
                    if !(block_like || self.is_block_like(expr)) {
                        self.error_expected("`;`");
                        self.recover_stmt();
                    }
                    let span = self.span_from(stmt_start);
                    stmts.push(self.stmt(StmtKind::Expr { expr, semi: false }, span));
                }
            }
            if self.pos == before {
                self.advance();
            }
        }
        self.expect(tt!['}']);
        Block { stmts, tail, span: self.span_from(start) }
    }

    pub(super) fn parse_let(&mut self) -> StmtId {
        let start = self.start();
        let mutable = self.advance().kind == tt![var];
        let pat = self.parse_pattern();
        let ty = if self.advance_if(tt![:]) { Some(self.parse_type()) } else { None };
        let value = if self.advance_if(tt![=]) { Some(self.parse_expr()) } else { None };
        if !self.expect(tt![;]) {
            self.recover_stmt();
        }
        let span = self.span_from(start);
        self.stmt(StmtKind::Let { mutable, pat, ty, value }, span)
    }
}
