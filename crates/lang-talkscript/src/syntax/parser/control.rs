//! Control flow: `if`, `match`, `while`, `for`, `loop`, their conditions and
//! labels, and closures. Conditions are parsed with struct literals
//! disabled so the following `{` opens the body.

use super::{ParseErrorKind, Parser, Restrictions};
use crate::{syntax::ast::*, tt};

impl Parser<'_> {
    pub(super) fn parse_label(&mut self) -> Option<Ident> {
        if self.at(tt![:]) && (self.nth(1) == tt![ident]) {
            self.advance();
            return Some(self.ident());
        }
        None
    }

    pub(super) fn parse_cond(&mut self) -> Cond {
        if self.at(tt![let]) || self.at(tt![var]) {
            let mutable = self.advance().kind == tt![var];
            let pat = self.parse_pattern();
            self.expect(tt![=]);
            let value = self.expr_r(Restrictions::NO_STRUCT);
            return Cond::Let { mutable, pat, value };
        }
        Cond::Expr(self.expr_r(Restrictions::NO_STRUCT))
    }

    pub(super) fn parse_if(&mut self) -> ExprId {
        let start = self.start();
        self.advance();
        let cond = self.parse_cond();
        let then = self.parse_block();
        let otherwise = if self.advance_if(tt![else]) {
            if self.at(tt![if]) {
                Some(self.parse_if())
            } else {
                let block_start = self.start();
                let block = self.parse_block();
                Some(self.expr(ExprKind::Block(block), self.span_from(block_start)))
            }
        } else {
            None
        };
        self.expr(ExprKind::If { cond, then, otherwise }, self.span_from(start))
    }

    pub(super) fn parse_match(&mut self) -> ExprId {
        let start = self.start();
        self.advance();
        let scrutinee = self.expr_r(Restrictions::NO_STRUCT);
        let mut arms = Vec::new();
        if self.expect(tt!['{']) {
            while !self.at(tt!['}']) && !self.at(tt![eof]) {
                let before = self.pos;
                let arm_start = self.start();
                let pat = self.parse_pattern();
                let guard = if self.advance_if(tt![if]) { Some(self.parse_expr()) } else { None };
                self.expect(tt![=>]);
                let body = if self.at(tt!['{']) {
                    let block_start = self.start();
                    let block = self.parse_block();
                    self.expr(ExprKind::Block(block), self.span_from(block_start))
                } else {
                    self.parse_expr()
                };
                arms.push(MatchArm { pat, guard, body, span: self.span_from(arm_start) });
                if !self.advance_if(tt![,]) && !self.at(tt!['}']) && !self.is_block_like(body) {
                    self.error_expected("`,`");
                    self.recover_stmt();
                }
                if self.pos == before {
                    self.advance();
                }
            }
            self.expect(tt!['}']);
        }
        self.expr(ExprKind::Match { scrutinee, arms }, self.span_from(start))
    }

    pub(super) fn parse_loop(&mut self, start: u32, label: Option<Ident>) -> ExprId {
        let kind = match self.peek() {
            tt![while] => {
                self.advance();
                let cond = self.parse_cond();
                let body = self.parse_block();
                ExprKind::While { label, cond, body }
            }
            tt![for] => {
                self.advance();
                let pat = self.parse_pattern();
                self.expect(tt![in]);
                let iter = self.expr_r(Restrictions::NO_STRUCT);
                let body = self.parse_block();
                ExprKind::For { label, pat, iter, body }
            }
            _ => {
                self.advance();
                let body = self.parse_block();
                ExprKind::Loop { label, body }
            }
        };
        self.expr(kind, self.span_from(start))
    }

    pub(super) fn parse_closure(&mut self) -> ExprId {
        let start = self.start();
        self.advance();
        let mut params = Vec::new();
        while !self.at(tt![|]) && !self.at(tt![eof]) {
            params.push(self.parse_param(true));
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        self.expect(tt![|]);
        let ret = self.parse_ret_type(Restrictions::NO_STRUCT);
        let body = if ret.is_some() {
            if self.at(tt!['{']) {
                let block_start = self.start();
                let block = self.parse_block();
                self.expr(ExprKind::Block(block), self.span_from(block_start))
            } else {
                let span = self.token().span;
                self.error(ParseErrorKind::ClosureReturnNeedsBlock, span);
                self.parse_expr()
            }
        } else {
            self.parse_expr()
        };
        self.expr(ExprKind::Closure { params, ret, body }, self.span_from(start))
    }
}
