//! Control flow: `if`, `match`, `while`, `for`, `loop`, their conditions and
//! labels, and closures. Conditions are parsed with struct literals
//! disabled so the following `{` opens the body.

use super::{ParseErrorKind, Parser, Restrictions};
use crate::{ast::*, span::Span, tt};

impl Parser<'_> {
    /// ```text
    /// [ ':' IDENT ]
    /// ```
    pub(super) fn label(&mut self) -> Option<Ident> {
        if self.at(tt![:]) && (self.nth(1) == tt![ident]) {
            self.advance();
            return Some(self.ident());
        }
        None
    }

    /// ```text
    /// condition = cond_part { ',' cond_part } .
    /// ```
    pub(super) fn condition(&mut self) -> List<Cond> {
        let at = self.ast.begin::<Cond>();
        loop {
            let part = self.cond_part();
            self.ast.push(part);
            if !self.advance_if(tt![,]) || self.at(tt!['{']) {
                break;
            }
        }
        self.ast.finish(at)
    }

    /// ```text
    /// cond_part = [ 'mut' ] pattern ':=' expr_ns | expr_ns .
    /// ```
    /// It is a binding when it starts with `mut`, which starts no
    /// expression, or when the pattern read from its start is followed by
    /// `:=` (spec 3.5.12).
    fn cond_part(&mut self) -> Cond {
        let mutable = self.advance_if(tt![mut]);
        let pat = match mutable {
            true => Some(self.mut_pattern()),
            false => self.try_pattern(&[tt![:=]]),
        };
        let Some(pat) = pat else {
            return Cond::Expr(self.expr_r(Restrictions::NO_STRUCT));
        };
        self.expect(tt![:=]);
        let value = self.expr_r(Restrictions::NO_STRUCT);
        Cond::Bind { mutable, pat, value }
    }

    /// ```text
    /// if_expr = 'if' condition block [ 'else' ( if_expr | block ) ] .
    /// ```
    pub(super) fn if_expr(&mut self) -> ExprId {
        crate::stack::deep(|| {
            let start = self.start();
            self.advance();
            let cond = self.condition();
            let then = self.block();
            let otherwise = if self.advance_if(tt![else]) {
                if self.at(tt![if]) {
                    Some(self.if_expr())
                } else {
                    let block_start = self.start();
                    let block = self.block();
                    Some(self.new_expr(ExprKind::Block(block), self.span_from(block_start)))
                }
            } else {
                None
            };
            self.new_expr(ExprKind::If { cond, then, otherwise }, self.span_from(start))
        })
    }

    /// ```text
    /// match_expr = 'match' expr_ns '{' { match_arm } '}' .
    /// match_arm  = pattern [ 'if' expr ] '=>' ( block_like [ ',' ] | expr ( ',' | before '}' ) ) .
    /// ```
    pub(super) fn match_expr(&mut self) -> ExprId {
        let start = self.start();
        self.advance();
        let scrutinee = self.expr_r(Restrictions::NO_STRUCT);
        let at = self.ast.begin::<MatchArm>();
        if self.expect(tt!['{']) {
            let errors = self.errors.len();
            while !self.at(tt!['}']) && !self.at(tt![eof]) {
                let before = self.pos;
                let arm_start = self.start();
                self.arm_pattern = true;
                let pat = self.pattern();
                self.arm_pattern = false;
                let guard = if self.advance_if(tt![if]) { Some(self.expr()) } else { None };
                self.expect(tt![=>]);
                // A block-like body ends at its closing brace, as a statement
                // does, and needs no `,`; any other body needs one unless it
                // is the last arm.
                let block_like = self.at_block_like();
                let body = if block_like { self.block_like() } else { self.expr() };
                let span = self.span_from(arm_start);
                self.ast.push(MatchArm { pat, guard, body, span });
                if !self.advance_if(tt![,]) && !self.at(tt!['}']) && !block_like {
                    self.error_expected("`,`");
                    self.recover_stmt();
                }
                if self.pos == before {
                    self.advance();
                }
            }
            // Recovery may have skipped arms, so the arms kept are not all
            // the match has: one more arm, an error, stands for the rest,
            // and the match is not reported again as missing values.
            if self.errors.len() > errors {
                let at = self.start();
                let span = Span::new(at, at);
                let pat = self.new_pat(PatKind::Error, span);
                let body = self.new_expr(ExprKind::Error, span);
                self.ast.push(MatchArm { pat, guard: None, body, span });
            }
            self.expect(tt!['}']);
        }
        let arms = self.ast.finish(at);
        self.new_expr(ExprKind::Match { scrutinee, arms }, self.span_from(start))
    }

    /// ```text
    /// loop_expr = [ IDENT ':' ] ( 'while' condition block | 'for' pattern 'in' expr_ns block | 'loop' block ) .
    /// ```
    pub(super) fn loop_expr(&mut self, start: u32, label: Option<Ident>) -> ExprId {
        let kind = match self.peek() {
            tt![while] => {
                self.advance();
                let cond = self.condition();
                let body = self.block();
                ExprKind::While { label, cond, body }
            }
            tt![for] => {
                self.advance();
                let pat = self.pattern();
                self.expect(tt![in]);
                let iter = self.expr_r(Restrictions::NO_STRUCT);
                let body = self.block();
                ExprKind::For { label, pat, iter, body }
            }
            _ => {
                self.advance();
                let body = self.block();
                ExprKind::Loop { label, body }
            }
        };
        self.new_expr(kind, self.span_from(start))
    }

    /// ```text
    /// closure = [ 'move' ] ( '||' | '|' [ closure_param { ',' closure_param } ] '|' )
    ///           ( ':' prefix_expr_ns block | expr ) .
    /// ```
    pub(super) fn closure(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let moves = self.advance_if(tt![move]);
        if !self.at(tt![|]) && !self.at(tt![||]) {
            self.error_expected("`|`");
            return self.error_expr();
        }
        // `||` is an empty parameter list in one token.
        let empty = self.at(tt![||]);
        self.advance();
        let at = self.ast.begin::<Param>();
        while !empty && !self.at(tt![|]) && !self.at(tt![eof]) {
            let value = self.param(true);
            self.ast.push(value);
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        let params = self.ast.finish(at);
        if !empty {
            self.expect(tt![|]);
        }
        let ret = self.ret_type(Restrictions::NO_STRUCT);
        let body = if ret.is_some() {
            if self.at(tt!['{']) {
                let block_start = self.start();
                let block = self.block();
                self.new_expr(ExprKind::Block(block), self.span_from(block_start))
            } else {
                let span = self.token().span;
                self.error(ParseErrorKind::ClosureReturnNeedsBlock, span);
                self.expr()
            }
        } else {
            self.expr_r(r)
        };
        self.new_expr(ExprKind::Closure { moves, params, ret, body }, self.span_from(start))
    }
}
