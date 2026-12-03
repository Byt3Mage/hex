//! Operator expressions, from assignment (loosest) down to prefix operators.
//! Each precedence level is one method; the binary levels between the
//! comparisons and `as` are driven by the tables in `ops`, so adding a
//! binary operator is a table row rather than new parsing code.

use super::{
    ParseErrorKind, Parser, Restrictions,
    ops::{self, Comparison},
};
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    pub(super) fn parse_expr(&mut self) -> ExprId {
        self.expr_r(Restrictions::NONE)
    }

    pub(super) fn expr_r(&mut self, r: Restrictions) -> ExprId {
        self.parse_assign(r)
    }

    /// A type annotation: any expression short of assignment.
    pub(super) fn parse_type(&mut self) -> ExprId {
        self.parse_range(Restrictions::NONE)
    }

    /// The compound-assignment operator at the cursor, from `ops::COMPOUND`.
    pub(super) fn compound_op(&self, r: Restrictions) -> Option<BinOp> {
        ops::compound(self.peek(), r.no_gt)
    }

    pub(super) fn parse_assign(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let lhs = self.parse_range(r);
        if self.advance_if(tt![=]) {
            let rhs = self.parse_assign(r);
            return self.expr(ExprKind::Assign { lhs, rhs }, self.span_from(start));
        }
        if let Some(op) = self.compound_op(r) {
            self.advance();
            let rhs = self.parse_assign(r);
            return self.expr(ExprKind::CompoundAssign { op, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    pub(super) fn can_start_expr(&self, r: Restrictions) -> bool {
        match self.peek() {
            tt!['{'] => !r.no_struct,
            tt![ident]
            | tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![builtin]
            | tt![true]
            | tt![false]
            | tt![null]
            | tt![Self]
            | tt!['(']
            | tt!['[']
            | tt![.]
            | tt![-]
            | tt![~]
            | tt![*]
            | tt![?]
            | tt![&]
            | tt![not]
            | tt![try]
            | tt![comptime]
            | tt![if]
            | tt![match]
            | tt![while]
            | tt![for]
            | tt![loop]
            | tt![unsafe]
            | tt![|]
            | tt![return]
            | tt![break]
            | tt![continue]
            | tt![fn]
            | tt![struct]
            | tt![union]
            | tt![enum]
            | tt![type]
            | tt![error] => true,
            _ => false,
        }
    }

    pub(super) fn parse_range_end(&mut self, r: Restrictions, inclusive: bool, op_span: Span) -> Option<ExprId> {
        if self.can_start_expr(r) {
            return Some(self.parse_or(r));
        }
        if inclusive {
            self.error(ParseErrorKind::InclusiveRangeWithoutEnd, op_span);
        }
        None
    }

    pub(super) fn parse_range(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        if self.at(tt![..]) || self.at(tt![..=]) {
            let op = self.advance();
            let inclusive = op.kind == tt![..=];
            let end = self.parse_range_end(r, inclusive, op.span);
            return self.expr(ExprKind::Range { start: None, end, inclusive }, self.span_from(start));
        }
        let lhs = self.parse_or(r);
        if self.at(tt![..]) || self.at(tt![..=]) {
            let op = self.advance();
            let inclusive = op.kind == tt![..=];
            let end = self.parse_range_end(r, inclusive, op.span);
            return self.expr(
                ExprKind::Range { start: Some(lhs), end, inclusive },
                self.span_from(start),
            );
        }
        lhs
    }

    pub(super) fn parse_or(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.parse_and(r);
        loop {
            if self.advance_if(tt![or]) {
                let rhs = self.parse_and(r);
                lhs = self.expr(ExprKind::Binary { op: BinOp::Or, lhs, rhs }, self.span_from(start));
            } else if self.advance_if(tt![catch]) {
                let binding = if self.at(tt![|]) && (self.nth(1) != tt![|]) {
                    self.advance();
                    let pat = self.parse_pattern_single();
                    self.expect(tt![|]);
                    Some(pat)
                } else {
                    None
                };
                let handler = self.parse_and(r);
                lhs = self.expr(ExprKind::Catch { lhs, binding, handler }, self.span_from(start));
            } else {
                return lhs;
            }
        }
    }

    pub(super) fn parse_and(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.parse_not(r);
        while self.advance_if(tt![and]) {
            let rhs = self.parse_not(r);
            lhs = self.expr(ExprKind::Binary { op: BinOp::And, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    pub(super) fn parse_not(&mut self, r: Restrictions) -> ExprId {
        if !self.at(tt![not]) {
            return self.parse_cmp(r);
        }
        let start = self.start();
        self.advance();
        let operand = self.parse_not(r);
        self.expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start))
    }

    /// The comparison operator at the cursor, from `ops::COMPARISON`.
    pub(super) fn cmp_op(&self, r: Restrictions) -> Option<Comparison> {
        ops::comparison(self.peek(), r.no_gt)
    }

    pub(super) fn comparison(&mut self, op: Comparison, lhs: ExprId, rhs: ExprId, start: u32) -> ExprId {
        let kind = match op {
            Comparison::Bin(op) => ExprKind::Binary { op, lhs, rhs },
            Comparison::Is => ExprKind::Is { lhs, rhs },
        };
        self.expr(kind, self.span_from(start))
    }

    pub(super) fn parse_cmp(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let lhs = self.parse_bin(r, ops::FIRST_BINARY_LEVEL);
        let Some(op) = self.cmp_op(r) else {
            return lhs;
        };
        self.advance();
        let rhs = self.parse_bin(r, ops::FIRST_BINARY_LEVEL);
        let mut expr = self.comparison(op, lhs, rhs, start);
        while let Some(op) = self.cmp_op(r) {
            let span = self.token().span;
            self.error(ParseErrorKind::ChainedComparison, span);
            self.advance();
            let rhs = self.parse_bin(r, ops::FIRST_BINARY_LEVEL);
            expr = self.comparison(op, expr, rhs, start);
        }
        expr
    }

    /// The binary operator at the cursor for `level`, from
    /// `ops::FIRST_BINARY_LEVEL` (`|`, loosest) to `ops::LAST_BINARY_LEVEL`
    /// (`* / %`, tightest).
    pub(super) fn bin_op(&self, level: u8, r: Restrictions) -> Option<BinOp> {
        ops::binary(self.peek(), level, r.no_gt)
    }

    pub(super) fn parse_bin(&mut self, r: Restrictions, level: u8) -> ExprId {
        if level > ops::LAST_BINARY_LEVEL {
            return self.parse_cast(r);
        }
        let start = self.start();
        let mut lhs = self.parse_bin(r, level + 1);
        while let Some(op) = self.bin_op(level, r) {
            self.advance();
            let rhs = self.parse_bin(r, level + 1);
            lhs = self.expr(ExprKind::Binary { op, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    pub(super) fn parse_cast(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.parse_prefix(r);
        while self.advance_if(tt![as]) {
            let ty = self.parse_prefix(r);
            expr = self.expr(ExprKind::Cast { expr, ty }, self.span_from(start));
        }
        expr
    }

    pub(super) fn parse_prefix(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let op = match self.peek() {
            tt![-] => UnOp::Neg,
            tt![~] => UnOp::BitNot,
            tt![?] => UnOp::Optional,
            tt![try] => UnOp::Try,
            tt![comptime] => UnOp::Comptime,
            tt![*] => {
                if self.nth(1) == tt![raw] {
                    self.advance();
                    UnOp::RawPtr
                } else {
                    UnOp::Deref
                }
            }
            tt![&] => match self.nth(1) {
                tt![mut] => {
                    self.advance();
                    UnOp::RefMut
                }
                _ => UnOp::Ref,
            },
            _ => return self.parse_postfix(r),
        };
        self.advance();
        let operand = self.parse_prefix(r);
        self.expr(ExprKind::Unary { op, operand }, self.span_from(start))
    }
}
