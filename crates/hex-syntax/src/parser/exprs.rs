//! Operator expressions, from assignment (loosest) down to prefix operators.
//! Each precedence level is one method; the binary levels between the
//! comparisons and `as` are driven by the tables in `ops`, so adding a
//! binary operator is a table row rather than new parsing code.

use super::{
    ParseErrorKind, Parser, Restrictions,
    ops::{self, Comparison},
};
use crate::{ast::*, span::Span, tt};

impl Parser<'_> {
    /// ```text
    /// expr = range_expr [ ( '=' | COMPOUND_OP ) expr ] .
    /// ```
    pub(super) fn expr(&mut self) -> ExprId {
        self.expr_r(Restrictions::NONE)
    }

    /// ```text
    /// type = range_expr .
    /// ```
    ///
    /// A type annotation: any expression short of assignment.
    pub(super) fn ty(&mut self) -> ExprId {
        self.range_expr(Restrictions::NONE)
    }

    /// The compound-assignment operator at the cursor, from `ops::COMPOUND`.
    pub(super) fn compound_op(&self, r: Restrictions) -> Option<BinOp> {
        ops::compound(self.peek(), r.no_gt)
    }

    /// ```text
    /// expr = range_expr [ ( '=' | COMPOUND_OP ) expr ] .
    /// ```
    pub(super) fn expr_r(&mut self, r: Restrictions) -> ExprId {
        crate::stack::deep(|| {
            let start = self.start();
            let lhs = self.range_expr(r);
            if self.advance_if(tt![=]) {
                let rhs = self.expr_r(r);
                return self.new_expr(ExprKind::Assign { lhs, rhs }, self.span_from(start));
            }
            if let Some(op) = self.compound_op(r) {
                self.advance();
                let rhs = self.expr_r(r);
                return self.new_expr(ExprKind::CompoundAssign { op, lhs, rhs }, self.span_from(start));
            }
            lhs
        })
    }

    /// ```text
    /// [ or_expr ]
    /// ```
    pub(super) fn range_end(&mut self, r: Restrictions, inclusive: bool, op_span: Span) -> Option<ExprId> {
        if self.can_start_expr(r) {
            return Some(self.or_expr(r));
        }
        if inclusive {
            self.error(ParseErrorKind::InclusiveRangeWithoutEnd, op_span);
        }
        None
    }

    /// ```text
    /// range_expr = ( '..' | '..=' ) [ or_expr ]
    ///        | or_expr [ ( '..' | '..=' ) [ or_expr ] | ( '..+' | '..+=' ) or_expr ] .
    /// ```
    pub(super) fn range_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();

        // Parse range as prefix (.., ..=)
        if let Some((inclusive, is_count)) = ops::range_op(self.peek()) {
            let op = self.advance();
            if is_count {
                self.error(ParseErrorKind::CountWithoutStart(op.kind), op.span);
            }
            let end = self.range_end(r, inclusive, op.span);
            return self.new_expr(
                ExprKind::Range { start: None, end, is_count, inclusive },
                self.span_from(start),
            );
        }

        // Parse range as infix
        let lhs = self.or_expr(r);

        if let Some((inclusive, is_count)) = ops::range_op(self.peek()) {
            let op = self.advance();
            let end = if is_count { Some(self.or_expr(r)) } else { self.range_end(r, inclusive, op.span) };
            return self.new_expr(
                ExprKind::Range { start: Some(lhs), end, is_count, inclusive },
                self.span_from(start),
            );
        }

        lhs
    }

    /// ```text
    /// or_expr = and_expr { 'or' and_expr | 'catch' [ '|' pattern_single '|' ] and_expr } .
    /// ```
    pub(super) fn or_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.and_expr(r);
        loop {
            if self.advance_logic(tt![or], tt![||]) {
                let rhs = self.and_expr(r);
                lhs = self.new_expr(ExprKind::Binary { op: BinOp::Or, lhs, rhs }, self.span_from(start));
            } else if self.advance_if(tt![catch]) {
                let binding = if self.at(tt![|]) {
                    self.advance();
                    let pat = self.pattern_single();
                    self.expect(tt![|]);
                    Some(pat)
                } else {
                    None
                };
                let handler = self.and_expr(r);
                lhs = self.new_expr(ExprKind::Catch { lhs, binding, handler }, self.span_from(start));
            } else {
                return lhs;
            }
        }
    }

    /// ```text
    /// and_expr = not_expr { 'and' not_expr } .
    /// ```
    pub(super) fn and_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut lhs = self.not_expr(r);
        while self.advance_logic(tt![and], tt![&&]) {
            let rhs = self.not_expr(r);
            lhs = self.new_expr(ExprKind::Binary { op: BinOp::And, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    /// ```text
    /// not_expr = 'not' not_expr | cmp_expr .
    /// ```
    pub(super) fn not_expr(&mut self, r: Restrictions) -> ExprId {
        crate::stack::deep(|| {
            if !self.at(tt![not]) {
                return self.cmp_expr(r);
            }
            let start = self.start();
            self.advance();
            let operand = self.not_expr(r);
            self.new_expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start))
        })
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
        self.new_expr(kind, self.span_from(start))
    }

    /// ```text
    /// cmp_expr = bitor_expr [ ( '==' | '!=' | '<' | '<=' | '>' | '>=' | 'is' ) bitor_expr ] .
    /// ```
    pub(super) fn cmp_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let lhs = self.binary_expr(r, ops::FIRST_BINARY_LEVEL);
        let Some(op) = self.cmp_op(r) else {
            return lhs;
        };
        self.advance();
        let rhs = self.binary_expr(r, ops::FIRST_BINARY_LEVEL);
        let mut expr = self.comparison(op, lhs, rhs, start);
        while let Some(op) = self.cmp_op(r) {
            let span = self.token().span;
            self.error(ParseErrorKind::ChainedComparison, span);
            self.advance();
            let rhs = self.binary_expr(r, ops::FIRST_BINARY_LEVEL);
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

    /// ```text
    /// bitor_expr  = bitxor_expr { '|' bitxor_expr } .
    /// bitxor_expr = bitand_expr { '^' bitand_expr } .
    /// bitand_expr = shift_expr { '&' shift_expr } .
    /// shift_expr  = add_expr { ( '<<' | '>>' | '<<|' ) add_expr } .
    /// add_expr    = mul_expr { ( '+' | '-' | '++' | '+%' | '-%' | '+|' | '-|' ) mul_expr } .
    /// mul_expr    = cast_expr { ( '*' | '/' | '%' | '*%' | '*|' ) cast_expr } .
    /// ```
    pub(super) fn binary_expr(&mut self, r: Restrictions, level: u8) -> ExprId {
        if level > ops::LAST_BINARY_LEVEL {
            return self.cast_expr(r);
        }
        let start = self.start();
        let mut lhs = self.binary_expr(r, level + 1);
        while let Some(op) = self.bin_op(level, r) {
            let token = self.advance();
            // `a ++= b` is `++` then `=`: reported, and read as `a ++ b`.
            if (op == BinOp::Concat) && self.at(tt![=]) {
                let eq = self.advance();
                self.error(ParseErrorKind::ConcatAssign, token.span.to(eq.span));
            }
            let rhs = self.binary_expr(r, level + 1);
            lhs = self.new_expr(ExprKind::Binary { op, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    /// ```text
    /// cast_expr = prefix_expr { 'as' prefix_expr } .
    /// ```
    pub(super) fn cast_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.prefix_expr(r);
        while self.advance_if(tt![as]) {
            let ty = self.prefix_expr(r);
            expr = self.new_expr(ExprKind::Cast { expr, ty }, self.span_from(start));
        }
        expr
    }

    /// ```text
    /// prefix_expr = ( '-' | '~' | '?' | '*' | '*' 'mut' | ( '&' | '&&' ) [ 'mut' ] [ origin ]
    ///               | 'try' | 'comptime' ) prefix_expr
    ///             | postfix_expr .
    /// ```
    /// The operators are the rows of `ops::PREFIX`, and `ref_expr` for `&`.
    pub(super) fn prefix_expr(&mut self, r: Restrictions) -> ExprId {
        crate::stack::deep(|| {
            let start = self.start();
            // `!x` is reported and read as `not x`, so the rest still checks.
            if self.at(tt![!]) {
                let span = self.token().span;
                self.error(ParseErrorKind::BangNot, span);
                self.advance();
                let operand = self.prefix_expr(r);
                return self.new_expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start));
            }
            if self.at(tt![&]) || self.at(tt![&&]) {
                return self.ref_expr(r);
            }
            // `**p` is two `*`: the first is split off, and the second, with
            // the `mut` that may follow it, is the operand's own prefix.
            if self.at(tt![**]) {
                self.split_star();
                let operand = self.prefix_expr(r);
                return self.new_expr(ExprKind::Unary { op: UnOp::Deref, operand }, self.span_from(start));
            }
            let Some((op, tokens)) = ops::prefix(self.peek(), self.nth(1)) else {
                return self.postfix_expr(r);
            };
            for _ in 0..tokens {
                self.advance();
            }
            let operand = self.prefix_expr(r);
            self.new_expr(ExprKind::Unary { op, operand }, self.span_from(start))
        })
    }

    /// ```text
    /// ( '&' | '&&' ) [ 'mut' ] [ origin ] prefix_expr
    /// ```
    /// `&&` is two `&`, so `&&x` is a reference to a reference: the outer `&`
    /// is split off, and the inner one, with its `mut` and origin, is the
    /// operand's own prefix.
    fn ref_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        if self.at(tt![&&]) {
            self.split_amp();
            let operand = self.prefix_expr(r);
            let kind = ExprKind::Ref { mutable: false, origin: None, operand };
            return self.new_expr(kind, self.span_from(start));
        }
        self.advance();
        let mutable = self.advance_if(tt![mut]);
        let origin = self.at_ref_origin().then(|| self.origin());
        let operand = self.prefix_expr(r);
        self.new_expr(ExprKind::Ref { mutable, origin, operand }, self.span_from(start))
    }
}
