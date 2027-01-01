//! Operator expressions, from assignment (loosest) down to prefix operators,
//! and the origins a reference type may hold. Each precedence level is one
//! method, but for the binary levels between the comparisons and `as`, which
//! `binary_expr` climbs with the levels in `ops`, so adding a binary operator
//! is a table row rather than new parsing code.

use super::{
    Holds, ParseErrorKind, Parser, Restrictions,
    dispatch::{self, Table},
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

    /// The operator `table` has for the token at the cursor. Inside `<...>` a
    /// token that starts with `>` is none, since it may end the list.
    fn operator<T: Copy>(&self, table: &Table<T>, r: Restrictions) -> Option<T> {
        if r.no_gt && self.at_gt() {
            return None;
        }
        dispatch::rule(table, self.peek())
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
            if let Some(op) = self.operator(&ops::COMPOUND, r) {
                self.advance();
                let rhs = self.expr_r(r);
                return self.new_expr(ExprKind::CompoundAssign { op, lhs, rhs }, self.span_from(start));
            }
            lhs
        })
    }

    /// ```text
    /// range_expr = ( '..' | '..=' ) [ or_expr ]
    ///        | or_expr [ ( '..' | '..=' ) [ or_expr ] | ( '..+' | '..+=' ) or_expr ] .
    /// ```
    pub(super) fn range_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        if self.group(Holds::Expr).is_none()
            && let Some(range) = dispatch::rule(&ops::RANGE, self.peek())
        {
            return self.range(start, None, range, r);
        }
        let lhs = self.or_expr(r);
        match dispatch::rule(&ops::RANGE, self.peek()) {
            Some(range) => self.range(start, Some(lhs), range, r),
            None => lhs,
        }
    }

    /// The range that starts with `lhs`, from its operator on.
    fn range(&mut self, start: u32, lhs: Option<ExprId>, range: ops::Range, r: Restrictions) -> ExprId {
        let ops::Range { inclusive, is_count } = range;
        let op = self.advance();
        if is_count && lhs.is_none() {
            self.error(ParseErrorKind::CountWithoutStart(op.kind), op.span);
        }
        let end = if is_count || self.can_start_expr(r) {
            Some(self.or_expr(r))
        } else {
            if inclusive {
                self.error(ParseErrorKind::InclusiveRangeWithoutEnd, op.span);
            }
            None
        };
        let kind = ExprKind::Range { start: lhs, end, is_count, inclusive };
        self.new_expr(kind, self.span_from(start))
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
            if !self.at(tt![not]) || self.group(Holds::Expr).is_some() {
                return self.cmp_expr(r);
            }
            let start = self.start();
            self.advance();
            let operand = self.not_expr(r);
            self.new_expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start))
        })
    }

    /// ```text
    /// cmp_expr = bitor_expr [ ( '==' | '!=' | '<' | '<=' | '>' | '>=' ) bitor_expr | 'is' set ] .
    /// ```
    pub(super) fn cmp_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.binary_expr(r, ops::LOOSEST);
        let mut is_chained = false;
        while let Some(op) = self.operator(&ops::COMPARISON, r) {
            let span = self.advance().span;
            if is_chained {
                self.error(ParseErrorKind::ChainedComparison, span);
            }
            is_chained = true;
            let kind = match op {
                Comparison::Bin(op) => ExprKind::Binary {
                    op,
                    lhs: expr,
                    rhs: self.binary_expr(r, ops::LOOSEST),
                },
                Comparison::Is => ExprKind::Is { lhs: expr, set: self.set(r) },
            };
            expr = self.new_expr(kind, self.span_from(start));
        }
        expr
    }

    /// ```text
    /// set = set_part { '|' set_part } .
    /// ```
    pub(super) fn set(&mut self, r: Restrictions) -> List<SetPart> {
        let at = self.ast.begin::<SetPart>();
        loop {
            let part = self.set_part(r);
            self.ast.push(part);
            if !self.advance_if(tt![|]) {
                return self.ast.finish(at);
            }
        }
    }

    /// ```text
    /// set_part = ( '..' | '..=' ) bitxor_expr | bitxor_expr [ '..' [ bitxor_expr ] | '..=' bitxor_expr ] .
    /// ```
    /// A `|` is always between two parts, so one that computes a bound is in parentheses.
    fn set_part(&mut self, r: Restrictions) -> SetPart {
        let bound = ops::LOOSEST + 1;
        let start = match self.peek() {
            tt![..] | tt![..=] => None,
            _ => Some(self.binary_expr(r, bound)),
        };
        let op = self.token();
        let inclusive = match (op.kind, start) {
            (tt![..], _) => false,
            (tt![..=], _) => true,
            (_, Some(one)) => return SetPart::One(one),
            (_, None) => unreachable!("a part with no start is a range"),
        };
        self.advance();
        // A `|` starts the next part, and no closure.
        let has_end = self.can_start_expr(r) && !self.at(tt![|]);
        let end = has_end.then(|| self.binary_expr(r, bound));
        self.check_range(start.is_some(), end.is_some(), inclusive, op.span);
        SetPart::Range { start, end, inclusive }
    }

    /// Reports a range of a set or of a pattern without the end that its operator, at `op`,
    /// needs.
    pub(super) fn check_range(&mut self, has_start: bool, has_end: bool, inclusive: bool, op: Span) {
        match (has_start, has_end) {
            (_, false) if inclusive => self.error(ParseErrorKind::InclusiveRangeWithoutEnd, op),
            (false, false) => self.error(ParseErrorKind::RangeWithoutBounds, op),
            _ => {}
        }
    }

    /// ```text
    /// bitor_expr  = bitxor_expr { '|' bitxor_expr } .
    /// bitxor_expr = bitand_expr { '^' bitand_expr } .
    /// bitand_expr = shift_expr { '&' shift_expr } .
    /// shift_expr  = add_expr { ( '<<' | '>>' | '<<|' ) add_expr } .
    /// add_expr    = mul_expr { ( '+' | '-' | '++' | '+%' | '-%' | '+|' | '-|' ) mul_expr } .
    /// mul_expr    = cast_expr { ( '*' | '/' | '%' | '*%' | '*|' ) cast_expr } .
    /// ```
    /// The operators of `level` and every tighter one: the right side of each
    /// takes only what is tighter than it, so equal levels group to the left.
    fn binary_expr(&mut self, r: Restrictions, level: u8) -> ExprId {
        let start = self.start();
        let mut lhs = self.cast_expr(r);
        while let Some((found, op)) = self.operator(&ops::BINARY, r)
            && (found >= level)
        {
            let token = self.advance();
            // `a ++= b` is `++` then `=`: reported, and read as `a ++ b`.
            if (op == BinOp::Concat) && self.at(tt![=]) {
                let eq = self.advance();
                self.error(ParseErrorKind::ConcatAssign, token.span.to(eq.span));
            }
            let rhs = self.binary_expr(r, found + 1);
            lhs = self.new_expr(ExprKind::Binary { op, lhs, rhs }, self.span_from(start));
        }
        lhs
    }

    /// ```text
    /// cast_expr = result_expr { 'as' result_expr } .
    /// ```
    fn cast_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.result_expr(r);
        while self.advance_if(tt![as]) {
            let ty = self.result_expr(r);
            expr = self.new_expr(ExprKind::Cast { expr, ty }, self.span_from(start));
        }
        expr
    }

    /// ```text
    /// result_expr = prefix_expr [ '!' prefix_expr ] .
    /// ```
    /// There is no `?` here: it is reported, and read as the `!` of a result
    /// when a type follows.
    pub(super) fn result_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut ok = self.prefix_expr(r);
        let mut results = 0;
        while self.at(tt![!]) || self.at(tt![?]) {
            let is_question = self.at(tt![?]);
            let mark = self.advance().span;
            if is_question {
                self.error(ParseErrorKind::PostfixQuestion, mark);
            }
            if !self.can_start_expr(r) {
                return self.new_expr(ExprKind::Error, self.span_from(start));
            }
            let error = self.prefix_expr(r);
            results += 1;
            if results > 1 {
                self.error(ParseErrorKind::ChainedResult, mark);
            }
            ok = self.new_expr(ExprKind::Result { ok, error }, self.span_from(start));
        }
        ok
    }

    /// ```text
    /// prefix_expr = ( '-' | '~' | '?' | '*' [ 'mut' | 'own' ] | ( '&' | '&&' ) [ 'mut' ] [ origin ]
    ///               | 'try' | 'comptime' ) prefix_expr
    ///             | postfix_expr .
    /// ```
    /// The operators are the rows of `ops::PREFIX`, and `ref_expr` for `&`.
    pub(super) fn prefix_expr(&mut self, r: Restrictions) -> ExprId {
        crate::stack::deep(|| {
            if self.group(Holds::Expr).is_some() {
                return self.postfix_expr(r);
            }
            let start = self.start();
            // `!x` is reported and read as `not x`, so the rest still checks.
            if self.at(tt![!]) {
                let span = self.advance().span;
                self.error(ParseErrorKind::BangNot, span);
                let operand = self.prefix_expr(r);
                return self.new_expr(ExprKind::Unary { op: UnOp::Not, operand }, self.span_from(start));
            }
            if self.at(tt![&]) || self.at(tt![&&]) {
                return self.ref_expr(r);
            }
            // `**p` is two `*`: the first is split off, and the second is the
            // operand's own prefix.
            let op = if self.advance_split(tt![*]) {
                UnOp::Deref
            } else {
                let Some(op) = dispatch::rule(&ops::PREFIX, self.peek()) else {
                    return self.postfix_expr(r);
                };
                self.advance();
                match op {
                    UnOp::Deref if self.advance_if(tt![mut]) => UnOp::RawMut,
                    UnOp::Deref if self.advance_if(tt![own]) => UnOp::RawOwn,
                    op => op,
                }
            };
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
        let (mut mutable, mut origin) = (false, None);
        if !self.advance_split(tt![&]) {
            self.advance();
            mutable = self.advance_if(tt![mut]);
            origin = self.at(tt![origin]).then(|| self.origin());
        }
        let operand = self.prefix_expr(r);
        self.new_expr(ExprKind::Ref { mutable, origin, operand }, self.span_from(start))
    }

    /// ```text
    /// origin = ORIGIN { '.' field_name } .
    /// ```
    /// No type starts with `.` and a name, so after `&'w` the fields are the
    /// origin's (spec 3.5.10).
    pub(super) fn origin(&mut self) -> Origin {
        let start = self.start();
        if !self.at(tt![origin]) {
            self.error_expected("origin");
            let name = Ident { name: self.missing, span: Span::new(start, start) };
            return Origin { name, path: List::default(), span: name.span };
        }
        let name = self.advance_name();
        let at = self.ast.begin::<FieldName>();
        self.push_field_names();
        let path = self.ast.finish(at);
        Origin { name, path, span: self.span_from(start) }
    }
}
