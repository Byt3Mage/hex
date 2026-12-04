//! Pattern parsing for `let`, `match`, `for`, parameters and conditions.
//! Patterns mirror construction syntax: struct and union patterns, inferred
//! enum variants, literals and ranges, or-patterns and the present-value
//! pattern `p!`. Paths in patterns are stored as expressions so name
//! resolution treats them like any other path.

use super::Parser;
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    pub(super) fn parse_pattern(&mut self) -> PatId {
        let start = self.start();
        let first = self.parse_pattern_single();
        if !self.at(tt![|]) {
            return first;
        }
        let mut alternatives = vec![first];
        while self.advance_if(tt![|]) {
            alternatives.push(self.parse_pattern_single());
        }
        let span = self.span_from(start);
        self.pat(PatKind::Or(alternatives), span)
    }

    /// A pattern without top-level `|`, with any number of postfix `!`.
    pub(super) fn parse_pattern_single(&mut self) -> PatId {
        let start = self.start();
        let mut pat = self.parse_pattern_atom();
        while self.advance_if(tt![!]) {
            let span = self.span_from(start);
            pat = self.pat(PatKind::Present(pat), span);
        }
        pat
    }

    pub(super) fn parse_pattern_atom(&mut self) -> PatId {
        let start = self.start();
        match self.peek() {
            tt![_] => {
                self.advance();
                self.pat(PatKind::Wild, self.span_from(start))
            }
            tt![var] => {
                self.advance();
                let name = self.ident();
                self.pat(PatKind::Bind { name, mutable: true }, self.span_from(start))
            }
            tt!['('] => {
                self.advance();
                let inner = self.parse_pattern();
                self.expect(tt![')']);
                inner
            }
            tt![.] => {
                self.advance();
                if self.at(tt!['{']) {
                    self.parse_struct_pattern(start, None)
                } else {
                    let name = self.ident();
                    self.pat(PatKind::EnumVariant(name), self.span_from(start))
                }
            }
            tt![Self] => {
                self.advance();
                let ty = self.expr(ExprKind::SelfType, self.span_from(start));
                let ty = self.parse_path_tail(start, ty);
                self.parse_pattern_after_path(start, ty)
            }
            tt![ident] => {
                if matches!(self.nth(1), tt![::] | tt!['{'] | tt![..] | tt![..=]) {
                    let ty = self.parse_pattern_path();
                    self.parse_pattern_after_path(start, ty)
                } else {
                    let name = self.ident();
                    self.pat(PatKind::Bind { name, mutable: false }, self.span_from(start))
                }
            }
            tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![true]
            | tt![false]
            | tt![null]
            | tt![-] => {
                let lit = self.parse_pattern_lit();
                if self.at(tt![..]) || self.at(tt![..=]) {
                    return self.parse_pattern_range(start, lit);
                }
                self.pat(PatKind::Lit(lit), self.span_from(start))
            }
            _ => {
                self.error_expected("pattern");
                let at = self.start();
                self.pat(PatKind::Error, Span::new(at, at))
            }
        }
    }

    /// `name (:: name)*` as a path expression.
    pub(super) fn parse_pattern_path(&mut self) -> ExprId {
        let start = self.start();
        let name = self.ident();
        let base = self.expr(ExprKind::Name(name), name.span);
        self.parse_path_tail(start, base)
    }

    pub(super) fn parse_path_tail(&mut self, start: u32, mut base: ExprId) -> ExprId {
        while self.advance_if(tt![::]) {
            let name = self.ident();
            base = self.expr(ExprKind::Path { base, name }, self.span_from(start));
        }
        base
    }

    pub(super) fn parse_pattern_after_path(&mut self, start: u32, path: ExprId) -> PatId {
        if self.at(tt!['{']) {
            return self.parse_struct_pattern(start, Some(path));
        }
        if self.at(tt![..]) || self.at(tt![..=]) {
            return self.parse_pattern_range(start, path);
        }
        if let ExprKind::Name(name) = self.ast[path].kind {
            return self.pat(PatKind::Bind { name, mutable: false }, name.span);
        }
        self.pat(PatKind::Path(path), self.span_from(start))
    }

    pub(super) fn parse_pattern_lit(&mut self) -> ExprId {
        let start = self.start();
        if self.advance_if(tt![-]) {
            let operand = if matches!(self.peek(), tt![int_lit] | tt![float_lit]) {
                self.parse_literal()
            } else {
                self.error_expected("numeric literal");
                self.error_expr()
            };
            return self.expr(ExprKind::Unary { op: UnOp::Neg, operand }, self.span_from(start));
        }
        self.parse_literal()
    }

    /// A range bound: a literal, a negated number or a path.
    pub(super) fn parse_pattern_bound(&mut self) -> ExprId {
        match self.peek() {
            tt![ident] => self.parse_pattern_path(),
            tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![true]
            | tt![false]
            | tt![null]
            | tt![-] => self.parse_pattern_lit(),
            _ => {
                self.error_expected("range bound");
                self.error_expr()
            }
        }
    }

    pub(super) fn parse_pattern_range(&mut self, start: u32, lo: ExprId) -> PatId {
        let inclusive = self.advance().kind == tt![..=];
        let hi = self.parse_pattern_bound();
        self.pat(PatKind::Range { start: lo, end: hi, inclusive }, self.span_from(start))
    }

    pub(super) fn parse_struct_pattern(&mut self, start: u32, ty: Option<ExprId>) -> PatId {
        self.advance();
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if self.advance_if(tt![..]) {
                rest = true;
                self.advance_if(tt![,]);
                break;
            }
            let before = self.pos;
            if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
                let name = self.ident();
                self.advance();
                let pat = self.parse_pattern();
                fields.push(FieldPat::Named { name, pat });
            } else {
                fields.push(FieldPat::Positional(self.parse_pattern()));
            }
            if !self.advance_if(tt![,]) || (self.pos == before) {
                break;
            }
        }
        self.expect(tt!['}']);
        self.pat(PatKind::Struct { ty, fields, rest }, self.span_from(start))
    }
}
