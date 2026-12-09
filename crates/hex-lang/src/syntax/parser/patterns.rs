//! Pattern parsing for `let`, `match`, `for`, parameters and conditions.
//! Patterns mirror construction syntax: struct and union patterns, inferred
//! enum variants, literals and ranges, or-patterns and the present-value
//! pattern `p!`. Paths in patterns are stored as expressions so name
//! resolution treats them like any other path.

use super::{ParseErrorKind, Parser};
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    /// ```text
    /// pattern = pattern_single { '|' pattern_single } .
    /// ```
    pub(super) fn pattern(&mut self) -> PatId {
        let start = self.start();
        let first = self.pattern_single();
        if !self.at(tt![|]) {
            return first;
        }
        let at = self.ast.begin::<PatId>();
        self.ast.push(first);
        while self.advance_if(tt![|]) {
            let value = self.pattern_single();
            self.ast.push(value);
        }
        let alternatives = self.ast.finish(at);
        let span = self.span_from(start);
        self.new_pat(PatKind::Or(alternatives), span)
    }

    /// ```text
    /// pattern_single = pattern_atom { '!' } .
    /// ```
    ///
    /// A pattern without top-level `|`, with any number of postfix `!`.
    pub(super) fn pattern_single(&mut self) -> PatId {
        crate::stack::deep(|| {
            let start = self.start();
            let mut pat = self.pattern_atom();
            while self.advance_if(tt![!]) {
                let span = self.span_from(start);
                pat = self.new_pat(PatKind::Present(pat), span);
            }
            pat
        })
    }

    /// ```text
    /// pattern_atom = '_' | 'var' IDENT | '(' pattern ')'
    ///              | '.' IDENT | '.' pat_body
    ///              | path [ pat_body | range_tail ]
    ///              | lit_pat [ range_tail ] .
    /// ```
    pub(super) fn pattern_atom(&mut self) -> PatId {
        let start = self.start();
        match self.peek() {
            tt![_] => {
                self.advance();
                self.new_pat(PatKind::Wild, self.span_from(start))
            }
            tt![var] => {
                self.advance();
                let name = self.ident();
                self.new_pat(PatKind::Bind { name, mutable: true }, self.span_from(start))
            }
            tt!['('] => {
                self.advance();
                let inner = self.pattern();
                self.expect(tt![')']);
                inner
            }
            tt![.] => {
                self.advance();
                if self.at(tt!['{']) {
                    self.pat_body(start, None)
                } else {
                    let name = self.ident();
                    self.new_pat(PatKind::EnumVariant(name), self.span_from(start))
                }
            }
            tt![Self] => {
                self.advance();
                let ty = self.new_expr(ExprKind::SelfType, self.span_from(start));
                let ty = self.path_tail(start, ty);
                self.path_pattern(start, ty)
            }
            tt![package] | tt![super] => {
                let ty = self.path();
                self.path_pattern(start, ty)
            }
            tt![ident] => {
                if matches!(self.nth(1), tt![::] | tt!['{'] | tt![..] | tt![..=]) {
                    let ty = self.path();
                    self.path_pattern(start, ty)
                } else {
                    let name = self.ident();
                    self.new_pat(PatKind::Bind { name, mutable: false }, self.span_from(start))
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
                let lit = self.lit_pat();
                if self.at_range_pattern() {
                    return self.range_tail(start, lit);
                }
                self.new_pat(PatKind::Lit(lit), self.span_from(start))
            }
            _ => {
                self.error_expected("pattern");
                let at = self.start();
                self.new_pat(PatKind::Error, Span::new(at, at))
            }
        }
    }

    /// ```text
    /// path = ( IDENT | 'package' | 'super' | 'Self' ) { '::' IDENT } .
    /// ```
    ///
    /// `name (:: name)*` as a path expression.
    pub(super) fn path(&mut self) -> ExprId {
        let start = self.start();
        let name = self.path_ident();
        let base = self.new_expr(ExprKind::Name(name), name.span);
        self.path_tail(start, base)
    }

    /// ```text
    /// { '::' IDENT }
    /// ```
    pub(super) fn path_tail(&mut self, start: u32, mut base: ExprId) -> ExprId {
        while self.advance_if(tt![::]) {
            let name = self.path_ident();
            base = self.new_expr(ExprKind::Path { base, name }, self.span_from(start));
        }
        base
    }

    /// ```text
    /// path [ pat_body | range_tail ]
    /// ```
    pub(super) fn path_pattern(&mut self, start: u32, path: ExprId) -> PatId {
        if self.at(tt!['{']) {
            return self.pat_body(start, Some(path));
        }
        if self.at_range_pattern() {
            return self.range_tail(start, path);
        }
        if let ExprKind::Name(name) = self.ast[path].kind {
            return self.new_pat(PatKind::Bind { name, mutable: false }, name.span);
        }
        self.new_pat(PatKind::Path(path), self.span_from(start))
    }

    /// ```text
    /// lit_pat = literal | '-' ( INT | FLOAT ) .
    /// ```
    pub(super) fn lit_pat(&mut self) -> ExprId {
        let start = self.start();
        if self.advance_if(tt![-]) {
            let operand = if matches!(self.peek(), tt![int_lit] | tt![float_lit]) {
                self.literal()
            } else {
                self.error_expected("numeric literal");
                self.error_expr()
            };
            return self.new_expr(ExprKind::Unary { op: UnOp::Neg, operand }, self.span_from(start));
        }
        self.literal()
    }

    /// ```text
    /// path | lit_pat
    /// ```
    ///
    /// A range bound: a literal, a negated number or a path.
    pub(super) fn range_bound(&mut self) -> ExprId {
        match self.peek() {
            tt![ident] => self.path(),
            tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![true]
            | tt![false]
            | tt![null]
            | tt![-] => self.lit_pat(),
            _ => {
                self.error_expected("range bound");
                self.error_expr()
            }
        }
    }

    /// Whether a range pattern's operator comes next: `..` or `..=`, or a
    /// counted range's, which `range_tail` reports.
    fn at_range_pattern(&self) -> bool {
        matches!(self.peek(), tt![..] | tt![..=] | tt![..+] | tt![..+=])
    }

    /// ```text
    /// range_tail = ( '..' | '..=' ) ( path | lit_pat ) .
    /// ```
    pub(super) fn range_tail(&mut self, start: u32, lo: ExprId) -> PatId {
        let token = self.advance();
        // A counted range is an expression only; reported, it is read as
        // the range with the same end, so the rest of the match parses.
        if matches!(token.kind, tt![..+] | tt![..+=]) {
            self.error(ParseErrorKind::CountedRangePattern, token.span);
        }
        let inclusive = matches!(token.kind, tt![..=] | tt![..+=]);
        let hi = self.range_bound();
        self.new_pat(PatKind::Range { start: lo, end: hi, inclusive }, self.span_from(start))
    }

    /// ```text
    /// pat_body  = '{' [ field_pat { ',' field_pat } ] [ [ ',' ] '..' ] '}' .
    /// field_pat = IDENT ':' pattern | pattern .
    /// ```
    pub(super) fn pat_body(&mut self, start: u32, ty: Option<ExprId>) -> PatId {
        self.advance();
        let at = self.ast.begin::<FieldPat>();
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
                let pat = self.pattern();
                let value = FieldPat::Named { name, pat };
                self.ast.push(value);
            } else {
                let value = FieldPat::Positional(self.pattern());
                self.ast.push(value);
            }
            if !self.advance_if(tt![,]) || (self.pos == before) {
                break;
            }
        }
        let fields = self.ast.finish(at);
        self.expect(tt!['}']);
        self.new_pat(PatKind::Struct { ty, fields, rest }, self.span_from(start))
    }
}
