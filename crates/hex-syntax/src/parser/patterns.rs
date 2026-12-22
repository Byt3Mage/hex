//! Pattern parsing for declarations, `match`, `for`, parameters, and
//! conditions. Patterns mirror construction syntax: struct and union
//! patterns, arrays and slices, inferred enum variants, literals and ranges,
//! or-patterns, and the present-value pattern `p!`. Paths in patterns are
//! stored as expressions so name resolution treats them like any other path.

use super::{ParseErrorKind, Parser};
use crate::{ast::*, span::Span, token::TokenKind, tt};

impl Parser<'_> {
    /// Reads a pattern when one starts here and one of `follow` comes after
    /// it, which is what tells a declaration or a binding condition from an
    /// expression (spec 3.5.12). Otherwise nothing is consumed or reported.
    pub(super) fn try_pattern(&mut self, follow: &[TokenKind]) -> Option<PatId> {
        if !self.may_declare(follow) {
            return None;
        }
        let snap = self.snapshot();
        let pat = self.pattern();
        if (self.attempts == snap.attempts) && follow.contains(&self.peek()) {
            return Some(pat);
        }
        self.restore(snap);
        None
    }

    /// Whether the first two tokens leave room for a pattern followed by one
    /// of `follow`, so most expressions are not read twice.
    fn may_declare(&self, follow: &[TokenKind]) -> bool {
        match self.peek() {
            tt![ident] => {
                let next = self.nth(1);
                follow.contains(&next) || matches!(next, tt![::] | tt!['{'] | tt![!] | tt![|] | tt![..] | tt![..=])
            }
            token => starts_pattern(token),
        }
    }

    /// The pattern after a leading `mut`, which makes all its bindings
    /// mutable, so none has a `mut` of its own (spec 9.2.1).
    pub(super) fn mut_pattern(&mut self) -> PatId {
        let pat = self.pattern();
        if self.pat_has_mut(pat) {
            let span = self.ast[pat].span;
            self.error(ParseErrorKind::MutTwice, span);
        }
        pat
    }

    /// Whether a binding of `pat` is written with `mut`.
    pub(super) fn pat_has_mut(&self, pat: PatId) -> bool {
        crate::stack::deep(|| match &self.ast[pat].kind {
            PatKind::Bind { mutable, .. } | PatKind::Rest { mutable, .. } => *mutable,
            PatKind::Struct { fields, .. } => self.ast.list(*fields).iter().any(|field| match field {
                FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => self.pat_has_mut(*pat),
            }),
            PatKind::Or(pats) | PatKind::Slice(pats) => self.ast.list(*pats).iter().any(|pat| self.pat_has_mut(*pat)),
            PatKind::Present(inner) => self.pat_has_mut(*inner),
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Path(_)
            | PatKind::Range { .. }
            | PatKind::EnumVariant(_)
            | PatKind::Error => false,
        })
    }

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
    /// pattern_atom = '_' | 'mut' IDENT | '(' pattern ')'
    ///              | '.' IDENT | '.' pat_body
    ///              | path [ pat_body | range_tail ]
    ///              | lit_pat [ range_tail ]
    ///              | '[' [ elem_pat { ',' elem_pat } ] ']' .
    /// ```
    pub(super) fn pattern_atom(&mut self) -> PatId {
        let start = self.start();
        match self.peek() {
            tt![_] => {
                self.advance();
                self.new_pat(PatKind::Wild, self.span_from(start))
            }
            tt![mut] => {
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
            tt!['['] => self.slice_pattern(),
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
            tt![suffixed] => {
                let span = self.advance().span;
                self.error(ParseErrorKind::NumberSuffix, span);
                self.new_pat(PatKind::Error, span)
            }
            _ => {
                self.error_expected("pattern");
                let at = self.start();
                self.new_pat(PatKind::Error, Span::new(at, at))
            }
        }
    }

    /// ```text
    /// '[' [ elem_pat { ',' elem_pat } ] ']'
    /// elem_pat = pattern | '..' [ [ 'mut' ] IDENT ] .
    /// ```
    fn slice_pattern(&mut self) -> PatId {
        let start = self.start();
        self.advance();
        let mut rests = 0;
        let elems = self.comma_list(tt![']'], |p| {
            if !p.at(tt![..]) {
                return p.pattern();
            }
            let start = p.start();
            p.advance();
            let mutable = p.advance_if(tt![mut]);
            let name = if mutable || p.at(tt![ident]) { Some(p.ident()) } else { None };
            let span = p.span_from(start);
            rests += 1;
            if rests > 1 {
                p.error(ParseErrorKind::SecondRest, span);
            }
            p.new_pat(PatKind::Rest { name, mutable }, span)
        });
        self.new_pat(PatKind::Slice(elems), self.span_from(start))
    }

    /// ```text
    /// path = ( IDENT | 'package' | 'super' | 'Self' ) { '::' ( IDENT | 'super' ) } .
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
            tt![ident] | tt![package] | tt![super] => self.path(),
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

/// Whether `token` can start a `pattern`.
pub(super) fn starts_pattern(token: TokenKind) -> bool {
    matches!(
        token,
        tt![_]
            | tt![mut]
            | tt!['(']
            | tt!['[']
            | tt![.]
            | tt![ident]
            | tt![Self]
            | tt![package]
            | tt![super]
            | tt![int_lit]
            | tt![float_lit]
            | tt![str_lit]
            | tt![char_lit]
            | tt![true]
            | tt![false]
            | tt![null]
            | tt![-]
    )
}
