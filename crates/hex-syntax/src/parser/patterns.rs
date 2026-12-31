//! Pattern parsing for declarations, `match`, `for`, parameters, and
//! conditions. Patterns mirror construction syntax: struct and union
//! patterns, arrays and slices, union variants by their tag, literals and ranges,
//! or-patterns, and the present-value pattern `p!`. Paths in patterns are
//! stored as expressions so name resolution treats them like any other path.

use super::{Holds, ParseErrorKind, Parser, Restrictions, primary::is_literal};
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
            token => starts_pattern(token) || matches!(token, tt![..] | tt![..=]),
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
                FieldPat::Named { pat, .. } | FieldPat::Comptime { pat, .. } | FieldPat::Positional(pat) => {
                    self.pat_has_mut(*pat)
                }
            }),
            PatKind::Or(pats) | PatKind::Slice(pats) => self.ast.list(*pats).iter().any(|pat| self.pat_has_mut(*pat)),
            PatKind::Present(inner) => self.pat_has_mut(*inner),
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Path(_)
            | PatKind::Range { .. }
            | PatKind::Variant(_)
            | PatKind::Comptime(_)
            | PatKind::Macro(_)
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
        self.refuse_comptime(first);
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
            if self.at(tt![!]) {
                self.refuse_comptime(pat);
            }
            while self.advance_if(tt![!]) {
                let span = self.span_from(start);
                pat = self.new_pat(PatKind::Present(pat), span);
            }
            pat
        })
    }

    /// Reports `pat`, which something is written around, when it is a
    /// `comptime` pattern (spec 9.12.17).
    fn refuse_comptime(&mut self, pat: PatId) {
        let Pat { kind, span } = self.ast[pat];
        let comptime = match kind {
            PatKind::Comptime(_) => true,
            PatKind::Struct { fields, .. } => {
                let fields = self.ast.list(fields);
                fields.iter().any(|field| matches!(field, FieldPat::Comptime { .. }))
            }
            _ => false,
        };
        if comptime {
            self.error(ParseErrorKind::ComptimePattern, span);
        }
    }

    /// ```text
    /// pattern_atom = '_' | 'mut' IDENT | 'comptime' IDENT | '(' pattern ')'
    ///              | '.' IDENT | '.' pat_body
    ///              | path [ pat_body | range_tail ]
    ///              | lit_pat [ range_tail ]
    ///              | ( '..' | '..=' ) bound
    ///              | '[' [ elem_pat { ',' elem_pat } ] ']'
    ///              | macro_call .
    /// ```
    pub(super) fn pattern_atom(&mut self) -> PatId {
        let start = self.start();
        let whole_arm = std::mem::take(&mut self.arm_pattern);
        if let Some(end) = self.group(Holds::Pattern) {
            return self.in_group(end, |p| p.pattern());
        }
        match self.peek() {
            tt![comptime] => {
                let word = self.advance().span;
                if !whole_arm {
                    self.error(ParseErrorKind::ComptimePattern, word);
                }
                let name = self.ident();
                self.new_pat(PatKind::Comptime(name), self.span_from(start))
            }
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
                    self.pat_body(start, None, whole_arm)
                } else {
                    let name = self.ident();
                    self.new_pat(PatKind::Variant(name), self.span_from(start))
                }
            }
            tt!['['] => self.slice_pattern(),
            tt![..] | tt![..=] => self.range_tail(start, None),
            tt![builtin] => {
                let call = self.builtin(Restrictions::NO_STRUCT);
                self.stands(call, Stands::Pattern);
                self.new_pat(PatKind::Macro(call), self.span_from(start))
            }
            tt![Self] => {
                self.advance();
                let ty = self.new_expr(ExprKind::SelfType, self.span_from(start));
                let ty = self.path_tail(start, ty);
                self.path_pattern(start, ty, whole_arm)
            }
            tt![package] | tt![super] => {
                let ty = self.path();
                self.path_pattern(start, ty, whole_arm)
            }
            tt![ident] => {
                if matches!(self.nth(1), tt![::] | tt!['{'] | tt![..] | tt![..=]) {
                    let ty = self.path();
                    self.path_pattern(start, ty, whole_arm)
                } else {
                    let name = self.ident();
                    self.new_pat(PatKind::Bind { name, mutable: false }, self.span_from(start))
                }
            }
            token if is_literal(token) || (token == tt![-]) => {
                let lit = self.lit_pat();
                if self.at_range_pattern() {
                    return self.range_tail(start, Some(lit));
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
            // A `..` before a name is the rest, so no range starts with one here.
            if !p.at(tt![..]) || (p.starts_bound(p.nth(1)) && (p.nth(1) != tt![ident])) {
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
    pub(super) fn path_pattern(&mut self, start: u32, path: ExprId, whole_arm: bool) -> PatId {
        if self.at(tt!['{']) {
            return self.pat_body(start, Some(path), whole_arm);
        }
        if self.at_range_pattern() {
            return self.range_tail(start, Some(path));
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
    fn range_bound(&mut self) -> ExprId {
        match self.peek() {
            tt![ident] | tt![package] | tt![super] => self.path(),
            _ => self.lit_pat(),
        }
    }

    /// Whether a range pattern's operator comes next: `..` or `..=`, or a
    /// counted range's, which `range_tail` reports.
    fn at_range_pattern(&self) -> bool {
        matches!(self.peek(), tt![..] | tt![..=] | tt![..+] | tt![..+=])
    }

    /// ```text
    /// range_tail = '..' [ bound ] | '..=' bound .
    /// bound      = path | lit_pat .
    /// ```
    fn range_tail(&mut self, start: u32, low: Option<ExprId>) -> PatId {
        let token = self.advance();
        // A counted range is an expression only; reported, it is read as
        // the range with the same end, so the rest of the match parses.
        if matches!(token.kind, tt![..+] | tt![..+=]) {
            self.error(ParseErrorKind::CountedRangePattern, token.span);
        }
        let inclusive = matches!(token.kind, tt![..=] | tt![..+=]);
        let high = self.starts_bound(self.peek()).then(|| self.range_bound());
        self.check_range(low.is_some(), high.is_some(), inclusive, token.span);
        self.new_pat(
            PatKind::Range { start: low, end: high, inclusive },
            self.span_from(start),
        )
    }

    /// Whether `token` can start the bound of a range pattern.
    fn starts_bound(&self, token: TokenKind) -> bool {
        matches!(token, tt![ident] | tt![package] | tt![super] | tt![-]) || is_literal(token)
    }

    /// ```text
    /// pat_body  = '{' [ field_pat { ',' field_pat } ] [ [ ',' ] '..' ] '}' .
    /// field_pat = [ 'comptime' ] IDENT ':' pattern | pattern .
    /// ```
    /// `whole_arm` is whether it is the whole pattern of a match arm, where
    /// a field may be `comptime`.
    pub(super) fn pat_body(&mut self, start: u32, ty: Option<ExprId>, whole_arm: bool) -> PatId {
        self.advance();
        let at = self.ast.begin::<FieldPat>();
        let mut rest = false;
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if self.at(tt![..]) && !self.starts_bound(self.nth(1)) {
                self.advance();
                rest = true;
                self.advance_if(tt![,]);
                break;
            }
            let before = self.pos;
            if self.at(tt![comptime]) {
                let tag_start = self.start();
                let word = self.advance().span;
                if !whole_arm {
                    self.error(ParseErrorKind::ComptimePattern, word);
                }
                let name = self.ident();
                let tag = self.new_pat(PatKind::Comptime(name), self.span_from(tag_start));
                self.expect(tt![:]);
                let pat = self.pattern();
                self.ast.push(FieldPat::Comptime { tag, pat });
            } else if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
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
            | tt![-]
            | tt![builtin]
    ) || is_literal(token)
}
