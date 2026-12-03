//! Postfix and primary expressions: calls with optional explicit inference
//! arguments, indexing, field access, unwrapping, paths, struct literals,
//! literals, and every expression that starts with its own token, such as
//! blocks, arrays, builtins, closures and type expressions.

use super::{ParseErrorKind, Parser, Restrictions};
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    pub(super) fn can_take_inferred(&self, expr: ExprId) -> bool {
        matches!(
            self.ast[expr].kind,
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::Field { .. }
        )
    }

    pub(super) fn can_be_struct_ty(&self, expr: ExprId) -> bool {
        match &self.ast[expr].kind {
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType => true,
            ExprKind::Call { callee, .. } => {
                matches!(self.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. })
            }
            _ => false,
        }
    }

    /// Speculatively parses `<args>` followed by `(`. On failure the parser is
    /// rewound and `<` is left to be a comparison.
    pub(super) fn try_inferred_args(&mut self) -> Option<Vec<ExprId>> {
        let snap = self.snapshot();
        self.advance();
        let mut args = Vec::new();
        while !self.at_gt() && !self.at(tt![eof]) {
            args.push(self.expr_r(Restrictions::NO_GT));
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        if (self.attempts == snap.attempts) && self.advance_gt() && self.at(tt!['(']) {
            Some(args)
        } else {
            self.restore(snap);
            None
        }
    }

    pub(super) fn parse_field_name(&mut self) -> FieldName {
        let token = self.token();
        match token.kind {
            tt![ident] => FieldName::Named(self.ident()),
            tt![int_lit] => {
                self.advance();
                let text = self.text(token.span);
                let index = match text.parse::<u32>() {
                    Ok(index) => index,
                    Err(_) => {
                        self.error(ParseErrorKind::InvalidFieldIndex, token.span);
                        0
                    }
                };
                FieldName::Index { index, span: token.span }
            }
            _ => {
                self.error_expected("field name");
                FieldName::Named(Ident {
                    name: self.missing,
                    span: Span::new(token.span.start, token.span.start),
                })
            }
        }
    }

    pub(super) fn parse_args(&mut self) -> Vec<ExprId> {
        self.expect(tt!['(']);
        self.comma_list(tt![')'], |p| p.parse_expr())
    }

    pub(super) fn parse_postfix(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.parse_primary(r);
        loop {
            match self.peek() {
                tt!['('] => {
                    let args = self.parse_args();
                    expr = self.expr(
                        ExprKind::Call { callee: expr, inferred: None, args },
                        self.span_from(start),
                    );
                }
                tt![<] if self.can_take_inferred(expr) => {
                    let Some(inferred) = self.try_inferred_args() else {
                        break;
                    };
                    let args = self.parse_args();
                    let kind = ExprKind::Call { callee: expr, inferred: Some(inferred), args };
                    expr = self.expr(kind, self.span_from(start));
                }
                tt!['['] => {
                    self.advance();
                    let index = self.parse_expr();
                    self.expect(tt![']']);
                    expr = self.expr(ExprKind::Index { base: expr, index }, self.span_from(start));
                }
                tt![.] => {
                    self.advance();
                    let name = self.parse_field_name();
                    expr = self.expr(ExprKind::Field { base: expr, name }, self.span_from(start));
                }
                tt![?.] => {
                    self.advance();
                    let name = self.parse_field_name();
                    expr = self.expr(ExprKind::OptField { base: expr, name }, self.span_from(start));
                }
                tt![!] => {
                    self.advance();
                    expr = self.expr(ExprKind::Unwrap(expr), self.span_from(start));
                }
                tt![::] => {
                    self.advance();
                    let name = self.ident();
                    expr = self.expr(ExprKind::Path { base: expr, name }, self.span_from(start));
                }
                tt!['{'] if !r.no_struct && self.can_be_struct_ty(expr) => {
                    let fields = self.parse_struct_lit_fields();
                    expr = self.expr(ExprKind::StructLit { ty: Some(expr), fields }, self.span_from(start));
                }
                _ => break,
            }
        }
        expr
    }

    pub(super) fn parse_struct_lit_fields(&mut self) -> Vec<FieldInit> {
        self.advance();
        self.comma_list(tt!['}'], |p| {
            if p.at(tt![ident]) && (p.nth(1) == tt![:]) {
                let name = p.ident();
                p.advance();
                let value = p.parse_expr();
                FieldInit::Named { name, value }
            } else {
                FieldInit::Positional(p.parse_expr())
            }
        })
    }

    /// Consumes a literal token and returns its value. The cursor must be on
    /// an integer, float, string, character, `true`, `false` or `null` token.
    pub(super) fn literal_value(&mut self) -> (Lit, Span) {
        let token = self.advance();
        let text = self.text(token.span);
        let lit = match token.kind {
            tt![int_lit] => match parse_int(text) {
                Some(value) => Lit::Int(value),
                None => {
                    self.error(ParseErrorKind::IntTooLarge, token.span);
                    Lit::Int(0)
                }
            },
            tt![float_lit] => {
                let digits: String = text.chars().filter(|&c| c != '_').collect();
                Lit::float(digits.parse::<f64>().unwrap_or(0.0))
            }
            tt![str_lit] => {
                let value = unescape(&text[1..(text.len() - 1)]);
                Lit::Str(self.interner.intern(&value))
            }
            tt![char_lit] => {
                let value = unescape(&text[1..(text.len() - 1)]);
                Lit::Char(value.chars().next().unwrap_or('\0'))
            }
            tt![true] => Lit::Bool(true),
            tt![false] => Lit::Bool(false),
            _ => Lit::Null,
        };
        (lit, token.span)
    }

    pub(super) fn parse_literal(&mut self) -> ExprId {
        let (lit, span) = self.literal_value();
        self.expr(ExprKind::Lit(lit), span)
    }

    pub(super) fn parse_primary(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        match self.peek() {
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] => {
                self.parse_literal()
            }
            tt![ident] => {
                if self.at_label() {
                    let label = self.ident();
                    self.advance();
                    return self.parse_loop(start, Some(label));
                }
                let name = self.ident();
                self.expr(ExprKind::Name(name), name.span)
            }
            tt![Self] => {
                self.advance();
                self.expr(ExprKind::SelfType, self.span_from(start))
            }
            tt!['('] => {
                self.advance();
                if self.at(tt![')']) {
                    self.advance();
                    let span = self.span_from(start);
                    self.error(ParseErrorKind::UnitValue, span);
                    return self.expr(ExprKind::Error, span);
                }
                let inner = self.parse_expr();
                self.expect(tt![')']);
                self.expr(ExprKind::Paren(inner), self.span_from(start))
            }
            tt!['['] => {
                self.advance();
                if self.advance_if(tt![']']) {
                    return self.expr(ExprKind::Array(Vec::new()), self.span_from(start));
                }
                let first = self.parse_expr();
                if self.advance_if(tt![;]) {
                    let len = self.parse_expr();
                    self.expect(tt![']']);
                    return self.expr(ExprKind::ArrayRepeat { elem: first, len }, self.span_from(start));
                }
                let mut elems = vec![first];
                while self.advance_if(tt![,]) {
                    if self.at(tt![']']) {
                        break;
                    }
                    elems.push(self.parse_expr());
                }
                self.expect(tt![']']);
                self.expr(ExprKind::Array(elems), self.span_from(start))
            }
            tt!['{'] => {
                let block = self.parse_block();
                self.expr(ExprKind::Block(block), self.span_from(start))
            }
            tt![.] => {
                self.advance();
                if self.at(tt!['{']) {
                    let fields = self.parse_struct_lit_fields();
                    return self.expr(ExprKind::StructLit { ty: None, fields }, self.span_from(start));
                }
                let name = self.ident();
                self.expr(ExprKind::EnumLit(name), self.span_from(start))
            }
            tt![if] => self.parse_if(),
            tt![match] => self.parse_match(),
            tt![while] | tt![for] | tt![loop] => self.parse_loop(start, None),
            tt![unsafe] => {
                self.advance();
                let block = self.parse_block();
                self.expr(ExprKind::Unsafe(block), self.span_from(start))
            }
            tt![|] => self.parse_closure(),
            tt![return] => {
                self.advance();
                let value = if self.can_start_expr(r) { Some(self.expr_r(r)) } else { None };
                self.expr(ExprKind::Return(value), self.span_from(start))
            }
            tt![break] => {
                self.advance();
                let label = self.parse_label();
                let value = if self.can_start_expr(r) { Some(self.expr_r(r)) } else { None };
                self.expr(ExprKind::Break { label, value }, self.span_from(start))
            }
            tt![continue] => {
                self.advance();
                let label = self.parse_label();
                self.expr(ExprKind::Continue { label }, self.span_from(start))
            }
            tt![builtin] => {
                let token = self.advance();
                let text = self.text(token.span);
                let name = Ident {
                    name: self.interner.intern(&text[1..]),
                    span: token.span,
                };
                let args = self.parse_args();
                self.expr(ExprKind::Builtin { name, args }, self.span_from(start))
            }
            tt![fn] => {
                self.advance();
                self.expect(tt!['(']);
                let params = self.comma_list(tt![')'], |p| p.parse_type());
                let ret = self.parse_ret_type(r);
                self.expr(ExprKind::FnType { params, ret }, self.span_from(start))
            }
            tt![struct] => {
                self.advance();
                let fields = self.parse_field_decls(false);
                self.expr(ExprKind::StructType { fields }, self.span_from(start))
            }
            tt![union] => {
                self.advance();
                let fields = self.parse_field_decls(true);
                self.expr(ExprKind::UnionType { fields }, self.span_from(start))
            }
            tt![enum] => {
                self.advance();
                let backing = self.parse_enum_backing();
                let variants = self.parse_variants();
                self.expr(ExprKind::EnumType { backing, variants }, self.span_from(start))
            }
            tt![type] => {
                self.advance();
                let bounds =
                    if self.advance_if(tt!['(']) { Some(self.comma_list(tt![')'], |p| p.parse_expr())) } else { None };
                self.expr(ExprKind::TypeType { bounds }, self.span_from(start))
            }
            tt![_] => {
                let span = self.advance().span;
                self.error(ParseErrorKind::UnderscoreExpr, span);
                self.expr(ExprKind::Error, span)
            }
            tt![error] => {
                let span = self.advance().span;
                self.expr(ExprKind::Error, span)
            }
            _ => {
                self.error_expected("expression");
                self.error_expr()
            }
        }
    }
}

/// The value of an integer literal the lexer accepted, or `None` if it does
/// not fit in `u64`.
fn parse_int(text: &str) -> Option<u64> {
    let digits: String = text.chars().filter(|&c| c != '_').collect();
    let (radix, body) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, &digits[..]),
    };
    u64::from_str_radix(body, radix).ok()
}

/// Resolves the escapes of a string or char literal body the lexer accepted.
fn unescape(body: &str) -> String {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('0') => out.push('\0'),
            Some('x') => {
                let hex: String = chars.by_ref().take(2).collect();
                let value = u32::from_str_radix(&hex, 16).unwrap_or(0);
                out.push(char::from_u32(value).unwrap_or('\0'));
            }
            Some('u') => {
                chars.next();
                let hex: String = chars.by_ref().take_while(|&c| c != '}').collect();
                let value = u32::from_str_radix(&hex, 16).unwrap_or(0);
                out.push(char::from_u32(value).unwrap_or('\0'));
            }
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}
