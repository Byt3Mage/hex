//! `quote { ... }`: the code that a macro gives, which becomes calls here that put it
//! together.
//!
//! ```text
//! quote { impl Named for $ty { $for f in fields.iter() { ... } } }
//! ```
//!
//! becomes a block:
//!
//! ```text
//! {
//!     scope# := core#::macros::Quote::scope(0);
//!     mut quote# := core#::macros::Quote::new(scope#);
//!     quote#.text(7, 22);
//!     quote#.put(ty, 23, 26);
//!     quote#.text(26, 28);
//!     for f in fields.iter() { ... }
//!     quote#.text(59, 61);
//!     quote#.tokens()
//! }
//! ```
//!
//! So what stands after a `$` is ordinary code, which is checked as any other is. The
//! numbers are where each run of tokens is in the file, and where each `$` is. A quote in
//! what another puts in is given the `scope#` of that one in place of the 0, since its names
//! may be those that the other declares.
//!
//! A quote may hold any tokens whose brackets match. What they mean depends on where they are
//! put, so they are only parsed there.

use super::{ParseErrorKind, Parser, Restrictions};
use crate::{ast::*, span::Span, tt};

/// The name of `core` in what a quote becomes. As every name that ends in `#`, it is one
/// that no program can write.
pub const CORE: &str = "core#";

const QUOTE: &str = "quote#";
const SCOPE: &str = "scope#";

impl Parser<'_> {
    /// ```text
    /// quote  = 'quote' '{' { TOKEN | insert } '}' .
    /// insert = '$' IDENT | '$' '(' expr ')'
    ///        | '$' 'for' pattern 'in' expr_ns '{' { TOKEN | insert } '}'
    ///        | '$' 'if' condition '{' { TOKEN | insert } '}'
    ///          [ '$' 'else' '{' { TOKEN | insert } '}' ] .
    /// ```
    pub(super) fn quote(&mut self) -> ExprId {
        let start = self.start();
        self.advance();
        let open = self.token().span;
        let Some(end) = self.bracketed() else {
            self.skip_to(self.tokens.len() - 1);
            return self.new_expr(ExprKind::Error, self.span_from(start));
        };
        let stmts = self.ast.begin::<StmtId>();
        let outer = match self.in_quote {
            Some(around) => self.hidden_name(SCOPE, around),
            None => self.new_expr(ExprKind::Lit(Lit::Int(0)), open),
        };
        let scope = self.quote_fn("scope", &[outer], open);
        self.quote_decl(SCOPE, false, scope, open);
        let scope = self.hidden_name(SCOPE, open);
        let made = self.quote_fn("new", &[scope], open);
        self.quote_decl(QUOTE, true, made, open);
        self.advance();
        let around = self.in_quote.replace(open);
        self.quoted(end);
        self.in_quote = around;
        self.advance();
        let stmts = self.ast.finish(stmts);
        let span = self.span_from(start);
        let callee = self.quote_method("tokens", open, span);
        let args = List::default();
        let tail = self.new_expr(ExprKind::Call { callee, inferred: None, args }, span);
        let block = Block { stmts, tail: Some(tail), span };
        self.new_expr(ExprKind::Block(block), span)
    }

    /// The statements that add the tokens from the cursor to the one numbered `end`.
    fn quoted(&mut self, end: usize) {
        let mut from = self.last_end;
        while self.pos < end {
            if !self.at(tt![dollar]) {
                let next = self.pos + 1;
                self.skip_to(next);
                continue;
            }
            self.quote_text(from);
            self.insert(end);
            from = self.last_end;
        }
        self.quote_text(from);
    }

    /// Adds what is from `from` to the last token that was read, and the docs after that.
    fn quote_text(&mut self, from: u32) {
        let at = self.pos as u32;
        let past = self.docs.partition_point(|doc| doc.token <= at);
        let docs = past.checked_sub(1).map(|last| self.docs[last]);
        if docs.is_some_and(|doc| doc.token == at) && (self.documented.last() != Some(&at)) {
            self.documented.push(at);
        }
        let end = self.last_end.max(docs.map_or(0, |doc| doc.span.end));
        if from >= end {
            return;
        }
        let span = Span::new(from, end);
        let ends = self.quote_ends(span);
        self.quote_call("text", &ends, span);
    }

    /// The two ends of `span`, as numbers.
    fn quote_ends(&mut self, span: Span) -> [ExprId; 2] {
        [span.start, span.end].map(|at| self.new_expr(ExprKind::Lit(Lit::Int(at.into())), span))
    }

    /// What the `$` at the cursor puts in, in a quote that ends at `end`.
    fn insert(&mut self, end: usize) {
        let start = self.start();
        self.advance();
        match self.peek() {
            tt!['('] => {
                self.advance();
                let value = self.expr();
                self.expect(tt![')']);
                self.quote_put(value, start);
            }
            tt![ident] => {
                let name = self.ident();
                let value = self.new_expr(ExprKind::Name(name), name.span);
                self.quote_put(value, start);
            }
            tt![for] => {
                self.advance();
                let pat = self.pattern();
                self.expect(tt![in]);
                let iter = self.expr_r(Restrictions::NO_STRUCT);
                let body = self.quoted_block();
                let kind = ExprKind::For { label: None, pat, iter, body };
                self.quote_stmt(kind, self.span_from(start));
            }
            tt![if] => {
                self.advance();
                let cond = self.condition();
                let then = self.quoted_block();
                let otherwise = (self.at(tt![dollar]) && (self.nth(1) == tt![else])).then(|| {
                    self.advance();
                    self.advance();
                    let block = self.quoted_block();
                    self.new_expr(ExprKind::Block(block), block.span)
                });
                let kind = ExprKind::If { cond, then, otherwise };
                self.quote_stmt(kind, self.span_from(start));
            }
            _ => {
                self.error(ParseErrorKind::ExpectedInsert, self.span_from(start));
                if self.pos < end {
                    self.advance();
                }
            }
        }
    }

    /// The braces at the cursor, whose tokens are added.
    fn quoted_block(&mut self) -> Block {
        let start = self.start();
        let stmts = self.ast.begin::<StmtId>();
        if !self.at(tt!['{']) {
            self.expect(tt!['{']);
        } else if let Some(end) = self.bracketed() {
            self.advance();
            self.quoted(end);
            self.advance();
        }
        let stmts = self.ast.finish(stmts);
        Block { stmts, tail: None, span: self.span_from(start) }
    }

    /// `quote#.put(value, from, to);`, for the `$` at `start`
    fn quote_put(&mut self, value: ExprId, start: u32) {
        let span = self.span_from(start);
        let [from, to] = self.quote_ends(span);
        self.quote_call("put", &[value, from, to], span);
    }

    /// `quote#.name(args);`
    fn quote_call(&mut self, name: &str, args: &[ExprId], span: Span) {
        let open = self.in_quote.unwrap_or(span);
        let callee = self.quote_method(name, open, span);
        let args = self.ast.alloc_list(args);
        self.quote_stmt(ExprKind::Call { callee, inferred: None, args }, span);
    }

    /// `quote#.name`, for the quote whose brace is at `open`. All its names are written there,
    /// so that they are of one code, whatever is put into the quote.
    fn quote_method(&mut self, name: &str, open: Span, span: Span) -> ExprId {
        let base = self.hidden_name(QUOTE, open);
        let name = FieldName::Named(self.hidden(name, span));
        self.new_expr(ExprKind::Field { base, name }, span)
    }

    fn quote_stmt(&mut self, kind: ExprKind, span: Span) {
        let expr = self.new_expr(kind, span);
        let stmt = self.new_stmt(StmtKind::Expr { expr, semi: true }, span);
        self.ast.push(stmt);
    }

    /// `name := value;`
    fn quote_decl(&mut self, name: &str, mutable: bool, value: ExprId, span: Span) {
        let name = self.hidden(name, span);
        let pat = self.new_pat(PatKind::Bind { name, mutable: false }, span);
        let kind = StmtKind::Decl {
            mutable,
            pat,
            ty: None,
            value: Some(value),
            otherwise: None,
        };
        let stmt = self.new_stmt(kind, span);
        self.ast.push(stmt);
    }

    /// `core#::macros::Quote::name(args)`
    fn quote_fn(&mut self, name: &str, args: &[ExprId], span: Span) -> ExprId {
        let mut path = self.hidden_name(CORE, span);
        for name in ["macros", "Quote", name] {
            let name = self.hidden(name, span);
            path = self.new_expr(ExprKind::Path { base: path, name }, span);
        }
        let args = self.ast.alloc_list(args);
        self.new_expr(ExprKind::Call { callee: path, inferred: None, args }, span)
    }

    /// `name`, which is not written, at `span`.
    fn hidden(&mut self, name: &str, span: Span) -> Ident {
        Ident { name: self.interner.intern(name), span }
    }

    fn hidden_name(&mut self, name: &str, span: Span) -> ExprId {
        let name = self.hidden(name, span);
        self.new_expr(ExprKind::Name(name), span)
    }
}
