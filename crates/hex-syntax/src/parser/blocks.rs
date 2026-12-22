//! Blocks and statements. A block is a list of `Stmt`s plus an optional
//! tail expression; statements are declarations, deferred statements, `asm`
//! blocks, expressions, and items declared inside the block. This module also
//! tells these apart, and decides where a statement that starts with a
//! block-like expression ends.

use super::{ItemContext, ParseErrorKind, Parser, Restrictions};
use crate::{ast::*, token::TokenKind, tt};

impl Parser<'_> {
    /// Whether a labelled loop starts at the cursor.
    pub(super) fn at_label(&self) -> bool {
        self.label_at(0)
    }

    /// Whether `IDENT ':'` and a loop keyword are `n` tokens after the cursor.
    fn label_at(&self, n: usize) -> bool {
        (self.nth(n) == tt![ident]) && (self.nth(n + 1) == tt![:]) && is_loop(self.nth(n + 2))
    }

    /// True when the cursor starts an expression that ends at its closing
    /// brace when used as a statement.
    pub(super) fn at_block_like(&self) -> bool {
        match self.peek() {
            tt![if] | tt![match] | tt!['{'] => true,
            tt![unsafe] => self.nth(1) == tt!['{'],
            tt![comptime] => {
                matches!(self.nth(1), tt![if] | tt![match] | tt!['{']) || is_loop(self.nth(1)) || self.label_at(1)
            }
            token => is_loop(token) || self.at_label(),
        }
    }

    /// ```text
    /// block_like = block | 'unsafe' block | if_expr | match_expr | loop_expr
    ///            | 'comptime' ( if_expr | match_expr | loop_expr | block ) .
    /// ```
    pub(super) fn block_like(&mut self) -> ExprId {
        if self.at(tt![comptime]) {
            let start = self.start();
            self.advance();
            let operand = self.primary(Restrictions::NONE);
            let span = self.span_from(start);
            return self.new_expr(ExprKind::Unary { op: UnOp::Comptime, operand }, span);
        }
        self.primary(Restrictions::NONE)
    }

    /// ```text
    /// block     = '{' { statement } [ expr ] '}' .
    /// statement = ';' | item | decl_stmt | defer_stmt | asm_stmt | block_like [ ';' ] | expr ';' .
    /// ```
    pub(super) fn block(&mut self) -> Block {
        crate::stack::deep(|| {
            let start = self.start();
            let mut tail = None;
            if !self.expect(tt!['{']) {
                return Block {
                    stmts: List::default(),
                    tail,
                    span: self.span_from(start),
                };
            }
            let at = self.ast.begin::<StmtId>();
            loop {
                if self.at(tt!['}']) || self.at(tt![eof]) {
                    break;
                }
                if self.advance_if(tt![;]) {
                    continue;
                }
                let before = self.pos;
                let stmt_start = self.start();
                if self.at_block_item() {
                    if let Some(item) = self.item(ItemContext::Block) {
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Item(item), span);
                        self.ast.push(value);
                    }
                } else if self.at(tt![defer]) || self.at(tt![errdefer]) {
                    let value = self.defer_stmt();
                    self.ast.push(value);
                } else if self.at(tt![asm]) {
                    let value = self.asm_stmt();
                    self.ast.push(value);
                } else if let Some(value) = self.decl_stmt() {
                    self.ast.push(value);
                } else {
                    let block_like = self.at_block_like();
                    let expr = if block_like { self.block_like() } else { self.expr() };
                    if self.advance_if(tt![;]) {
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Expr { expr, semi: true }, span);
                        self.ast.push(value);
                    } else if self.at(tt!['}']) {
                        tail = Some(expr);
                        break;
                    } else {
                        // Only an expression written as a block-like one ends at its
                        // brace; a builtin call that expands into a block does not.
                        if !block_like {
                            self.error_expected("`;`");
                            self.recover_stmt();
                        }
                        let span = self.span_from(stmt_start);
                        let value = self.new_stmt(StmtKind::Expr { expr, semi: false }, span);
                        self.ast.push(value);
                    }
                }
                if self.pos == before {
                    self.advance();
                }
            }
            let stmts = self.ast.finish(at);
            self.expect(tt!['}']);
            Block { stmts, tail, span: self.span_from(start) }
        })
    }

    /// ```text
    /// defer_stmt = ( 'defer' | 'errdefer' [ '|' pattern_single '|' ] ) ( block | expr ';' ) .
    /// ```
    /// A block may be followed by `;` as well.
    fn defer_stmt(&mut self) -> StmtId {
        let start = self.start();
        let on_error = self.advance().kind == tt![errdefer];
        let binding = (on_error && self.advance_if(tt![|])).then(|| {
            let pat = self.pattern_single();
            self.expect(tt![|]);
            pat
        });
        let body = if self.at(tt!['{']) {
            let body = self.primary(Restrictions::NONE);
            self.advance_if(tt![;]);
            body
        } else {
            let body = self.expr();
            if !self.expect(tt![;]) {
                self.recover_stmt();
            }
            body
        };
        let span = self.span_from(start);
        self.new_stmt(StmtKind::Defer { on_error, binding, body }, span)
    }

    /// ```text
    /// decl_stmt = [ 'mut' ] pattern ( ':' type [ '=' expr [ 'else' block ] ]
    ///                               | ':=' expr [ 'else' block ] ) ';' .
    /// ```
    /// `None`, with nothing consumed, when the statement is no declaration. It
    /// is one when it starts with `mut`, which starts no expression, or when
    /// the pattern read from its start is followed by `:` or `:=`, which
    /// follow no expression; a label's `:` is the one exception (spec 3.5.12).
    fn decl_stmt(&mut self) -> Option<StmtId> {
        if self.at_label() {
            return None;
        }
        let start = self.start();
        let mutable = self.advance_if(tt![mut]);
        let pat = match mutable {
            true => self.mut_pattern(),
            false => self.try_pattern(&[tt![:], tt![:=]])?,
        };
        let mut ty = None;
        let mut value = None;
        if self.advance_if(tt![:]) {
            let declared = self.ty();
            ty = Some(declared);
            if self.at(tt![=]) {
                value = Some(self.decl_value());
            } else if matches!(self.ast[declared].kind, ExprKind::Block(_)) && !self.at(tt![;]) {
                // `name: { ... }` labels a block, which only loops may have.
                let span = self.ast[pat].span;
                self.error(ParseErrorKind::LabelNotOnLoop, span);
                let kind = StmtKind::Expr { expr: declared, semi: false };
                return Some(self.new_stmt(kind, self.span_from(start)));
            }
        } else if self.at(tt![:=]) {
            value = Some(self.decl_value());
        } else {
            self.error_expected("`:=` or `:`");
        }
        let otherwise = match value {
            Some(value) if self.at(tt![else]) => {
                // An `else` after a `}` would read as belonging to an `if` or
                // a block in the value.
                if self.tokens[self.pos - 1].kind == tt!['}'] {
                    let span = self.ast[value].span;
                    self.error(ParseErrorKind::DeclElseBrace, span);
                }
                self.advance();
                let block_start = self.start();
                let block = self.block();
                Some(self.new_expr(ExprKind::Block(block), self.span_from(block_start)))
            }
            _ => None,
        };
        if !self.expect(tt![;]) {
            self.recover_stmt();
        }
        let kind = StmtKind::Decl { mutable, pat, ty, value, otherwise };
        Some(self.new_stmt(kind, self.span_from(start)))
    }

    /// The value of a declaration, after its `=` or `:=`.
    fn decl_value(&mut self) -> ExprId {
        self.advance();
        self.expr()
    }
}

/// Whether `token` starts a loop.
fn is_loop(token: TokenKind) -> bool {
    matches!(token, tt![while] | tt![for] | tt![loop])
}
