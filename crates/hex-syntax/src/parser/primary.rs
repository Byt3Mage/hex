//! Postfix and primary expressions: calls with optional explicit inference
//! arguments, indexing, field access, paths, struct literals, literals, and
//! every expression that starts with its own token, such as blocks, arrays,
//! builtins, closures and type expressions.

use super::{
    Holds, Literal, ParseErrorKind, Parser, Restrictions,
    dispatch::{self, Table},
    items::Fields,
    ops,
};
use crate::{ast::*, span::Span, token::TokenKind, tt};

impl Parser<'_> {
    pub(super) fn can_take_inferred(&self, expr: ExprId) -> bool {
        matches!(
            self.ast[expr].kind,
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::Field { .. }
        ) || self.is_decl(expr)
    }

    /// Whether `expr` is a call of `@decl`, which stands for a path.
    fn is_decl(&self, expr: ExprId) -> bool {
        matches!(self.ast[expr].kind, ExprKind::Builtin { name, .. } if self.text(name.span) == "@decl")
    }

    pub(super) fn can_be_struct_ty(&self, expr: ExprId) -> bool {
        crate::stack::deep(|| match &self.ast[expr].kind {
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType => true,
            ExprKind::Call { callee, .. } => {
                matches!(self.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. })
            }
            _ => false,
        })
    }

    /// Speculatively parses `<args>` after `base`, when what follows the `>`
    /// makes them explicit inference arguments: a `(`, which starts the
    /// call they belong to, or, after a name or a path, a token that ends
    /// or continues an expression and never starts one (`ends_value`), so
    /// the `<` cannot be a comparison of a valid program. Comparisons do not
    /// chain, so `f < a > b` is never one; the case left is a list, where
    /// `g(f < a, b > c)` is two comparisons because `c` starts an
    /// expression. On failure the parser is rewound and `<` is left to be a
    /// comparison. The arguments come with whether a call follows.
    pub(super) fn try_inferred_args(&mut self, base: ExprId) -> Option<(List<ExprId>, bool)> {
        let snap = self.snapshot();
        self.advance();
        let at = self.ast.begin::<ExprId>();
        while !self.at_gt() && !self.at(tt![eof]) {
            let value = self.arg(Restrictions::NO_GT, false);
            self.ast.push(value);
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        // Finished before the check so a failed parse rewinds the list too.
        let args = self.ast.finish(at);
        let closed = (self.attempts == snap.attempts) && self.advance_gt();
        let is_path = matches!(self.ast[base].kind, ExprKind::Name(_) | ExprKind::Path { .. });
        let names_fn = is_path || self.is_decl(base);
        match (closed, self.at(tt!['('])) {
            (true, true) => Some((args, true)),
            (true, false) if names_fn && self.ends_value() => Some((args, false)),
            _ => {
                self.restore(snap);
                None
            }
        }
    }

    /// Whether the current token can follow a whole expression but never
    /// starts one: what makes `f<args>` before it explicit arguments of a
    /// value. A `.`, `&`, `[`, `-` or literal could start the operand of a
    /// comparison (`.red`, `&x`, `[1]`), so none of them is here.
    fn ends_value(&self) -> bool {
        matches!(
            self.peek(),
            tt![')'] | tt![']'] | tt!['}'] | tt![;] | tt![,] | tt![==] | tt![!=] | tt![eof]
        )
    }

    /// ```text
    /// field_name = IDENT | INT .
    /// ```
    pub(super) fn field_name(&mut self) -> FieldName {
        let token = self.token();
        match token.kind {
            tt![ident] => FieldName::Named(self.ident()),
            // A vector arrangement, as in `v0.4s`.
            tt![suffixed] if self.in_asm => FieldName::Named(self.advance_name()),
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

    /// ```text
    /// '(' args ')'
    /// args = [ arg { ',' arg } ] .
    /// ```
    /// `bounds` is `arg`'s.
    pub(super) fn args(&mut self, bounds: bool) -> List<ExprId> {
        self.expect(tt!['(']);
        self.comma_list(tt![')'], |p| p.arg(Restrictions::NONE, bounds))
    }

    /// ```text
    /// arg = [ '...' ] expr | origin .
    /// ```
    /// With `bounds`, in the arguments of `type` and `any`, a function type may
    /// start with `mut` or `move`, which pick its call trait (spec 6.5.5).
    fn arg(&mut self, r: Restrictions, bounds: bool) -> ExprId {
        if self.at(tt![origin]) {
            let origin = self.origin();
            return self.new_expr(ExprKind::Origin(origin), origin.span);
        }
        if bounds && matches!(self.nth(1), tt![fn] | tt![unsafe] | tt![extern]) {
            let call = match self.peek() {
                tt![mut] => CallBy::Mut,
                tt![move] => CallBy::Move,
                _ => return self.spread_or_expr(r),
            };
            let start = self.start();
            self.advance();
            return self.fn_type(start, call, r);
        }
        self.spread_or_expr(r)
    }

    /// `[ '...' ] expr`: an expression, or the spread of a tuple.
    fn spread_or_expr(&mut self, r: Restrictions) -> ExprId {
        if !self.at(tt![...]) {
            return self.expr_r(r);
        }
        let start = self.start();
        self.advance();
        let operand = self.expr_r(r);
        self.new_expr(ExprKind::Spread(operand), self.span_from(start))
    }

    /// ```text
    /// postfix_expr = primary { postfix } .
    /// postfix      = '(' args ')' | '<' args '>' '(' args ')' | '<' args '>'
    ///              | '[' expr ']'
    ///              | '.' field_name | '?.' field_name
    ///              | '::' ( IDENT | 'super' ) | lit_body .
    /// ```
    /// Each `postfix` is a row of `POSTFIX`; the loop ends at a token with no
    /// row, or when the row's rule does not apply to what precedes it.
    pub(super) fn postfix_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let mut expr = self.primary(r);
        while let Some(rule) = dispatch::rule(&POSTFIX, self.peek()) {
            match rule(self, Postfix { base: expr, start, r }) {
                Some(next) => expr = next,
                None => break,
            }
        }
        expr
    }

    /// `'(' args ')'`: a call.
    fn call(&mut self, at: Postfix) -> Option<ExprId> {
        let args = self.args(self.is_any(at.base));
        let kind = ExprKind::Call { callee: at.base, inferred: None, args };
        Some(self.new_expr(kind, self.span_from(at.start)))
    }

    /// Whether `callee` is the name `any`, whose arguments are bounds.
    fn is_any(&self, callee: ExprId) -> bool {
        matches!(self.ast[callee].kind, ExprKind::Name(name) if self.text(name.span) == "any")
    }

    /// `'<' args '>' '(' args ')'`: a call with explicit inference
    /// arguments, after a name, a path or a field only; or `'<' args '>'`
    /// alone, a function value with them, after a name or a path only
    /// (`try_inferred_args`). An `@decl` counts as a path. When the `<` does not start such arguments it
    /// is a comparison, and the postfixes end.
    fn inferred_call(&mut self, at: Postfix) -> Option<ExprId> {
        if !self.can_take_inferred(at.base) {
            return None;
        }
        let (inferred, call) = self.try_inferred_args(at.base)?;
        let kind = match call {
            true => {
                let args = self.args(false);
                ExprKind::Call { callee: at.base, inferred: Some(inferred), args }
            }
            false => ExprKind::Instantiate { base: at.base, inferred },
        };
        Some(self.new_expr(kind, self.span_from(at.start)))
    }

    /// `'[' expr ']'`: indexing.
    fn index(&mut self, at: Postfix) -> Option<ExprId> {
        self.advance();
        let index = self.expr();
        self.expect(tt![']']);
        Some(self.new_expr(ExprKind::Index { base: at.base, index }, self.span_from(at.start)))
    }

    /// `'.' field_name`: a field.
    fn field(&mut self, at: Postfix) -> Option<ExprId> {
        self.advance();
        let name = self.field_name();
        Some(self.new_expr(ExprKind::Field { base: at.base, name }, self.span_from(at.start)))
    }

    /// `'?.' field_name`: a field of an optional's value.
    fn opt_field(&mut self, at: Postfix) -> Option<ExprId> {
        self.advance();
        let name = self.field_name();
        Some(self.new_expr(ExprKind::OptField { base: at.base, name }, self.span_from(at.start)))
    }

    /// A `!` with an error type after it makes a result type, which is
    /// `result_expr`'s. Any other is reported, and makes an expression of any
    /// type, so nothing else is wrong because of it.
    fn bang(&mut self, at: Postfix) -> Option<ExprId> {
        let next = self.nth(1);
        // Each of these starts an expression, but never a type.
        let is_type = self.starts_expr(next, at.r) && !matches!(next, tt![!] | tt![.] | tt![-] | tt![|]);
        if is_type {
            return None;
        }
        let mark = self.advance().span;
        self.error(ParseErrorKind::PostfixBang, mark);
        Some(self.new_expr(ExprKind::Error, self.span_from(at.start)))
    }

    /// `'::' ( IDENT | 'super' )`: one step of a path. A `::{` is none: it
    /// starts the field list of a parameter, which `param` reads.
    fn path_step(&mut self, at: Postfix) -> Option<ExprId> {
        if self.at_field_list() {
            return None;
        }
        self.advance();
        let name = self.path_ident();
        Some(self.new_expr(ExprKind::Path { base: at.base, name }, self.span_from(at.start)))
    }

    /// ```text
    /// '::' field_list
    /// field_list = '{' field_path { ',' field_path } '}' .
    /// field_path = field_name { '.' field_name } .
    /// ```
    pub(super) fn field_list(&mut self) -> List<FieldPath> {
        self.advance();
        self.advance();
        if self.at(tt!['}']) {
            self.error_expected("field name");
        }
        self.comma_list(tt!['}'], |p| {
            let start = p.start();
            let at = p.ast.begin::<FieldName>();
            let first = p.field_name();
            p.ast.push(first);
            p.push_field_names();
            let names = p.ast.finish(at);
            FieldPath { names, span: p.span_from(start) }
        })
    }

    /// `{ '.' field_name }`, pushed onto the `FieldName` list being built.
    pub(super) fn push_field_names(&mut self) {
        while self.advance_if(tt![.]) {
            let name = self.field_name();
            self.ast.push(name);
        }
    }

    /// `lit_body`: a struct literal, after a name, a path, `Self` or a call
    /// of a name or path, and never where struct literals are turned off.
    fn struct_lit(&mut self, at: Postfix) -> Option<ExprId> {
        if at.r.no_struct || !self.can_be_struct_ty(at.base) {
            return None;
        }
        let fields = self.lit_body();
        let kind = ExprKind::StructLit { ty: Some(at.base), fields };
        Some(self.new_expr(kind, self.span_from(at.start)))
    }

    /// ```text
    /// lit_body   = '{' [ field_init { ',' field_init } ] '}' .
    /// field_init = IDENT ':' expr | '...' [ expr ] | expr .
    /// ```
    pub(super) fn lit_body(&mut self) -> List<FieldInit> {
        self.advance();
        self.comma_list(tt!['}'], |p| {
            if p.at(tt![...]) && matches!(p.nth(1), tt!['}'] | tt![,]) {
                let span = p.advance().span;
                let last = p.at(tt!['}']) || (p.nth(1) == tt!['}']);
                if !last {
                    p.error(ParseErrorKind::DefaultNotLast, span);
                }
                FieldInit::Default(span)
            } else if p.at(tt![ident]) && (p.nth(1) == tt![:]) {
                let name = p.ident();
                p.advance();
                let value = p.expr();
                FieldInit::Named { name, value }
            } else {
                FieldInit::Positional(p.spread_or_expr(Restrictions::NONE))
            }
        })
    }

    /// Consumes a literal token (`is_literal`) and returns its value and the
    /// type its suffix names, which the lexer decoded. `None` after an internal
    /// error: a token without its value.
    pub(super) fn literal_value(&mut self) -> Option<(Lit, Option<NumberType>, Span)> {
        let token = self.advance();
        match token.kind {
            tt![true] => return Some((Lit::Bool(true), None, token.span)),
            tt![false] => return Some((Lit::Bool(false), None, token.span)),
            _ => {}
        }
        match self
            .literals
            .binary_search_by_key(&token.span.start, |literal| literal.start)
        {
            Ok(at) => {
                let Literal { lit, suffix, .. } = self.literals[at];
                Some((lit, suffix, token.span))
            }
            Err(_) => {
                let what = "a literal token has no value from the lexer";
                self.error(ParseErrorKind::Internal { what }, token.span);
                None
            }
        }
    }

    /// ```text
    /// literal = INT | FLOAT | STRING | C_STRING | CHAR | 'true' | 'false' .
    /// ```
    pub(super) fn literal(&mut self) -> ExprId {
        let start = self.start();
        match self.literal_value() {
            Some((lit, None, span)) => self.new_expr(ExprKind::Lit(lit), span),
            Some((lit, Some(ty), span)) => self.new_expr(ExprKind::Suffixed { lit, ty }, span),
            None => self.new_expr(ExprKind::Error, self.span_from(start)),
        }
    }

    /// ```text
    /// primary = literal | IDENT | 'Self' | 'package' | 'super' | '(' expr ')' | block | 'unsafe' block
    ///         | '[' ']' | '[' expr ';' expr ']' | '[' expr '**' expr ']' | '[' expr { ',' expr } ']'
    ///         | '.' lit_body | '.' IDENT
    ///         | if_expr | match_expr | loop_expr | closure
    ///         | 'return' [ expr ] | 'break' [ ':' IDENT ] [ expr ] | 'continue' [ ':' IDENT ]
    ///         | macro_call | quote
    ///         | [ 'mut' | 'move' ] fn_quals 'fn' '(' [ fn_type_param { ',' fn_type_param } ] ')'
    ///           [ ':' result_expr ]
    ///         | 'struct' field_decls | 'union' field_decls
    ///         | 'type' [ '(' args ')' ] .
    /// ```
    /// The first token picks the alternative from `PRIMARY`.
    pub(super) fn primary(&mut self, r: Restrictions) -> ExprId {
        if let Some(end) = self.group(Holds::Expr) {
            return self.in_group(end, |p| p.expr());
        }
        self.atom(r)
    }

    /// `primary`, whatever group starts there.
    pub(super) fn atom(&mut self, r: Restrictions) -> ExprId {
        if let Some(rule) = dispatch::rule(&PRIMARY, self.peek()) {
            return rule(self, r);
        }
        if self.at(tt![_]) {
            let span = self.advance().span;
            self.error(ParseErrorKind::UnderscoreExpr, span);
            return self.new_expr(ExprKind::Error, span);
        }
        self.error_expected("expression");
        self.error_expr()
    }

    /// Whether the token at the cursor can start an expression.
    pub(super) fn can_start_expr(&self, r: Restrictions) -> bool {
        self.starts_expr(self.peek(), r)
    }

    /// Whether `token` can start an expression: a prefix operator, `not`, `&`
    /// or `&&`, `!` (reported as `not`), `..` aside, or a token with a row in
    /// `PRIMARY`. A `{` cannot where struct literals are turned off, so it is
    /// left to open a body.
    fn starts_expr(&self, token: TokenKind, r: Restrictions) -> bool {
        match token {
            tt!['{'] => !r.no_struct,
            tt![not] | tt![&] | tt![&&] | tt![!] | tt![**] => true,
            _ => dispatch::rule(&ops::PREFIX, token).is_some() || dispatch::rule(&PRIMARY, token).is_some(),
        }
    }

    /// `IDENT`, or a labelled loop `IDENT ':' loop_expr`.
    fn name(&mut self, r: Restrictions) -> ExprId {
        if self.at_label() {
            let start = self.start();
            let label = self.ident();
            self.advance();
            return self.loop_expr(start, Some(label));
        }
        if !r.no_struct && (self.nth(1) == tt!['{']) && (self.text(self.token().span) == "quote") {
            return self.quote();
        }
        let name = self.ident();
        self.new_expr(ExprKind::Name(name), name.span)
    }

    /// `'package'` or `'super'`, which start a path.
    fn path_root(&mut self, _: Restrictions) -> ExprId {
        let name = self.path_ident();
        self.new_expr(ExprKind::Name(name), name.span)
    }

    /// `'Self'`.
    fn self_type(&mut self, _: Restrictions) -> ExprId {
        let span = self.advance().span;
        self.new_expr(ExprKind::SelfType, span)
    }

    /// `'(' expr ')'`. An empty `()` is not a value.
    fn paren(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        if self.at(tt![')']) {
            self.advance();
            let span = self.span_from(start);
            self.error(ParseErrorKind::UnitValue, span);
            return self.new_expr(ExprKind::Error, span);
        }
        let inner = self.expr();
        self.expect(tt![')']);
        self.new_expr(ExprKind::Paren(inner), self.span_from(start))
    }

    /// `'[' ']' | '[' expr ';' expr ']' | '[' expr '**' expr ']' | '[' expr { ',' expr } ']'`.
    fn array(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        if self.advance_if(tt![']']) {
            return self.new_expr(ExprKind::Array(List::default()), self.span_from(start));
        }
        let first = self.expr();
        if self.advance_if(tt![;]) {
            let len = self.expr();
            self.expect(tt![']']);
            return self.new_expr(ExprKind::ArrayType { elem: first, len }, self.span_from(start));
        }
        if self.advance_if(tt![**]) {
            let len = self.expr();
            self.expect(tt![']']);
            return self.new_expr(ExprKind::ArrayRepeat { elem: first, len }, self.span_from(start));
        }
        let at = self.ast.begin::<ExprId>();
        self.ast.push(first);
        while self.advance_if(tt![,]) {
            if self.at(tt![']']) {
                break;
            }
            let value = self.expr();
            self.ast.push(value);
        }
        let elems = self.ast.finish(at);
        self.expect(tt![']']);
        self.new_expr(ExprKind::Array(elems), self.span_from(start))
    }

    /// `block` as an expression.
    fn block_expr(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        let block = self.block();
        self.new_expr(ExprKind::Block(block), self.span_from(start))
    }

    /// `'unsafe' block`, or a function type that starts with `unsafe`.
    fn unsafe_block(&mut self, r: Restrictions) -> ExprId {
        if matches!(self.nth(1), tt![fn] | tt![extern]) {
            return self.fn_type(self.start(), CallBy::Shared, r);
        }
        let start = self.start();
        self.advance();
        let block = self.block();
        self.new_expr(ExprKind::Unsafe(block), self.span_from(start))
    }

    /// `'.' lit_body | '.' IDENT`: a struct literal whose type is expected,
    /// or a void variant of the union expected.
    fn dot(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        if self.at(tt!['{']) {
            let fields = self.lit_body();
            return self.new_expr(ExprKind::StructLit { ty: None, fields }, self.span_from(start));
        }
        let name = self.ident();
        self.new_expr(ExprKind::Variant(name), self.span_from(start))
    }

    /// `loop_expr` without a label.
    fn unlabelled_loop(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.loop_expr(start, None)
    }

    /// `'return' [ expr ]`, with a value whenever one can start.
    fn return_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let value = if self.can_start_expr(r) { Some(self.expr_r(r)) } else { None };
        self.new_expr(ExprKind::Return(value), self.span_from(start))
    }

    /// `'break' [ ':' IDENT ] [ expr ]`, with a value whenever one can start.
    fn break_expr(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let label = self.label();
        let value = if self.can_start_expr(r) { Some(self.expr_r(r)) } else { None };
        self.new_expr(ExprKind::Break { label, value }, self.span_from(start))
    }

    /// `'continue' [ ':' IDENT ]`.
    fn continue_expr(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let label = self.label();
        self.new_expr(ExprKind::Continue { label }, self.span_from(start))
    }

    /// ```text
    /// macro_call = BUILTIN { '::' IDENT } ( '(' args ')' [ source ] | source ) .
    /// source     = '{' { TOKEN } '}' .
    /// ```
    ///
    /// The brackets in a source match. Where a `{` opens a body, it is no source.
    pub(super) fn builtin(&mut self, r: Restrictions) -> ExprId {
        let start = self.start();
        let span = self.advance().span;
        let name = self.interner.intern(&self.text(span)[1..]);
        let first = Ident { name, span };
        let path = self.ast.begin::<Ident>();
        self.ast.push(first);
        while self.advance_if(tt![::]) {
            let segment = self.path_ident();
            self.ast.push(segment);
        }
        let path = self.ast.finish(path);
        let may_have_source = !r.no_struct;
        let args = match self.at(tt!['{']) && may_have_source {
            true => List::default(),
            false => self.args(false),
        };
        let source = match self.at(tt!['{']) && may_have_source {
            true => self.source(),
            false => None,
        };
        let kind = match (self.ast.list(path), source) {
            (&[name], None) => ExprKind::Builtin { name, args },
            _ => ExprKind::Macro { path, args, source },
        };
        let call = self.new_expr(kind, self.span_from(start));
        self.ast.calls.push(MacroCall { call, stands: Stands::Expr });
        call
    }

    /// What is between the braces at the cursor.
    fn source(&mut self) -> Option<Span> {
        let open = self.token().span;
        let Some(end) = self.bracketed() else {
            self.skip_to(self.tokens.len() - 1);
            return None;
        };
        self.skip_to(end);
        let close = self.advance().span;
        Some(Span::new(open.end, close.start))
    }

    /// Notes what the call `call` stands as, if it is one.
    pub(super) fn stands(&mut self, call: ExprId, stands: Stands) {
        let mut calls = self.ast.calls.iter_mut().rev();
        if let Some(own) = calls.find(|own| own.call <= call).filter(|own| own.call == call) {
            own.stands = stands;
        }
    }

    /// A `$` outside a quote.
    fn insert_outside(&mut self, _: Restrictions) -> ExprId {
        let span = self.advance().span;
        self.error(ParseErrorKind::InsertOutsideQuote, span);
        self.advance_if(tt![ident]);
        self.new_expr(ExprKind::Error, span)
    }

    /// ```text
    /// fn_quals 'fn' '(' [ fn_type_param { ',' fn_type_param } ] ')' [ ':' result_expr ]
    /// fn_type_param = [ IDENT ':' ] type .
    /// ```
    /// What it starts with at `start`, if anything, is `call`.
    fn fn_type(&mut self, start: u32, call: CallBy, r: Restrictions) -> ExprId {
        let quals = self.fn_quals();
        self.expect(tt![fn]);
        self.expect(tt!['(']);
        let params = self.comma_list(tt![')'], |p| {
            let start = p.start();
            let named = p.at(tt![ident]) && (p.nth(1) == tt![:]);
            let name = named.then(|| {
                let name = p.ident();
                p.advance();
                name
            });
            let ty = p.ty();
            FnTypeParam { name, ty, span: p.span_from(start) }
        });
        // It may be in the middle of an expression, so the type ends before any operator.
        let ret = self.has_ret_type().then(|| self.result_expr(r));
        let kind = ExprKind::FnType { call, quals, params, ret };
        self.new_expr(kind, self.span_from(start))
    }

    /// `'struct' field_decls`.
    fn struct_type(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let fields = self.field_decls(Fields::Struct, true).fields;
        self.new_expr(ExprKind::StructType { fields }, self.span_from(start))
    }

    /// `'union' field_decls`.
    fn union_type(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let fields = self.field_decls(Fields::Union, true).fields;
        self.new_expr(ExprKind::UnionType { fields }, self.span_from(start))
    }

    /// `enum`, which Hexlang does not have: reported, and read as the union
    /// type it would be.
    fn enum_type(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        let span = self.advance().span;
        self.error(ParseErrorKind::NoEnum, span);
        self.backing();
        let fields = self.field_decls(Fields::Union, true).fields;
        self.new_expr(ExprKind::UnionType { fields }, self.span_from(start))
    }

    /// `'type' [ '(' args ')' ]`.
    fn type_type(&mut self, _: Restrictions) -> ExprId {
        let start = self.start();
        self.advance();
        let bounds = if self.at(tt!['(']) { Some(self.args(true)) } else { None };
        self.new_expr(ExprKind::TypeType { bounds }, self.span_from(start))
    }

    /// A number followed by what names no type it can have. Only an assembly
    /// operand may hold one, as a field name.
    fn suffixed_number(&mut self, _: Restrictions) -> ExprId {
        let span = self.advance().span;
        self.error(ParseErrorKind::NumberSuffix, span);
        self.new_expr(ExprKind::Error, span)
    }

    /// A token the lexer could not read, already reported.
    fn error_token(&mut self, _: Restrictions) -> ExprId {
        let span = self.advance().span;
        self.new_expr(ExprKind::Error, span)
    }
}

/// Whether `token` is a literal.
pub(super) fn is_literal(token: TokenKind) -> bool {
    matches!(
        token,
        tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![c_str_lit] | tt![char_lit] | tt![true] | tt![false]
    )
}

/// What a postfix rule extends: the expression so far, where it started,
/// and the restrictions in force.
#[derive(Clone, Copy)]
struct Postfix {
    base: ExprId,
    start: u32,
    r: Restrictions,
}

/// Parses one `primary` alternative from its first token.
type PrimaryRule = fn(&mut Parser<'_>, Restrictions) -> ExprId;

/// Parses one `postfix`, or gives `None` when it does not apply.
type PostfixRule = fn(&mut Parser<'_>, Postfix) -> Option<ExprId>;

/// The `primary` alternative each token starts. To add an expression that
/// starts with a token of its own, write its rule above and add a row.
#[rustfmt::skip]
const PRIMARY: Table<PrimaryRule> = dispatch::table(&[
    (tt![dollar],    |p, r| p.insert_outside(r)),
    (tt![int_lit],   |p, _| p.literal()),
    (tt![float_lit], |p, _| p.literal()),
    (tt![str_lit],   |p, _| p.literal()),
    (tt![c_str_lit], |p, _| p.literal()),
    (tt![char_lit],  |p, _| p.literal()),
    (tt![true],      |p, _| p.literal()),
    (tt![false],     |p, _| p.literal()),
    (tt![ident],     |p, r| p.name(r)),
    (tt![Self],      |p, r| p.self_type(r)),
    (tt![package],   |p, r| p.path_root(r)),
    (tt![super],     |p, r| p.path_root(r)),
    (tt!['('],       |p, r| p.paren(r)),
    (tt!['['],       |p, r| p.array(r)),
    (tt!['{'],       |p, r| p.block_expr(r)),
    (tt![unsafe],    |p, r| p.unsafe_block(r)),
    (tt![.],         |p, r| p.dot(r)),
    (tt![if],        |p, _| p.if_expr()),
    (tt![match],     |p, _| p.match_expr()),
    (tt![while],     |p, r| p.unlabelled_loop(r)),
    (tt![for],       |p, r| p.unlabelled_loop(r)),
    (tt![loop],      |p, r| p.unlabelled_loop(r)),
    (tt![|],         |p, r| p.closure(r)),
    (tt![||],        |p, r| p.closure(r)),
    (tt![move],      |p, r| p.closure(r)),
    (tt![return],    |p, r| p.return_expr(r)),
    (tt![break],     |p, r| p.break_expr(r)),
    (tt![continue],  |p, r| p.continue_expr(r)),
    (tt![builtin],   |p, r| p.builtin(r)),
    (tt![fn],        |p, r| p.fn_type(p.start(), CallBy::Shared, r)),
    (tt![extern],    |p, r| p.fn_type(p.start(), CallBy::Shared, r)),
    (tt![struct],    |p, r| p.struct_type(r)),
    (tt![union],     |p, r| p.union_type(r)),
    (tt![enum],      |p, r| p.enum_type(r)),
    (tt![type],      |p, r| p.type_type(r)),
    (tt![suffixed],  |p, r| p.suffixed_number(r)),
    (tt![error],     |p, r| p.error_token(r)),
]);

/// The `postfix` each token starts. To add a postfix operator, write its
/// rule above and add a row.
#[rustfmt::skip]
const POSTFIX: Table<PostfixRule> = dispatch::table(&[
    (tt!['('], |p, at| p.call(at)),
    (tt![<],   |p, at| p.inferred_call(at)),
    (tt!['['], |p, at| p.index(at)),
    (tt![.],   |p, at| p.field(at)),
    (tt![?.],  |p, at| p.opt_field(at)),
    (tt![!],   |p, at| p.bang(at)),
    (tt![::],  |p, at| p.path_step(at)),
    (tt!['{'], |p, at| p.struct_lit(at)),
]);
