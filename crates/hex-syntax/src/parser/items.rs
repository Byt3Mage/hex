//! Item parsing: module and member item lists, attributes, functions,
//! type, trait, and impl declarations, constants, statics, `use`, and
//! `mod`. Each item becomes one `Item` in the AST arena. The item lists of
//! modules, traits, and impls hold their `ItemId`s in source order.

use super::{
    Holds, ItemContext, ParseErrorKind, Parser, Restrictions,
    dispatch::{self, Table},
    patterns::starts_pattern,
    primary::is_literal,
};
use crate::{ast::*, span::Span, token::TokenKind, tt};

/// What is between the braces of a struct or union.
#[derive(Default)]
pub(super) struct FieldDecls {
    pub fields: List<FieldDecl>,
    pub blocks: List<ExprId>,
    /// Whether it ends in the `_` of an open union.
    pub open: bool,
}

impl Parser<'_> {
    /// ```text
    /// file     = { inner_attrs } { item } .
    /// mod_decl = 'mod' IDENT '{' { inner_attrs } { item } '}' .
    /// ```
    ///
    /// The items of a file, or of an inline module's braces when
    /// `inside_braces`, where a `}` ends them. The caller has read the module
    /// attributes before them.
    pub(super) fn items(&mut self, inside_braces: bool) -> List<ItemId> {
        let at = self.ast.begin::<ItemId>();
        self.item_list(ItemContext::Module, inside_braces);
        self.ast.finish(at)
    }

    /// The items up to the end, or to a `}` when `inside_braces`, each pushed onto the `Item`
    /// list being built.
    fn item_list(&mut self, ctx: ItemContext, inside_braces: bool) {
        while !self.at(tt![eof]) && !(inside_braces && self.at(tt!['}'])) {
            if let Some(end) = self.group(Holds::List) {
                self.in_group(end, |p| p.item_list(ctx, false));
                continue;
            }
            if self.advance_if(tt![;]) {
                continue;
            }
            let before = self.pos;
            if let Some(item) = self.item(ctx) {
                self.ast.push(item);
            }
            if self.pos == before {
                self.advance();
            }
        }
    }

    /// ```text
    /// inner_attrs = '#' '!' '[' attr { ',' attr } ']' .
    /// ```
    /// Every module attribute group at the start of a module.
    pub(super) fn inner_attrs(&mut self) -> List<Attr> {
        let at = self.ast.begin::<Attr>();
        while self.at(tt![#]) && (self.nth(1) == tt![!]) {
            self.advance();
            self.attr_group();
        }
        self.ast.finish(at)
    }

    /// `( '#' | '!' ) '[' attr { ',' attr } ']'`, at its first token: each
    /// attribute is pushed onto the `Attr` list being built.
    fn attr_group(&mut self) {
        self.advance();
        self.expect(tt!['[']);
        self.comma_items(tt![']'], |p| p.attr());
    }

    /// ```text
    /// attrs      = '#' '[' attr { ',' attr } ']' .
    /// user_attrs = '[' '[' [ expr { ',' expr } ] ']' ']' .
    /// ```
    ///
    /// Any number of `#[a, b(x, 1)]` and `[[e1, e2]]` groups before an
    /// item, in any order. Doc comments between the groups belong to the
    /// item too, so they are pushed onto the item's `Span` list, which the
    /// caller has begun.
    ///
    /// Calls of macros may be among them, which are added to `calls`.
    fn attrs(&mut self, calls: &mut Vec<ExprId>) -> (List<Attr>, List<ExprId>) {
        let at = self.ast.begin::<Attr>();
        let user_at = self.ast.begin::<ExprId>();
        loop {
            if self.at(tt![#]) {
                if self.nth(1) == tt![!] {
                    let span = self.token().span;
                    self.error(ParseErrorKind::MisplacedModuleAttrs, span);
                    self.advance();
                }
                self.attr_group();
            } else if self.past_user_attrs(0).is_some() {
                self.user_attr_group();
            } else if self.at(tt![builtin]) {
                calls.push(self.builtin(Restrictions::NONE));
                // One by itself, which is above nothing
                if self.at(tt![;]) {
                    break;
                }
            } else {
                break;
            }
            self.push_docs();
        }
        let user = self.ast.finish(user_at);
        (self.ast.finish(at), user)
    }

    /// Where the group of user attributes `n` tokens after the cursor ends:
    /// how far after the cursor the token past its `]]` is. `None` when no
    /// group starts there: it is `[[` whose second bracket's match is
    /// followed at once by `]`.
    fn past_user_attrs(&self, n: usize) -> Option<usize> {
        if (self.nth(n) != tt!['[']) || (self.nth(n + 1) != tt!['[']) {
            return None;
        }
        let inner = self.past_group(n + 1)?;
        (self.nth(inner) == tt![']']).then_some(inner + 1)
    }

    /// Whether user attributes start at the cursor, where a type or a pattern
    /// may start too, such as the pattern `[[a, b]]`. They are attributes only
    /// when what they annotate follows them, which `annotated` tells from its
    /// first token (spec 4.6.8).
    fn at_user_attrs(&self, annotated: fn(TokenKind) -> bool) -> bool {
        let mut n = 0;
        while let Some(end) = self.past_user_attrs(n) {
            n = end;
        }
        (n > 0) && annotated(self.nth(n))
    }

    /// One `[[e1, e2]]` group, at `[[`: each expression is pushed onto the
    /// `ExprId` list the caller has begun.
    fn user_attr_group(&mut self) {
        self.advance();
        self.advance();
        while !self.at(tt![']']) && !self.at(tt![eof]) {
            let expr = self.expr();
            self.ast.push(expr);
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        self.expect(tt![']']);
        self.expect(tt![']']);
    }

    /// The user attributes before a field, variant or parameter: any
    /// number of `[[...]]` groups before a token `annotated` accepts. Where
    /// `refused` names what carries none (spec 4.6.11), they are reported and
    /// dropped.
    fn user_attrs(&mut self, annotated: fn(TokenKind) -> bool, refused: Option<&'static str>) -> List<ExprId> {
        let start = self.start();
        let at = self.ast.begin::<ExprId>();
        if self.at_user_attrs(annotated) {
            while self.past_user_attrs(0).is_some() {
                self.user_attr_group();
            }
        }
        let attrs = self.ast.finish(at);
        match refused {
            Some(what) if !attrs.is_empty() => {
                let span = self.span_from(start);
                self.error(ParseErrorKind::UserAttrsHere { what }, span);
                List::default()
            }
            _ => attrs,
        }
    }

    /// ```text
    /// attr = IDENT [ '(' [ attr_arg { ',' attr_arg } ] ')' ] | 'unsafe' '(' attr ')' .
    /// ```
    fn attr(&mut self) -> Attr {
        let start = self.start();
        if self.advance_if(tt![unsafe]) {
            self.expect(tt!['(']);
            let attr = self.attr();
            self.expect(tt![')']);
            return Attr {
                is_unsafe: true,
                span: self.span_from(start),
                ..attr
            };
        }
        let name = self.ident();
        let args = match self.advance_if(tt!['(']) {
            true => self.comma_list(tt![')'], |p| p.attr_arg()),
            false => List::default(),
        };
        Attr {
            is_unsafe: false,
            name,
            args,
            span: self.span_from(start),
        }
    }

    /// ```text
    /// attr_arg = path [ '(' expr ')' ] | literal .
    /// ```
    /// A path of several segments is looked up where the attribute is, so it
    /// is kept as an expression; a single name belongs to the attribute.
    fn attr_arg(&mut self) -> AttrArg {
        match self.peek() {
            tt![package] | tt![super] => AttrArg::Path(self.path()),
            tt![ident] if self.nth(1) == tt![::] => AttrArg::Path(self.path()),
            tt![ident] => {
                let name = self.ident();
                let arg = self.advance_if(tt!['(']).then(|| {
                    let arg = self.expr();
                    self.expect(tt![')']);
                    arg
                });
                AttrArg::Name { name, arg }
            }
            token if is_literal(token) => {
                let start = self.start();
                match self.literal_value() {
                    Some((lit, _, span)) => AttrArg::Lit { lit, span },
                    // An internal error is reported; the argument stands
                    // for it.
                    None => self.missing_attr_arg(start),
                }
            }
            _ => {
                self.error_expected("attribute argument");
                self.missing_attr_arg(self.start())
            }
        }
    }

    /// Stands in for an attribute argument that failed to parse, at `at`.
    fn missing_attr_arg(&self, at: u32) -> AttrArg {
        let name = Ident { name: self.missing, span: Span::new(at, at) };
        AttrArg::Name { name, arg: None }
    }

    /// ```text
    /// item         = { DOC } { attrs | user_attrs | macro_call } [ vis ] item_body
    ///              | comptime_block | macro_call ';' .
    /// item_body    = fn_decl | const_decl | struct_decl | union_decl
    ///              | trait_decl | impl_decl | use_decl | mod_decl | static_decl | foreign_type
    ///              | foreign_block .
    /// member       = { DOC } { attrs | user_attrs | macro_call } [ vis ] ( fn_decl | const_decl )
    ///              | macro_call ';' .
    /// foreign_item = { DOC } { attrs | user_attrs } [ vis ] ( foreign_fn | 'static' IDENT ':' type ';' ) .
    /// ```
    /// The keyword picks the declaration from `ITEMS`, whose rows say in which
    /// braces it may stand.
    pub(super) fn item(&mut self, ctx: ItemContext) -> Option<ItemId> {
        let start = self.start();
        if (ctx == ItemContext::Module) && self.at_comptime_block() {
            let keyword = self.token().span;
            let block = self.comptime_block();
            return Some(self.ast.alloc_item(Item {
                docs: List::default(),
                attrs: List::default(),
                user_attrs: List::default(),
                vis: Visibility::Private,
                kind: ItemKind::Comptime(ComptimeBlock { keyword, block }),
                decl: start,
                span: self.span_from(start),
            }));
        }
        let docs_at = self.ast.begin::<Span>();
        self.push_docs();
        let user_start = self.start();
        let mut calls: Vec<ExprId> = Vec::new();
        let (attrs, user_attrs) = self.attrs(&mut calls);
        let user_span = self.span_from(user_start);
        let docs = self.ast.finish(docs_at);
        if let [call] = calls[..]
            && self.at(tt![;])
            && (self.ast[call].span.start == start)
        {
            self.advance();
            let span = self.span_from(start);
            self.stands(call, Stands::Alone { end: span.end });
            return Some(self.ast.alloc_item(Item {
                docs,
                attrs,
                user_attrs,
                vis: Visibility::Private,
                kind: ItemKind::Macro(call),
                decl: start,
                span,
            }));
        }
        let item = self.declaration(ctx, start, user_span, (docs, attrs, user_attrs));
        for call in calls {
            match item {
                Some(item) => self.stands(call, Stands::Above(item)),
                None => self.ast.calls.retain(|own| own.call != call),
            }
        }
        item
    }

    /// The declaration at the cursor, before which `docs` and the attributes stand, from
    /// `start` on.
    fn declaration(
        &mut self,
        ctx: ItemContext,
        start: u32,
        user_span: Span,
        (docs, attrs, user_attrs): (List<Span>, List<Attr>, List<ExprId>),
    ) -> Option<ItemId> {
        let vis = self.visibility();
        let decl_start = self.start();
        let rule = dispatch::rule(&ITEMS, self.peek()).filter(|rule| rule.stands_in(ctx));
        let kind = match rule {
            Some(rule) => (rule.parse)(self),
            _ if matches!(ctx, ItemContext::Module | ItemContext::Block) && self.at_raw_union(0) => self.type_decl(),
            _ if (ctx == ItemContext::Module) && self.at_comptime_block() => {
                let span = self.span_from(start);
                self.error(ParseErrorKind::BlockMarks, span);
                self.comptime_block();
                return None;
            }
            _ if (ctx == ItemContext::Module) && self.at_module_decl() => {
                let span = self.token().span;
                self.error(ParseErrorKind::DeclAtModuleLevel, span);
                self.recover_item();
                return None;
            }
            _ => {
                self.error_expected(match ctx {
                    ItemContext::Module | ItemContext::Block => "item",
                    ItemContext::Trait | ItemContext::Impl => "`fn` or `const`",
                    ItemContext::Foreign => "`fn` or `static`",
                });
                self.recover_item();
                return None;
            }
        };
        let kind = kind?;
        self.check_item(ctx, &kind, decl_start);
        let span = self.span_from(start);
        // Spec 4.6.11: nothing describes these.
        let refused = match kind {
            ItemKind::Foreign(_) => Some("`extern` blocks"),
            ItemKind::Impl(_) => Some("impls"),
            ItemKind::Use(_) => Some("`use` items"),
            _ => None,
        };
        let user_attrs = match refused {
            Some(what) if !user_attrs.is_empty() => {
                self.error(ParseErrorKind::UserAttrsHere { what }, user_span);
                List::default()
            }
            _ => user_attrs,
        };
        Some(self.ast.alloc_item(Item {
            docs,
            attrs,
            user_attrs,
            vis,
            kind,
            decl: decl_start,
            span,
        }))
    }

    /// Whether a `comptime` block starts at the cursor.
    fn at_comptime_block(&self) -> bool {
        self.at(tt![comptime]) && (self.nth(1) == tt!['{'])
    }

    /// ```text
    /// comptime_block = 'comptime' block .
    /// ```
    /// The block of one that stands on its own, at its `comptime`.
    fn comptime_block(&mut self) -> ExprId {
        self.advance();
        self.primary(Restrictions::NONE)
    }

    /// Whether a declaration starts at the cursor, which is at module level.
    fn at_module_decl(&self) -> bool {
        self.at(tt![mut]) || (self.at(tt![ident]) && matches!(self.nth(1), tt![:] | tt![:=]))
    }

    /// The restrictions on where an item stands (spec 3.1.2): which items are
    /// members, and what each may leave out. Parameters that are only
    /// origins are allowed on every constant. Whether a function may end in
    /// `;` depends on its attributes, so it is checked with them.
    fn check_item(&mut self, ctx: ItemContext, kind: &ItemKind, start: u32) {
        let span = self.span_from(start);
        let member = matches!(ctx, ItemContext::Trait | ItemContext::Impl);
        match kind {
            ItemKind::Const(decl) => {
                let params = self.ast.list(decl.params);
                let values = params.iter().any(|param| matches!(param.kind, GenericKind::Value(_)));
                if values && member {
                    self.error(ParseErrorKind::ParamConstMember, span);
                } else if values && (decl.ty.is_none() || decl.value.is_none()) {
                    self.error(ParseErrorKind::ParamConstIncomplete, span);
                } else if decl.value.is_none() && (ctx != ItemContext::Trait) {
                    self.error(ParseErrorKind::ConstWithoutValue, span);
                }
            }
            ItemKind::Fn(decl) if ctx == ItemContext::Foreign => {
                if let Some(body) = decl.body {
                    self.error(ParseErrorKind::ForeignDefined { what: "body" }, body.span);
                }
            }
            ItemKind::Fn(decl) if decl.variadic => self.error(ParseErrorKind::VariadicHere, span),
            ItemKind::Static(StaticDecl { value, .. }) => match (value, ctx) {
                (Some(value), ItemContext::Foreign) => {
                    let span = self.ast[*value].span;
                    self.error(ParseErrorKind::ForeignDefined { what: "value" }, span);
                }
                (None, ctx) if ctx != ItemContext::Foreign => self.error(ParseErrorKind::StaticWithoutValue, span),
                _ => {}
            },
            ItemKind::Trait(_) | ItemKind::Impl(_) | ItemKind::ForeignType(_) | ItemKind::Foreign(_) if member => {
                let found =
                    if matches!(kind, ItemKind::Trait(_) | ItemKind::Impl(_)) { tt![unsafe] } else { tt![extern] };
                self.error(ParseErrorKind::Expected { expected: "`fn` or `const`", found }, span);
            }
            _ => {}
        }
    }

    /// Whether the statement at the cursor is an item rather than an
    /// expression or a declaration: attributes, `pub`, or a declaration
    /// keyword that `declares` one. User attributes count only before one of
    /// these, since `[[a]]` is also an array, and so do calls of macros, since `@f(x)` is also
    /// a value.
    pub(super) fn at_block_item(&self) -> bool {
        let mut n = 0;
        while let Some(end) = self.past_user_attrs(n).or_else(|| self.past_call(n)) {
            n = end;
        }
        match self.nth(n) {
            tt![#] | tt![pub] => true,
            _ if self.at_raw_union(n) => true,
            token => match dispatch::rule(&ITEMS, token) {
                Some(rule) => self.declares(rule.starts, n),
                None => false,
            },
        }
    }

    /// Where the `@` call `n` tokens after the cursor ends, if one is there: how far after the
    /// cursor the token past it is.
    fn past_call(&self, mut n: usize) -> Option<usize> {
        if self.nth(n) != tt![builtin] {
            return None;
        }
        n += 1;
        while self.nth(n) == tt![::] {
            n += 2;
        }
        if self.nth(n) == tt!['('] {
            n = self.past_group(n)?;
        }
        if self.nth(n) == tt!['{'] { self.past_group(n) } else { Some(n) }
    }

    /// Whether `raw union` stands `n` tokens after the cursor. `raw` is a
    /// keyword only there (spec 2.2.2).
    fn at_raw_union(&self, n: usize) -> bool {
        (self.nth(n) == tt![ident])
            && (self.nth(n + 1) == tt![union])
            && (self.text(self.tokens[self.pos + n].span) == "raw")
    }

    /// Whether the keyword `n` tokens after the cursor declares an item, where
    /// it may start a type expression too.
    fn declares(&self, starts: Starts, mut n: usize) -> bool {
        match starts {
            Starts::Always => true,
            Starts::Named => {
                // A backing type may come before the name, as in
                // `union(u8) Name`.
                let name = if self.nth(n + 1) == tt!['('] { self.past_group(n + 1) } else { Some(n + 1) };
                name.is_some_and(|n| self.nth(n) == tt![ident])
            }
            Starts::Qualified => {
                let mut last = tt![eof];
                while matches!(self.nth(n), tt![unsafe] | tt![extern] | tt![str_lit]) {
                    last = self.nth(n);
                    n += 1;
                }
                match self.nth(n) {
                    tt![fn] => self.nth(n + 1) == tt![ident],
                    tt![struct] => last == tt![extern],
                    tt!['{'] => last == tt![str_lit],
                    token => matches!(token, tt![trait] | tt![impl]),
                }
            }
        }
    }

    /// ```text
    /// fn_quals = [ 'unsafe' ] [ 'extern' STRING ] .
    /// ```
    /// A qualifier repeated or out of order is reported once, and counts.
    pub(super) fn fn_quals(&mut self) -> FnQuals {
        let mut quals = FnQuals::default();
        let mut reported = false;
        loop {
            let token = self.token();
            let late = match token.kind {
                tt![unsafe] => quals.is_unsafe || quals.abi.is_some(),
                tt![extern] => quals.abi.is_some(),
                _ => return quals,
            };
            if late && !reported {
                self.error(ParseErrorKind::QualifierOrder, token.span);
                reported = true;
            }
            self.advance();
            match token.kind {
                tt![unsafe] => quals.is_unsafe = true,
                _ => quals.abi = Some(self.abi()),
            }
        }
    }

    /// The string after `extern`, as a name without quotes.
    fn abi(&mut self) -> Ident {
        let start = self.start();
        if self.at(tt![str_lit]) {
            if let Some((Lit::Str(name), _, span)) = self.literal_value() {
                return Ident { name, span };
            }
        } else {
            self.error_expected("a calling convention, as in `extern \"C\"`");
        }
        Ident { name: self.missing, span: Span::new(start, start) }
    }

    /// ```text
    /// foreign_type  = 'extern' 'struct' IDENT ';' .
    /// foreign_block = 'extern' STRING '{' { foreign_item } '}' .
    /// ```
    /// One of these, or a declaration that starts with a qualifier: a function,
    /// or an `unsafe` trait or impl.
    fn qualified_item(&mut self) -> Option<ItemKind> {
        let start = self.start();
        if self.at(tt![extern]) && (self.nth(1) == tt![struct]) {
            self.advance();
            self.advance();
            let name = self.ident();
            self.expect(tt![;]);
            return Some(ItemKind::ForeignType(name));
        }
        if self.at(tt![extern]) && (self.nth(2) == tt!['{']) {
            self.advance();
            let abi = self.abi();
            let items = self.members(ItemContext::Foreign);
            return Some(ItemKind::Foreign(ForeignBlock { abi, items }));
        }
        let quals = self.fn_quals();
        let span = self.span_from(start);
        let kind = match self.peek() {
            tt![fn] => return Some(ItemKind::Fn(self.fn_decl(quals))),
            tt![trait] => ItemKind::Trait(self.trait_decl(quals.is_unsafe)),
            tt![impl] => ItemKind::Impl(self.impl_decl(quals.is_unsafe)),
            _ => {
                self.error_expected("`fn`, `trait`, or `impl`");
                self.recover_item();
                return None;
            }
        };
        if quals.abi.is_some() {
            self.error(ParseErrorKind::FnQualifier, span);
        }
        Some(kind)
    }

    /// ```text
    /// fn_decl        = fn_quals 'fn' IDENT [ generic_params ] '(' [ param { ',' param } ] ')'
    ///                  [ ':' ret_type ] [ where_clause ] ( block | ';' ) .
    /// foreign_fn     = 'fn' IDENT [ generic_params ] '(' [ foreign_params ] ')'
    ///                  [ ':' ret_type ] ';' .
    /// foreign_params = param { ',' param } [ ',' [ '...' ] ] .
    /// ```
    /// The caller has read the qualifiers, and `check_item` keeps what only one
    /// of the two may have out of the other.
    fn fn_decl(&mut self, quals: FnQuals) -> FnDecl {
        self.advance();
        let name = self.ident();
        let generics = if self.at(tt![<]) { self.generic_params() } else { List::default() };
        self.expect(tt!['(']);
        let at = self.ast.begin::<Param>();
        let mut variadic = false;
        while !self.at(tt![')']) && !self.at(tt![eof]) {
            let param = self.param(false);
            self.ast.push(param);
            if !self.advance_if(tt![,]) {
                break;
            }
            variadic = self.advance_if(tt![...]);
            if variadic {
                break;
            }
        }
        let params = self.ast.finish(at);
        self.expect(tt![')']);
        let ret = self.ret_type();
        let preds = self.where_clause();
        // What a function has in it is no part of a quote around it.
        let around = self.in_quote.take();
        let body = if self.at(tt!['{']) {
            Some(self.block())
        } else {
            self.expect(tt![;]);
            None
        };
        self.in_quote = around;
        FnDecl {
            quals,
            name,
            generics,
            params,
            variadic,
            ret,
            preds,
            body,
        }
    }

    /// Takes the `:` before a return type, if there is one.
    pub(super) fn has_ret_type(&mut self) -> bool {
        if !self.at(tt![->]) {
            return self.advance_if(tt![:]);
        }
        let span = self.advance().span;
        self.error(ParseErrorKind::ArrowReturnType, span);
        true
    }

    /// ```text
    /// ret_type = result_expr_ns [ 'is' set_ns ] .
    /// ```
    ///
    /// The return type of a function or a closure, with the `:` before it, if it has one. What
    /// comes next is a body, a `where`, or a `;`, so it may be a pattern type as it is.
    pub(super) fn ret_type(&mut self) -> Option<ExprId> {
        if !self.has_ret_type() {
            return None;
        }
        let start = self.start();
        let lhs = self.result_expr(Restrictions::NO_STRUCT);
        if !self.advance_if(tt![is]) {
            return Some(lhs);
        }
        let set = self.set(Restrictions::NO_STRUCT);
        Some(self.new_expr(ExprKind::Is { lhs, set }, self.span_from(start)))
    }

    /// ```text
    /// param         = { user_attrs } [ 'comptime' ] pattern_single ':' type .
    /// closure_param = [ 'comptime' ] pattern_single [ ':' result_expr ] .
    /// ```
    ///
    /// A function's parameter, or a closure's when `closure`. Only the
    /// reference type of a function's may have a field list after it.
    pub(super) fn param(&mut self, closure: bool) -> Param {
        let start = self.start();
        let annotated = |token| (token == tt![comptime]) || starts_pattern(token);
        let user_attrs = self.user_attrs(annotated, closure.then_some("closure parameters"));
        let comptime = self.advance_if(tt![comptime]);
        let pat = self.pattern_single();
        if comptime && self.pat_has_mut(pat) {
            let span = self.ast[pat].span;
            self.error(ParseErrorKind::ComptimeMutParam, span);
        }
        let ty = if self.advance_if(tt![:]) {
            // A closure parameter's type ends before the closing `|`.
            Some(if closure { self.result_expr(Restrictions::NONE) } else { self.ty() })
        } else {
            if !closure {
                let span = self.ast[pat].span;
                self.error(ParseErrorKind::MissingParamType, span);
            }
            None
        };
        let is_ref = ty.is_some_and(|ty| matches!(self.ast[ty].kind, ExprKind::Ref { .. }));
        let fields = match self.at_field_list() && is_ref && !closure {
            true => self.field_list(),
            false => List::default(),
        };
        Param {
            user_attrs,
            comptime,
            pat,
            ty,
            fields,
            span: self.span_from(start),
        }
    }

    /// ```text
    /// generic_params = '<' [ generic_param { ',' generic_param } ] '>' .
    /// generic_param  = IDENT [ ':' range_expr ] | ORIGIN [ ':' origin ] .
    /// ```
    ///
    /// `<T, N: int, 'o>`, ending at a `>` that may be split off a longer token.
    pub(super) fn generic_params(&mut self) -> List<GenericParam> {
        self.advance();
        let at = self.ast.begin::<GenericParam>();
        while !self.at_gt() && !self.at(tt![eof]) {
            let start = self.start();
            let param = if self.at(tt![origin]) {
                self.origin_param()
            } else {
                let name = self.ident();
                let ty = if self.advance_if(tt![:]) { Some(self.range_expr(Restrictions::NO_GT)) } else { None };
                GenericParam {
                    name,
                    kind: GenericKind::Value(ty),
                    span: self.span_from(start),
                }
            };
            self.ast.push(param);
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        if !self.advance_gt() {
            self.error_expected("`>`");
        }
        self.ast.finish(at)
    }

    /// ```text
    /// type_params = '(' [ type_param { ',' type_param } ] ')' .
    /// type_param  = IDENT ':' type | ORIGIN [ ':' origin ] .
    /// ```
    ///
    /// `(T: type, W: int, 'o)` on a struct, union, trait, or constant.
    pub(super) fn type_params(&mut self) -> List<GenericParam> {
        if !self.advance_if(tt!['(']) {
            return List::default();
        }
        self.comma_list(tt![')'], |p| {
            if p.at(tt![origin]) {
                return p.origin_param();
            }
            let start = p.start();
            let name = p.ident();
            p.expect(tt![:]);
            let ty = p.ty();
            GenericParam {
                name,
                kind: GenericKind::Value(Some(ty)),
                span: p.span_from(start),
            }
        })
    }

    /// `ORIGIN [ ':' origin ]`: an origin parameter.
    fn origin_param(&mut self) -> GenericParam {
        let start = self.start();
        let name = self.advance_name();
        let outlives = if self.advance_if(tt![:]) { Some(self.origin()) } else { None };
        GenericParam {
            name,
            kind: GenericKind::Origin { outlives },
            span: self.span_from(start),
        }
    }

    /// ```text
    /// where_clause = 'where' where_item { ',' where_item } .
    /// where_item   = expr_ns [ ':' range_expr_ns ] | origin ':' origin .
    /// ```
    ///
    /// `where A is B, C: D, 'a: 'b` before a `{` or `;`.
    pub(super) fn where_clause(&mut self) -> List<WherePred> {
        if !self.advance_if(tt![where]) {
            return List::default();
        }
        let at = self.ast.begin::<WherePred>();
        loop {
            let pred = self.where_item();
            self.ast.push(pred);
            if !self.advance_if(tt![,]) || self.at(tt!['{']) || self.at(tt![;]) {
                break;
            }
        }
        self.ast.finish(at)
    }

    fn where_item(&mut self) -> WherePred {
        if self.at(tt![origin]) {
            let origin = self.origin();
            self.expect(tt![:]);
            return WherePred::Outlives { origin, bound: self.origin() };
        }
        let subject = self.expr_r(Restrictions::NO_STRUCT);
        if !self.advance_if(tt![:]) {
            return WherePred::Expr(subject);
        }
        let bound = self.range_expr(Restrictions::NO_STRUCT);
        WherePred::Bound { subject, bound }
    }

    /// ```text
    /// struct_decl = 'struct' [ '(' type ')' ] IDENT [ type_params ] [ where_clause ] field_decls .
    /// union_decl  = ( 'union' [ '(' type ')' ] | 'raw' 'union' ) IDENT [ type_params ]
    ///               [ where_clause ] field_decls .
    /// ```
    /// From the first of the keywords on. An `enum` is reported, and read as
    /// the union it would be.
    fn type_decl(&mut self) -> Option<ItemKind> {
        let raw = self.at_raw_union(0);
        if raw {
            self.advance();
        }
        if self.at(tt![enum]) {
            let span = self.token().span;
            self.error(ParseErrorKind::NoEnum, span);
        }
        let is_union = self.advance().kind != tt![struct];
        let backing_start = self.start();
        let mut backing = self.backing();
        if raw && backing.is_some() {
            let span = self.span_from(backing_start);
            self.error(ParseErrorKind::RawUnionTag, span);
            backing = None;
        }
        let name = self.ident();
        let params = self.type_params();
        let preds = self.where_clause();
        let kind = match (is_union, raw) {
            (false, _) => Fields::Struct,
            (true, false) => Fields::Union,
            (true, true) => Fields::RawUnion,
        };
        let FieldDecls { fields, blocks, open } = self.field_decls(kind, false);
        let decl = TypeDecl {
            raw,
            backing,
            name,
            params,
            preds,
            fields,
            blocks,
            open,
        };
        Some(if is_union { ItemKind::Union(decl) } else { ItemKind::Struct(decl) })
    }

    /// ```text
    /// field_decls = '{' { field_decl ( ',' | before '}' ) | comptime_block [ ',' ] } '}' .
    /// field_decl  = { DOC } { user_attrs } [ vis ] ( IDENT ':' type | IDENT [ '=' expr ] | '_' | type ) .
    /// ```
    ///
    /// `{ fields }` of a struct or union, named or anonymous.
    pub(super) fn field_decls(&mut self, kind: Fields, anonymous: bool) -> FieldDecls {
        let is_union = kind != Fields::Struct;
        let body_start = self.start();
        if !self.expect(tt!['{']) {
            return FieldDecls::default();
        }
        let at = self.ast.begin::<FieldDecl>();
        let blocks_at = self.ast.begin::<ExprId>();
        let mut named = false;
        let mut positional = false;
        let mut payloads = false;
        let mut open = None;
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if is_union && self.at(tt![_]) && (self.nth(1) != tt![:]) {
                let span = self.advance().span;
                open = Some(span);
                self.advance_if(tt![,]);
                if !self.at(tt!['}']) {
                    self.error(ParseErrorKind::OpenNotLast, span);
                }
                continue;
            }
            let start = self.start();
            if self.at_comptime_block() {
                let block = self.comptime_block();
                if anonymous {
                    let span = self.span_from(start);
                    self.error(ParseErrorKind::BlockInAnonymous, span);
                } else {
                    self.ast.push(block);
                }
                self.advance_if(tt![,]);
                continue;
            }
            let docs = self.take_docs();
            let user_attrs = self.user_attrs(starts_field, anonymous.then_some("fields of anonymous types"));
            let vis_start = self.start();
            let mut vis = self.visibility();
            if (kind == Fields::Union) && (vis != Visibility::Private) {
                let span = self.span_from(vis_start);
                self.error(ParseErrorKind::VariantVisibility, span);
                vis = Visibility::Private;
            }
            let (name, ty) = if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
                let name = self.ident();
                self.advance();
                named = true;
                (Some(name), Some(self.ty()))
            } else if self.at(tt![_]) && (self.nth(1) == tt![:]) {
                let span = self.advance().span;
                self.error(ParseErrorKind::UnderscoreField, span);
                self.advance();
                named = true;
                (Some(Ident { name: self.missing, span }), Some(self.ty()))
            } else if is_union && self.at(tt![ident]) && matches!(self.nth(1), tt![,] | tt!['}'] | tt![=]) {
                named = true;
                (Some(self.ident()), None)
            } else {
                if is_union {
                    let span = self.token().span;
                    self.error(ParseErrorKind::UnnamedUnionField, span);
                } else {
                    positional = true;
                }
                (None, Some(self.ty()))
            };
            let value_start = self.start();
            let mut value = None;
            if is_union && self.advance_if(tt![=]) {
                let given = self.expr();
                let span = self.span_from(value_start);
                if ty.is_some() {
                    self.error(ParseErrorKind::PayloadVariantValue, span);
                } else if anonymous || (kind == Fields::RawUnion) {
                    self.error(ParseErrorKind::VariantValue, span);
                } else {
                    value = Some(given);
                }
            }
            payloads |= ty.is_some();
            let span = self.span_from(start);
            self.ast
                .push(FieldDecl { docs, user_attrs, vis, name, ty, value, span });
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        self.expect(tt!['}']);
        if named && positional {
            let span = self.span_from(body_start);
            self.error(ParseErrorKind::MixedFields, span);
        }
        if let Some(span) = open
            && (payloads || anonymous || (kind != Fields::Union))
        {
            self.error(ParseErrorKind::OpenUnion, span);
        }
        let blocks = self.ast.finish(blocks_at);
        FieldDecls {
            fields: self.ast.finish(at),
            blocks,
            open: open.is_some(),
        }
    }

    /// ```text
    /// [ '(' type ')' ]
    /// ```
    /// The integer type a packed struct or a union's tag is held in.
    pub(super) fn backing(&mut self) -> Option<ExprId> {
        if !self.advance_if(tt!['(']) {
            return None;
        }
        let backing = self.ty();
        self.expect(tt![')']);
        Some(backing)
    }

    /// ```text
    /// members = '{' { member | ';' } '}' .
    /// ```
    /// The items inside the braces of a trait, an impl, or an `extern` block.
    fn members(&mut self, ctx: ItemContext) -> List<ItemId> {
        if !self.expect(tt!['{']) {
            return List::default();
        }
        let at = self.ast.begin::<ItemId>();
        self.item_list(ctx, true);
        self.expect(tt!['}']);
        self.ast.finish(at)
    }

    /// ```text
    /// trait_decl = [ 'unsafe' ] 'trait' IDENT [ type_params ] [ 'is' prefix_expr_ns ] [ where_clause ]
    ///              members .
    /// ```
    /// The caller has read the `unsafe`.
    pub(super) fn trait_decl(&mut self, is_unsafe: bool) -> TraitDecl {
        self.advance();
        let name = self.ident();
        let params = self.type_params();
        let supers = if self.advance_if(tt![is]) { Some(self.prefix_expr(Restrictions::NO_STRUCT)) } else { None };
        let preds = self.where_clause();
        let items = self.members(ItemContext::Trait);
        TraitDecl { is_unsafe, name, params, supers, preds, items }
    }

    /// ```text
    /// impl_decl = [ 'unsafe' ] 'impl' [ generic_params ] prefix_expr_ns [ 'for' prefix_expr_ns ]
    ///             [ where_clause ] members .
    /// ```
    /// The caller has read the `unsafe`.
    pub(super) fn impl_decl(&mut self, is_unsafe: bool) -> ImplDecl {
        self.advance();
        let generics = if self.at(tt![<]) { self.generic_params() } else { List::default() };
        let first = self.prefix_expr(Restrictions::NO_STRUCT);
        let (trait_ref, self_ty) = if self.advance_if(tt![for]) {
            (Some(first), self.prefix_expr(Restrictions::NO_STRUCT))
        } else {
            (None, first)
        };
        let preds = self.where_clause();
        let items = self.members(ItemContext::Impl);
        ImplDecl {
            is_unsafe,
            generics,
            trait_ref,
            self_ty,
            preds,
            items,
        }
    }

    /// ```text
    /// const_decl = 'const' IDENT [ type_params ] [ ':' type ] [ '=' expr ] ';' .
    /// ```
    ///
    /// What it may leave out depends on where it stands (`check_item`).
    pub(super) fn const_decl(&mut self) -> ConstDecl {
        self.advance();
        let name = self.ident();
        let params = self.type_params();
        let ty = if self.advance_if(tt![:]) { Some(self.ty()) } else { None };
        let value = if self.advance_if(tt![=]) { Some(self.expr()) } else { None };
        self.expect(tt![;]);
        ConstDecl { name, params, ty, value }
    }

    /// ```text
    /// static_decl = 'static' IDENT ':' type '=' expr ';' .
    /// ```
    /// The value is left out in an `extern` block (`check_item`).
    fn static_decl(&mut self) -> StaticDecl {
        self.advance();
        let name = self.ident();
        self.expect(tt![:]);
        let ty = self.ty();
        let value = self.advance_if(tt![=]).then(|| self.expr());
        self.expect(tt![;]);
        StaticDecl { name, ty, value }
    }

    /// ```text
    /// use_decl = 'use' path_head use_tail ';' .
    /// ```
    pub(super) fn use_decl(&mut self) -> UseTree {
        self.advance();
        let tree = self.use_tree();
        self.expect(tt![;]);
        tree
    }

    /// ```text
    /// path_head = IDENT | 'package' | 'super' { '::' 'super' } .
    /// use_tail  = { '::' IDENT } ( [ 'as' IDENT ] | '::' '{' [ use_group { ',' use_group } ] '}' ) .
    /// use_group = IDENT use_tail .
    /// ```
    ///
    /// Each path in a group continues the one before it. `package` and
    /// `super` are accepted as any segment, and name resolution reports
    /// them anywhere but at the head.
    pub(super) fn use_tree(&mut self) -> UseTree {
        let start = self.start();
        let at = self.ast.begin::<Ident>();
        let first = self.path_ident();
        self.ast.push(first);
        loop {
            if !self.at(tt![::]) {
                break;
            }
            if self.nth(1) == tt!['{'] {
                self.advance();
                self.advance();
                // The path ends here, before the group's own paths begin.
                let path = self.ast.finish(at);
                let trees = self.comma_list(tt!['}'], |p| p.use_tree());
                return UseTree {
                    path,
                    kind: UseKind::Group(trees),
                    span: self.span_from(start),
                };
            }
            self.advance();
            let name = self.path_ident();
            self.ast.push(name);
        }
        let path = self.ast.finish(at);
        let alias = if self.advance_if(tt![as]) { Some(self.ident()) } else { None };
        UseTree {
            path,
            kind: UseKind::Single { alias },
            span: self.span_from(start),
        }
    }

    /// ```text
    /// mod_decl = 'mod' IDENT '{' { inner_attrs } { item } '}' .
    /// ```
    ///
    /// The old `mod name;` is reported with a note on how modules are
    /// found now, and declares an empty module.
    pub(super) fn mod_decl(&mut self) -> ModDecl {
        self.advance();
        let name = self.ident();
        if self.at(tt![;]) {
            let span = self.advance().span;
            self.error(ParseErrorKind::ModWithoutBody, span);
            return ModDecl {
                name,
                attrs: List::default(),
                items: List::default(),
            };
        }
        self.expect(tt!['{']);
        let attrs = self.inner_attrs();
        let items = self.items(true);
        self.expect(tt!['}']);
        ModDecl { name, attrs, items }
    }
}

/// What a list of fields belongs to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fields {
    Struct,
    Union,
    RawUnion,
}

/// Whether `token` can start a field after its user attributes: a
/// visibility, a name, or a type.
fn starts_field(token: TokenKind) -> bool {
    matches!(
        token,
        tt![pub]
            | tt![_]
            | tt![ident]
            | tt![Self]
            | tt![package]
            | tt![super]
            | tt!['(']
            | tt!['[']
            | tt![&]
            | tt![&&]
            | tt![?]
            | tt![*]
            | tt![**]
            | tt![unsafe]
            | tt![extern]
            | tt![fn]
            | tt![struct]
            | tt![union]
            | tt![type]
    )
}

/// When a declaration keyword, at the start of a statement, declares an item
/// rather than starting a type expression.
#[derive(Clone, Copy)]
pub(super) enum Starts {
    Always,
    /// Before a name, possibly after a type in parentheses: `struct Name` and
    /// `union(u8) Name`, but not `struct { ... }`.
    Named,
    /// Before `fn` and a name, `trait`, or `impl`, after any qualifiers, and
    /// before what only `extern` starts: `unsafe fn f()`, but not the type
    /// `unsafe fn()` or `unsafe { ... }`.
    Qualified,
}

/// How a declaration keyword is parsed.
#[derive(Clone, Copy)]
pub(super) struct ItemRule {
    /// Whether it may start a member of a trait or impl.
    pub member: bool,
    /// Whether it may start an item of an `extern` block.
    pub foreign: bool,
    pub starts: Starts,
    /// Parses the declaration from its keyword on. `None` when it is broken
    /// off, which is reported.
    pub parse: fn(&mut Parser<'_>) -> Option<ItemKind>,
}

impl ItemRule {
    /// Whether such an item may stand in `ctx`.
    fn stands_in(&self, ctx: ItemContext) -> bool {
        match ctx {
            ItemContext::Module | ItemContext::Block => true,
            ItemContext::Trait | ItemContext::Impl => self.member,
            ItemContext::Foreign => self.foreign,
        }
    }
}

/// The declaration each keyword starts. To add a kind of item, add its
/// `ItemKind` variant, write its rule above, and add a row.
#[rustfmt::skip]
pub(super) const ITEMS: Table<ItemRule> = dispatch::table(&[
    (tt![fn],     ItemRule { member: true,  foreign: true,  starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![unsafe], ItemRule { member: true,  foreign: false, starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![extern], ItemRule { member: true,  foreign: false, starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![const],  ItemRule { member: true,  foreign: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Const(p.const_decl())) }),
    (tt![static], ItemRule { member: false, foreign: true,  starts: Starts::Always,    parse: |p| Some(ItemKind::Static(p.static_decl())) }),
    (tt![struct], ItemRule { member: false, foreign: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![union],  ItemRule { member: false, foreign: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![enum],   ItemRule { member: false, foreign: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![trait],  ItemRule { member: false, foreign: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Trait(p.trait_decl(false))) }),
    (tt![impl],   ItemRule { member: false, foreign: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Impl(p.impl_decl(false))) }),
    (tt![use],    ItemRule { member: false, foreign: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Use(p.use_decl())) }),
    (tt![mod],    ItemRule { member: false, foreign: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Mod(p.mod_decl())) }),
]);
