//! Item parsing: module and member item lists, attributes, functions,
//! type, trait, and impl declarations, constants, statics, `use`, and
//! `mod`. Each item becomes one `Item` in the AST arena. The item lists of
//! modules, traits, and impls hold their `ItemId`s in source order.

use super::{
    ItemContext, ParseErrorKind, Parser, Restrictions,
    dispatch::{self, Table},
    patterns::starts_pattern,
};
use crate::{ast::*, span::Span, token::TokenKind, tt};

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
        loop {
            match self.peek() {
                tt![eof] => break,
                tt!['}'] if inside_braces => break,
                tt![;] => {
                    self.advance();
                }
                _ => {
                    let before = self.pos;
                    if let Some(item) = self.item(ItemContext::Module) {
                        self.ast.push(item);
                    }
                    if self.pos == before {
                        self.advance();
                    }
                }
            }
        }
        self.ast.finish(at)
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
    pub(super) fn attrs(&mut self) -> (List<Attr>, List<ExprId>) {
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
    /// attr = IDENT [ '(' [ attr_arg { ',' attr_arg } ] ')' ] .
    /// ```
    pub(super) fn attr(&mut self) -> Attr {
        let start = self.start();
        let name = self.ident();
        let args = if self.advance_if(tt!['(']) {
            let paths = self.text(name.span) == "derive";
            self.comma_list(tt![')'], |p| p.attr_arg(paths))
        } else {
            List::default()
        };
        Attr { name, args, span: self.span_from(start) }
    }

    /// ```text
    /// attr_arg = path [ '(' expr ')' ] | literal .
    /// ```
    /// The arguments of `derive` and paths of several segments are looked up
    /// where the attribute is, so they are kept as expressions; any other
    /// single name belongs to the attribute. With `paths`, every name is one
    /// to look up.
    pub(super) fn attr_arg(&mut self, paths: bool) -> AttrArg {
        match self.peek() {
            tt![package] | tt![super] => AttrArg::Path(self.path()),
            tt![ident] if paths || (self.nth(1) == tt![::]) => AttrArg::Path(self.path()),
            tt![ident] => {
                let name = self.ident();
                let arg = self.advance_if(tt!['(']).then(|| {
                    let arg = self.expr();
                    self.expect(tt![')']);
                    arg
                });
                AttrArg::Name { name, arg }
            }
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] => {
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
    /// item      = { DOC } { attrs | user_attrs } [ vis ] item_body .
    /// item_body = fn_decl | const_decl | struct_decl | union_decl
    ///           | trait_decl | impl_decl | use_decl | mod_decl | static_decl .
    /// member    = { DOC } { attrs | user_attrs } [ vis ] ( fn_decl | const_decl ) .
    /// ```
    /// The keyword picks the declaration from `ITEMS`; in a trait or impl
    /// (`member`) only the rows marked as members are allowed.
    pub(super) fn item(&mut self, ctx: ItemContext) -> Option<ItemId> {
        let start = self.start();
        let docs_at = self.ast.begin::<Span>();
        self.push_docs();
        let user_start = self.start();
        let (attrs, user_attrs) = self.attrs();
        let user_span = self.span_from(user_start);
        let docs = self.ast.finish(docs_at);
        let vis = self.visibility();
        let member = matches!(ctx, ItemContext::Trait | ItemContext::Impl);
        let decl_start = self.start();
        let kind = match dispatch::rule(&ITEMS, self.peek()) {
            _ if self.at_raw_union(0) && !member => self.type_decl(),
            Some(rule) if rule.member || !member => (rule.parse)(self),
            _ if member => {
                self.error_expected("`fn` or `const`");
                self.recover_item();
                return None;
            }
            _ if (ctx == ItemContext::Module) && self.at_module_decl() => {
                let span = self.token().span;
                self.error(ParseErrorKind::DeclAtModuleLevel, span);
                self.recover_item();
                return None;
            }
            _ => {
                self.error_expected("item");
                self.recover_item();
                return None;
            }
        };
        let kind = kind?;
        self.check_item(ctx, &kind, decl_start);
        let span = self.span_from(start);
        // Spec 4.6.11; a `use` declares nothing of its own to describe.
        let refused = match kind {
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
        Some(self.ast.alloc_item(Item { docs, attrs, user_attrs, vis, kind, span }))
    }

    /// Whether a declaration starts at the cursor, which is at module level.
    fn at_module_decl(&self) -> bool {
        self.at(tt![mut]) || (self.at(tt![ident]) && matches!(self.nth(1), tt![:] | tt![:=]))
    }

    /// The restrictions on where an item stands (spec 3.1.2): which items are
    /// members, and what a constant may leave out. Parameters that are only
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
            ItemKind::Trait(_) | ItemKind::Impl(_) if member => {
                let found = tt![unsafe];
                self.error(ParseErrorKind::Expected { expected: "`fn` or `const`", found }, span);
            }
            _ => {}
        }
    }

    /// Whether the statement at the cursor is an item rather than an
    /// expression or a declaration: attributes, `pub`, or a declaration
    /// keyword that `declares` one. User attributes count only before one of
    /// these, since `[[a]]` is also an array.
    pub(super) fn at_block_item(&self) -> bool {
        let mut n = 0;
        while let Some(end) = self.past_user_attrs(n) {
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
                while matches!(self.nth(n), tt![unsafe] | tt![notrap] | tt![extern] | tt![str_lit]) {
                    n += 1;
                }
                match self.nth(n) {
                    tt![fn] => self.nth(n + 1) == tt![ident],
                    token => matches!(token, tt![trait] | tt![impl]),
                }
            }
        }
    }

    /// ```text
    /// fn_quals = [ 'unsafe' ] [ 'notrap' ] [ 'extern' STRING ] .
    /// ```
    /// A qualifier repeated or out of order is reported once, and counts.
    pub(super) fn fn_quals(&mut self) -> FnQuals {
        let mut quals = FnQuals::default();
        let mut reported = false;
        loop {
            let token = self.token();
            let late = match token.kind {
                tt![unsafe] => quals.is_unsafe || quals.notrap || quals.abi.is_some(),
                tt![notrap] => quals.notrap || quals.abi.is_some(),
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
                tt![notrap] => quals.notrap = true,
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

    /// A declaration that starts with a qualifier: a function, or an `unsafe`
    /// trait or impl.
    fn qualified_item(&mut self) -> Option<ItemKind> {
        let start = self.start();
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
        if quals.notrap || quals.abi.is_some() {
            self.error(ParseErrorKind::FnQualifier, span);
        }
        Some(kind)
    }

    /// ```text
    /// fn_decl = fn_quals 'fn' IDENT [ generic_params ] '(' [ param { ',' param } ] ')'
    ///           [ ':' prefix_expr_ns ] [ where_clause ] ( block | ';' ) .
    /// ```
    /// The caller has read the qualifiers.
    pub(super) fn fn_decl(&mut self, quals: FnQuals) -> FnDecl {
        self.advance();
        let name = self.ident();
        let generics = if self.at(tt![<]) { self.generic_params() } else { List::default() };
        self.expect(tt!['(']);
        let params = self.comma_list(tt![')'], |p| p.param(false));
        let ret = self.ret_type(Restrictions::NO_STRUCT);
        let preds = self.where_clause();
        let body = if self.at(tt!['{']) {
            Some(self.block())
        } else {
            self.expect(tt![;]);
            None
        };
        FnDecl { quals, name, generics, params, ret, preds, body }
    }

    /// ```text
    /// [ ':' prefix_expr ]
    /// ```
    ///
    /// `: R` after a parameter list, parsed at prefix level so the type ends
    /// before any operator.
    pub(super) fn ret_type(&mut self, r: Restrictions) -> Option<ExprId> {
        if self.advance_if(tt![:]) {
            return Some(self.prefix_expr(r));
        }
        if self.at(tt![->]) {
            let span = self.token().span;
            self.error(ParseErrorKind::ArrowReturnType, span);
            self.advance();
            return Some(self.prefix_expr(r));
        }
        None
    }

    /// ```text
    /// param         = { user_attrs } [ 'comptime' ] pattern_single ':' type .
    /// closure_param = [ 'comptime' ] pattern_single [ ':' prefix_expr ] .
    /// ```
    ///
    /// A function's parameter, or a closure's when `closure`.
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
            Some(if closure { self.prefix_expr(Restrictions::NONE) } else { self.ty() })
        } else {
            if !closure {
                let span = self.ast[pat].span;
                self.error(ParseErrorKind::MissingParamType, span);
            }
            None
        };
        Param {
            user_attrs,
            comptime,
            pat,
            ty,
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
        let name = self.origin_name();
        let outlives = if self.advance_if(tt![:]) { Some(self.origin()) } else { None };
        GenericParam {
            name,
            kind: GenericKind::Origin { outlives },
            span: self.span_from(start),
        }
    }

    /// ```text
    /// where_clause = 'where' where_item { ',' where_item } .
    /// where_item   = expr_ns [ ':' range_expr_ns ] | ORIGIN ':' origin .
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
            let origin = self.origin_name();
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
    /// struct_decl = [ 'linear' ] 'struct' [ '(' type ')' ] IDENT [ type_params ]
    ///               [ where_clause ] field_decls .
    /// union_decl  = [ 'linear' ] ( 'union' [ '(' type ')' ] | 'raw' 'union' ) IDENT
    ///               [ type_params ] [ where_clause ] field_decls .
    /// ```
    /// From the first of the keywords on. An `enum` is reported, and read as
    /// the union it would be.
    fn type_decl(&mut self) -> Option<ItemKind> {
        let linear = self.advance_if(tt![linear]);
        let raw = self.at_raw_union(0);
        if raw {
            self.advance();
        }
        if self.at(tt![enum]) {
            let span = self.token().span;
            self.error(ParseErrorKind::NoEnum, span);
        }
        let is_union = self.at(tt![union]) || self.at(tt![enum]);
        if !is_union && !self.at(tt![struct]) {
            self.error_expected("`struct` or `union`");
            self.recover_item();
            return None;
        }
        self.advance();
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
        let fields = self.field_decls(kind, false);
        let decl = TypeDecl { linear, raw, backing, name, params, preds, fields };
        Some(if is_union { ItemKind::Union(decl) } else { ItemKind::Struct(decl) })
    }

    /// ```text
    /// field_decls = '{' [ field_decl { ',' field_decl } ] '}' .
    /// field_decl  = { DOC } { user_attrs } [ vis ] ( IDENT ':' type | IDENT [ '=' expr ] | type ) .
    /// ```
    ///
    /// `{ fields }` of a struct or union, named or anonymous.
    pub(super) fn field_decls(&mut self, kind: Fields, anonymous: bool) -> List<FieldDecl> {
        let is_union = kind != Fields::Struct;
        let body_start = self.start();
        if !self.expect(tt!['{']) {
            return List::default();
        }
        let at = self.ast.begin::<FieldDecl>();
        let mut named = false;
        let mut positional = false;
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            let start = self.start();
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
        self.ast.finish(at)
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
    pub(super) fn members(&mut self, ctx: ItemContext) -> List<ItemId> {
        self.members_and_derive(ctx, None)
    }

    /// `members`, where, with `derive`, a `derive_block` may stand among
    /// them; what it holds is put there.
    ///
    /// ```text
    /// '{' { member | derive_block | ';' } '}'
    /// derive_block = 'derive' members .
    /// ```
    fn members_and_derive(&mut self, ctx: ItemContext, mut derive: Option<&mut Option<List<ItemId>>>) -> List<ItemId> {
        if !self.expect(tt!['{']) {
            return List::default();
        }
        let at = self.ast.begin::<ItemId>();
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if self.advance_if(tt![;]) {
                continue;
            }
            // `derive` is a word only here, before a `{` (spec 6.7.1).
            if let Some(block) = derive.as_deref_mut()
                && self.at(tt![ident])
                && (self.nth(1) == tt!['{'])
                && (self.text(self.token().span) == "derive")
            {
                let word = self.advance().span;
                let items = self.members(ItemContext::Impl);
                if block.is_some() {
                    self.error(ParseErrorKind::SecondDerive, word);
                } else {
                    *block = Some(items);
                }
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
        self.expect(tt!['}']);
        self.ast.finish(at)
    }

    /// ```text
    /// trait_decl = [ 'unsafe' ] 'trait' IDENT [ type_params ] [ 'is' prefix_expr_ns ]
    ///              [ where_clause ] '{' { member | derive_block | ';' } '}' .
    /// ```
    /// The caller has read the `unsafe`.
    pub(super) fn trait_decl(&mut self, is_unsafe: bool) -> TraitDecl {
        self.advance();
        let name = self.ident();
        let params = self.type_params();
        let supers = if self.advance_if(tt![is]) { Some(self.prefix_expr(Restrictions::NO_STRUCT)) } else { None };
        let preds = self.where_clause();
        let mut derive = None;
        let items = self.members_and_derive(ItemContext::Trait, Some(&mut derive));
        TraitDecl {
            is_unsafe,
            name,
            params,
            supers,
            preds,
            items,
            derive,
        }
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
    fn static_decl(&mut self) -> StaticDecl {
        self.advance();
        let name = self.ident();
        self.expect(tt![:]);
        let ty = self.ty();
        self.expect(tt![=]);
        let value = self.expr();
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
            | tt![notrap]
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
    /// Before `fn` and a name, `trait`, or `impl`, after any qualifiers:
    /// `notrap fn f()`, but not the type `notrap fn()` or `unsafe { ... }`.
    Qualified,
}

/// How a declaration keyword is parsed.
#[derive(Clone, Copy)]
pub(super) struct ItemRule {
    /// Whether it may start a member of a trait or impl.
    pub member: bool,
    pub starts: Starts,
    /// Parses the declaration from its keyword on. `None` when it is broken
    /// off, which is reported.
    pub parse: fn(&mut Parser<'_>) -> Option<ItemKind>,
}

/// The declaration each keyword starts. To add a kind of item, add its
/// `ItemKind` variant, write its rule above, and add a row.
#[rustfmt::skip]
pub(super) const ITEMS: Table<ItemRule> = dispatch::table(&[
    (tt![fn],     ItemRule { member: true,  starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![unsafe], ItemRule { member: true,  starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![notrap], ItemRule { member: true,  starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![extern], ItemRule { member: true,  starts: Starts::Qualified, parse: |p| p.qualified_item() }),
    (tt![const],  ItemRule { member: true,  starts: Starts::Always,    parse: |p| Some(ItemKind::Const(p.const_decl())) }),
    (tt![static], ItemRule { member: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Static(p.static_decl())) }),
    (tt![struct], ItemRule { member: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![union],  ItemRule { member: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![linear], ItemRule { member: false, starts: Starts::Always,    parse: |p| p.type_decl() }),
    (tt![enum],   ItemRule { member: false, starts: Starts::Named,     parse: |p| p.type_decl() }),
    (tt![trait],  ItemRule { member: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Trait(p.trait_decl(false))) }),
    (tt![impl],   ItemRule { member: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Impl(p.impl_decl(false))) }),
    (tt![use],    ItemRule { member: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Use(p.use_decl())) }),
    (tt![mod],    ItemRule { member: false, starts: Starts::Always,    parse: |p| Some(ItemKind::Mod(p.mod_decl())) }),
]);
