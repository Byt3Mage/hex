//! Item parsing: module and member item lists, attributes, functions,
//! type, enum, trait and impl declarations, constants, `use` and `mod`. Each item becomes one `Item` in the AST arena. The item lists of
//! modules, traits and impls hold their `ItemId`s in source order.

use super::{
    ItemContext, ParseErrorKind, Parser, Restrictions,
    dispatch::{self, Table},
};
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    /// ```text
    /// file = { item } .
    /// mod_decl = 'mod' IDENT ( ';' | '{' { item } '}' ) .
    /// ```
    ///
    /// The items of a file, or of an inline module's braces when
    /// `inside_braces`, where a `}` ends them.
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
            if self.advance_if(tt![#]) {
                self.expect(tt!['[']);
                self.comma_items(tt![']'], |p| p.attr());
            } else if self.at_user_attrs() {
                self.user_attr_group();
            } else {
                break;
            }
            self.push_docs();
        }
        let user = self.ast.finish(user_at);
        (self.ast.finish(at), user)
    }

    /// Whether a group of user attributes starts here: `[[` whose second
    /// bracket's match is followed at once by `]`. Where a type or pattern
    /// may start too, a nested array such as `[[int; 2]; 3]` is not one
    /// (spec 4.6.8).
    pub(super) fn at_user_attrs(&self) -> bool {
        if !(self.at(tt!['[']) && (self.nth(1) == tt!['['])) {
            return false;
        }
        let mut depth = 0usize;
        let mut n = 1;
        loop {
            match self.nth(n) {
                tt!['['] | tt!['('] | tt!['{'] => depth += 1,
                tt![']'] | tt![')'] | tt!['}'] => {
                    depth -= 1;
                    if depth == 0 {
                        return (self.nth(n) == tt![']']) && (self.nth(n + 1) == tt![']']);
                    }
                }
                tt![eof] => return false,
                _ => {}
            }
            n += 1;
        }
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
    /// number of `[[...]]` groups. Where `refused` names what carries
    /// none (spec 4.6.11), they are reported and dropped.
    pub(super) fn user_attrs(&mut self, refused: Option<&'static str>) -> List<ExprId> {
        let start = self.start();
        let at = self.ast.begin::<ExprId>();
        while self.at_user_attrs() {
            self.user_attr_group();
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
    ///
    /// `name` or `name(args)`, where each argument is a name or a literal.
    pub(super) fn attr(&mut self) -> Attr {
        let start = self.start();
        let name = self.ident();
        let args = if self.advance_if(tt!['(']) {
            self.comma_list(tt![')'], |p| p.attr_arg())
        } else {
            List::default()
        };
        Attr { name, args, span: self.span_from(start) }
    }

    /// ```text
    /// attr_arg = IDENT | literal .
    /// ```
    pub(super) fn attr_arg(&mut self) -> AttrArg {
        match self.peek() {
            tt![ident] => AttrArg::Name(self.ident()),
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] => {
                let start = self.start();
                match self.literal_value() {
                    Some((lit, span)) => AttrArg::Lit { lit, span },
                    // An internal error is reported; the argument stands
                    // for it.
                    None => AttrArg::Name(Ident { name: self.missing, span: Span::new(start, start) }),
                }
            }
            _ => {
                self.error_expected("attribute argument");
                let at = self.start();
                AttrArg::Name(Ident { name: self.missing, span: Span::new(at, at) })
            }
        }
    }

    /// ```text
    /// item      = { DOC } { attrs | user_attrs } [ vis ] item_body .
    /// item_body = fn_decl | const_decl | struct_decl | union_decl | enum_decl
    ///           | trait_decl | impl_decl | use_decl | mod_decl .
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
        // `unsafe fn` and `unsafe impl` do not exist: reported, and the item
        // is parsed without it.
        if self.at(tt![unsafe]) && matches!(self.nth(1), tt![fn] | tt![impl] | tt![trait]) {
            let span = self.advance().span;
            self.error(ParseErrorKind::UnsafeItem, span);
        }
        let member = matches!(ctx, ItemContext::Trait | ItemContext::Impl);
        let kind = match dispatch::rule(&ITEMS, self.peek()) {
            Some(rule) if rule.member || !member => (rule.parse)(self),
            _ if member => {
                self.error_expected("`fn` or `const`");
                self.recover_item();
                return None;
            }
            _ if (ctx == ItemContext::Module) && (self.at(tt![let]) || self.at(tt![var])) => {
                let span = self.token().span;
                self.error(ParseErrorKind::LocalAtModuleLevel, span);
                self.advance();
                self.recover_item();
                return None;
            }
            _ => {
                self.error_expected("item");
                self.recover_item();
                return None;
            }
        };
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

    /// ```text
    /// fn_decl = 'fn' IDENT [ generic_params ] '(' [ param { ',' param } ] ')'
    ///           [ ':' prefix_expr ] [ where_clause ] ( block | ';' ) .
    /// ```
    pub(super) fn fn_decl(&mut self) -> FnDecl {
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
        FnDecl { name, generics, params, ret, preds, body }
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
        let user_attrs = self.user_attrs(closure.then_some("closure parameters"));
        let comptime = self.advance_if(tt![comptime]);
        let pat = self.pattern_single();
        if comptime && self.pat_has_var(pat) {
            let span = self.ast[pat].span;
            self.error(ParseErrorKind::ComptimeVarParam, span);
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

    pub(super) fn pat_has_var(&self, pat: PatId) -> bool {
        crate::stack::deep(|| match &self.ast[pat].kind {
            PatKind::Bind { mutable, .. } => *mutable,
            PatKind::Struct { fields, .. } => self.ast.list(*fields).iter().any(|field| match field {
                FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => self.pat_has_var(*pat),
            }),
            PatKind::Or(alternatives) => self.ast.list(*alternatives).iter().any(|alt| self.pat_has_var(*alt)),
            PatKind::Present(inner) => self.pat_has_var(*inner),
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Path(_)
            | PatKind::Range { .. }
            | PatKind::EnumVariant(_)
            | PatKind::Error => false,
        })
    }

    /// ```text
    /// generic_params = '<' [ generic_param { ',' generic_param } ] '>' .
    /// generic_param  = IDENT [ ':' range_expr ] .
    /// ```
    ///
    /// `<T, N: int>`, ending at a `>` that may be split off a longer token.
    pub(super) fn generic_params(&mut self) -> List<GenericParam> {
        self.advance();
        let at = self.ast.begin::<GenericParam>();
        while !self.at_gt() && !self.at(tt![eof]) {
            let start = self.start();
            let name = self.ident();
            let kind = if self.advance_if(tt![:]) { Some(self.range_expr(Restrictions::NO_GT)) } else { None };
            let span = self.span_from(start);
            self.ast.push(GenericParam { name, kind, span });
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
    /// type_params = '(' [ IDENT ':' type { ',' IDENT ':' type } ] ')' .
    /// ```
    ///
    /// `(T: type, W: int)` on a struct, union or trait.
    pub(super) fn type_params(&mut self) -> List<TypeParam> {
        if !self.advance_if(tt!['(']) {
            return List::default();
        }
        self.comma_list(tt![')'], |p| {
            let start = p.start();
            let name = p.ident();
            p.expect(tt![:]);
            let ty = p.ty();
            TypeParam { name, ty, span: p.span_from(start) }
        })
    }

    /// ```text
    /// where_clause = 'where' where_item { ',' where_item } .
    /// where_item   = expr_ns [ ':' range_expr_ns ] .
    /// ```
    ///
    /// `where A is B, C: D` before a `{` or `;`. `C: D` states the type of
    /// the associated type `C`, and is kept as an `is` test marked as a
    /// fact.
    pub(super) fn where_clause(&mut self) -> List<ExprId> {
        if !self.advance_if(tt![where]) {
            return List::default();
        }
        let at = self.ast.begin::<ExprId>();
        loop {
            let start = self.start();
            let mut pred = self.expr_r(Restrictions::NO_STRUCT);
            if self.advance_if(tt![:]) {
                let rhs = self.range_expr(Restrictions::NO_STRUCT);
                let kind = ExprKind::Is { lhs: pred, rhs, fact: true };
                pred = self.new_expr(kind, self.span_from(start));
            }
            self.ast.push(pred);
            if !self.advance_if(tt![,]) || self.at(tt!['{']) || self.at(tt![;]) {
                break;
            }
        }
        self.ast.finish(at)
    }

    /// ```text
    /// struct_decl = 'struct' IDENT [ type_params ] [ where_clause ] field_decls .
    /// union_decl  = 'union' IDENT [ type_params ] [ where_clause ] field_decls .
    /// ```
    pub(super) fn struct_decl(&mut self, is_union: bool) -> TypeDecl {
        self.advance();
        let name = self.ident();
        let params = self.type_params();
        let preds = self.where_clause();
        let fields = self.field_decls(is_union, false);
        TypeDecl { name, params, preds, fields }
    }

    /// ```text
    /// field_decls = '{' [ field_decl { ',' field_decl } ] '}' .
    /// field_decl  = { DOC } { user_attrs } [ vis ] ( IDENT ':' type | IDENT | type ) .
    /// ```
    ///
    /// `{ fields }` of a struct or union, named or anonymous.
    pub(super) fn field_decls(&mut self, is_union: bool, anonymous: bool) -> List<FieldDecl> {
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
            let user_attrs = self.user_attrs(anonymous.then_some("fields of anonymous types"));
            let vis = self.visibility();
            let (name, ty) = if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
                let name = self.ident();
                self.advance();
                named = true;
                (Some(name), Some(self.ty()))
            } else if is_union && self.at(tt![ident]) && matches!(self.nth(1), tt![,] | tt!['}']) {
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
            let span = self.span_from(start);
            self.ast.push(FieldDecl { docs, user_attrs, vis, name, ty, span });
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
    pub(super) fn enum_backing(&mut self) -> Option<ExprId> {
        if !self.advance_if(tt!['(']) {
            return None;
        }
        let backing = self.ty();
        self.expect(tt![')']);
        Some(backing)
    }

    /// ```text
    /// enum_decl = 'enum' [ '(' type ')' ] IDENT variants .
    /// ```
    pub(super) fn enum_decl(&mut self) -> EnumDecl {
        self.advance();
        let backing = self.enum_backing();
        let name = self.ident();
        let variants = self.variants(false);
        EnumDecl { name, backing, variants }
    }

    /// ```text
    /// variants = '{' [ variant { ',' variant } ] '}' .
    /// variant  = { DOC } { user_attrs } IDENT [ '=' expr ] .
    /// ```
    pub(super) fn variants(&mut self, anonymous: bool) -> List<Variant> {
        if !self.expect(tt!['{']) {
            return List::default();
        }
        self.comma_list(tt!['}'], |p| {
            let start = p.start();
            let docs = p.take_docs();
            let user_attrs = p.user_attrs(anonymous.then_some("variants of anonymous enums"));
            let name = p.ident();
            let value = if p.advance_if(tt![=]) { Some(p.expr()) } else { None };
            Variant {
                docs,
                user_attrs,
                name,
                value,
                span: p.span_from(start),
            }
        })
    }

    /// ```text
    /// members = '{' { member | ';' } '}' .
    /// ```
    pub(super) fn members(&mut self, ctx: ItemContext) -> List<ItemId> {
        if !self.expect(tt!['{']) {
            return List::default();
        }
        let at = self.ast.begin::<ItemId>();
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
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
        self.expect(tt!['}']);
        self.ast.finish(at)
    }

    /// ```text
    /// trait_decl = 'trait' IDENT [ type_params ] [ 'is' prefix_expr_ns ] [ where_clause ] members .
    /// ```
    pub(super) fn trait_decl(&mut self) -> TraitDecl {
        self.advance();
        let name = self.ident();
        let params = self.type_params();
        let supers = if self.advance_if(tt![is]) { Some(self.prefix_expr(Restrictions::NO_STRUCT)) } else { None };
        let preds = self.where_clause();
        let items = self.members(ItemContext::Trait);
        TraitDecl { name, params, supers, preds, items }
    }

    /// ```text
    /// impl_decl = 'impl' [ generic_params ] prefix_expr_ns [ 'for' prefix_expr_ns ]
    ///             [ where_clause ] members .
    /// ```
    pub(super) fn impl_decl(&mut self) -> ImplDecl {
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
        ImplDecl { generics, trait_ref, self_ty, preds, items }
    }

    /// ```text
    /// const_decl = 'const' IDENT [ type_params ] [ ':' type ] [ '=' expr ] ';' .
    /// ```
    ///
    /// The checker requires the type and the value of a constant with
    /// parameters, and rejects parameters on a member.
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
    /// mod_decl = 'mod' IDENT '{' { item } '}' .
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
            return ModDecl { name, items: List::default() };
        }
        self.expect(tt!['{']);
        let items = self.items(true);
        self.expect(tt!['}']);
        ModDecl { name, items }
    }
}

/// How a declaration keyword is parsed.
#[derive(Clone, Copy)]
pub(super) struct ItemRule {
    /// Whether it may be a member of a trait or impl.
    pub member: bool,
    /// Whether, as a statement in a block, it declares an item only when a
    /// name follows (`struct Name { … }`); otherwise it starts a type
    /// expression (`struct { … }`).
    pub named: bool,
    /// Parses the declaration from its keyword on.
    pub parse: fn(&mut Parser<'_>) -> ItemKind,
}

/// The declaration each keyword starts. To add a kind of item, add its
/// `ItemKind` variant, write its rule above, and add a row.
#[rustfmt::skip]
pub(super) const ITEMS: Table<ItemRule> = dispatch::table(&[
    (tt![fn],     ItemRule { member: true,  named: true,  parse: |p| ItemKind::Fn(p.fn_decl()) }),
    (tt![const],  ItemRule { member: true,  named: false, parse: |p| ItemKind::Const(p.const_decl()) }),
    (tt![struct], ItemRule { member: false, named: true,  parse: |p| ItemKind::Struct(p.struct_decl(false)) }),
    (tt![union],  ItemRule { member: false, named: true,  parse: |p| ItemKind::Union(p.struct_decl(true)) }),
    (tt![enum],   ItemRule { member: false, named: true,  parse: |p| ItemKind::Enum(p.enum_decl()) }),
    (tt![trait],  ItemRule { member: false, named: false, parse: |p| ItemKind::Trait(p.trait_decl()) }),
    (tt![impl],   ItemRule { member: false, named: false, parse: |p| ItemKind::Impl(p.impl_decl()) }),
    (tt![use],    ItemRule { member: false, named: false, parse: |p| ItemKind::Use(p.use_decl()) }),
    (tt![mod],    ItemRule { member: false, named: false, parse: |p| ItemKind::Mod(p.mod_decl()) }),
]);
