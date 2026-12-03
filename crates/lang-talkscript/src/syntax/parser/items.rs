//! Item parsing: module and member item lists, attributes, functions,
//! type, enum, trait and impl declarations, constants, globals, `use` and
//! `mod`. Each item becomes one `Item` in the AST arena. The item lists of
//! modules, traits and impls hold their `ItemId`s in source order.

use super::{ItemContext, ParseErrorKind, Parser, Restrictions};
use crate::{
    syntax::{ast::*, span::Span},
    tt,
};

impl Parser<'_> {
    pub(super) fn parse_module_items(&mut self, inside_braces: bool) -> Vec<ItemId> {
        let mut items = Vec::new();
        loop {
            match self.peek() {
                tt![eof] => break,
                tt!['}'] if inside_braces => break,
                tt![;] => {
                    self.advance();
                }
                _ => {
                    let before = self.pos;
                    if let Some(item) = self.parse_item(ItemContext::Module) {
                        items.push(item);
                    }
                    if self.pos == before {
                        self.advance();
                    }
                }
            }
        }
        items
    }

    /// Any number of `#[a, b(x, 1)]` groups before an item. Doc comments
    /// between the groups belong to the item too.
    pub(super) fn parse_attrs(&mut self, docs: &mut Vec<Span>) -> Vec<Attr> {
        let mut attrs = Vec::new();
        while self.advance_if(tt![#]) {
            self.expect(tt!['[']);
            let group = self.comma_list(tt![']'], |p| p.parse_attr());
            attrs.extend(group);
            docs.extend(self.take_docs());
        }
        attrs
    }

    /// `name` or `name(args)`, where each argument is a name or a literal.
    pub(super) fn parse_attr(&mut self) -> Attr {
        let start = self.start();
        let name = self.ident();
        let args = if self.advance_if(tt!['(']) {
            self.comma_list(tt![')'], |p| p.parse_attr_arg())
        } else {
            Vec::new()
        };
        Attr { name, args, span: self.span_from(start) }
    }

    pub(super) fn parse_attr_arg(&mut self) -> AttrArg {
        match self.peek() {
            tt![ident] => AttrArg::Name(self.ident()),
            tt![int_lit] | tt![float_lit] | tt![str_lit] | tt![char_lit] | tt![true] | tt![false] | tt![null] => {
                let (lit, span) = self.literal_value();
                AttrArg::Lit { lit, span }
            }
            _ => {
                self.error_expected("attribute argument");
                let at = self.start();
                AttrArg::Name(Ident { name: self.missing, span: Span::new(at, at) })
            }
        }
    }

    pub(super) fn parse_item(&mut self, ctx: ItemContext) -> Option<ItemId> {
        let start = self.start();
        let mut docs = self.take_docs();
        let attrs = self.parse_attrs(&mut docs);
        let vis = if self.advance_if(tt![pub]) { Visibility::Pub } else { Visibility::Private };
        let member = matches!(ctx, ItemContext::Trait | ItemContext::Impl);
        let kind = match self.peek() {
            tt![fn] => ItemKind::Fn(self.parse_fn()),
            tt![const] => ItemKind::Const(self.parse_const()),
            _ if member => {
                self.error_expected("`fn` or `const`");
                self.recover_item();
                return None;
            }
            tt![struct] => ItemKind::Struct(self.parse_type_decl(false)),
            tt![union] => ItemKind::Union(self.parse_type_decl(true)),
            tt![enum] => ItemKind::Enum(self.parse_enum_decl()),
            tt![trait] => ItemKind::Trait(self.parse_trait()),
            tt![impl] => ItemKind::Impl(self.parse_impl()),
            tt![use] => ItemKind::Use(self.parse_use()),
            tt![mod] => ItemKind::Mod(self.parse_mod()),
            tt![var] if ctx == ItemContext::Module => ItemKind::Global(self.parse_global()),
            tt![let] if ctx == ItemContext::Module => {
                let span = self.token().span;
                self.error(ParseErrorKind::LetAtModuleLevel, span);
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
        Some(self.ast.alloc_item(Item { docs, attrs, vis, kind, span }))
    }

    pub(super) fn parse_fn(&mut self) -> FnDecl {
        self.advance();
        let name = self.ident();
        let generics = if self.at(tt![<]) { self.parse_generic_params() } else { Vec::new() };
        self.expect(tt!['(']);
        let params = self.comma_list(tt![')'], |p| p.parse_param(false));
        let ret = self.parse_ret_type(Restrictions::NO_STRUCT);
        let preds = self.parse_where();
        let body = if self.at(tt!['{']) {
            Some(self.parse_block())
        } else {
            self.expect(tt![;]);
            None
        };
        FnDecl { name, generics, params, ret, preds, body }
    }

    /// `: R` after a parameter list, parsed at prefix level so the type ends
    /// before any operator.
    pub(super) fn parse_ret_type(&mut self, r: Restrictions) -> Option<ExprId> {
        if self.advance_if(tt![:]) {
            return Some(self.parse_prefix(r));
        }
        if self.at(tt![->]) {
            let span = self.token().span;
            self.error(ParseErrorKind::ArrowReturnType, span);
            self.advance();
            return Some(self.parse_prefix(r));
        }
        None
    }

    pub(super) fn parse_param(&mut self, closure: bool) -> Param {
        let start = self.start();
        let comptime = self.advance_if(tt![comptime]);
        let pat = self.parse_pattern_single();
        if comptime && self.pat_has_var(pat) {
            let span = self.ast[pat].span;
            self.error(ParseErrorKind::ComptimeVarParam, span);
        }
        let ty = if self.advance_if(tt![:]) {
            // A closure parameter's type ends before the closing `|`.
            Some(if closure { self.parse_prefix(Restrictions::NONE) } else { self.parse_type() })
        } else {
            if !closure {
                let span = self.ast[pat].span;
                self.error(ParseErrorKind::MissingParamType, span);
            }
            None
        };
        Param { comptime, pat, ty, span: self.span_from(start) }
    }

    pub(super) fn pat_has_var(&self, pat: PatId) -> bool {
        match &self.ast[pat].kind {
            PatKind::Bind { mutable, .. } => *mutable,
            PatKind::Struct { fields, .. } => fields.iter().any(|field| match field {
                FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => self.pat_has_var(*pat),
            }),
            PatKind::Or(alternatives) => alternatives.iter().any(|alt| self.pat_has_var(*alt)),
            PatKind::Present(inner) => self.pat_has_var(*inner),
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Path(_)
            | PatKind::Range { .. }
            | PatKind::EnumVariant(_)
            | PatKind::Error => false,
        }
    }

    /// `<T, N: int>`, ending at a `>` that may be split off a longer token.
    pub(super) fn parse_generic_params(&mut self) -> Vec<GenericParam> {
        self.advance();
        let mut params = Vec::new();
        while !self.at_gt() && !self.at(tt![eof]) {
            let start = self.start();
            let name = self.ident();
            let kind = if self.advance_if(tt![:]) { Some(self.parse_range(Restrictions::NO_GT)) } else { None };
            params.push(GenericParam { name, kind, span: self.span_from(start) });
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        if !self.advance_gt() {
            self.error_expected("`>`");
        }
        params
    }

    /// `(T: type, W: int)` on a struct, union or trait.
    pub(super) fn parse_type_params(&mut self) -> Vec<TypeParam> {
        if !self.advance_if(tt!['(']) {
            return Vec::new();
        }
        self.comma_list(tt![')'], |p| {
            let start = p.start();
            let name = p.ident();
            p.expect(tt![:]);
            let ty = p.parse_type();
            TypeParam { name, ty, span: p.span_from(start) }
        })
    }

    /// `where A is B, C is D` before a `{` or `;`.
    pub(super) fn parse_where(&mut self) -> Vec<ExprId> {
        let mut preds = Vec::new();
        if !self.advance_if(tt![where]) {
            return preds;
        }
        loop {
            preds.push(self.expr_r(Restrictions::NO_STRUCT));
            if !self.advance_if(tt![,]) || self.at(tt!['{']) || self.at(tt![;]) {
                break;
            }
        }
        preds
    }

    pub(super) fn parse_type_decl(&mut self, is_union: bool) -> TypeDecl {
        self.advance();
        let name = self.ident();
        let params = self.parse_type_params();
        let preds = self.parse_where();
        let fields = self.parse_field_decls(is_union);
        TypeDecl { name, params, preds, fields }
    }

    /// `{ fields }` of a struct or union, named or anonymous.
    pub(super) fn parse_field_decls(&mut self, is_union: bool) -> Vec<FieldDecl> {
        let body_start = self.start();
        let mut fields = Vec::new();
        if !self.expect(tt!['{']) {
            return fields;
        }
        let mut named = false;
        let mut positional = false;
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            let start = self.start();
            let docs = self.take_docs();
            let vis = if self.advance_if(tt![pub]) { Visibility::Pub } else { Visibility::Private };
            let (name, ty) = if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
                let name = self.ident();
                self.advance();
                named = true;
                (Some(name), Some(self.parse_type()))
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
                (None, Some(self.parse_type()))
            };
            fields.push(FieldDecl { docs, vis, name, ty, span: self.span_from(start) });
            if !self.advance_if(tt![,]) {
                break;
            }
        }
        self.expect(tt!['}']);
        if named && positional {
            let span = self.span_from(body_start);
            self.error(ParseErrorKind::MixedFields, span);
        }
        fields
    }

    pub(super) fn parse_enum_backing(&mut self) -> Option<ExprId> {
        if !self.advance_if(tt!['(']) {
            return None;
        }
        let backing = self.parse_type();
        self.expect(tt![')']);
        Some(backing)
    }

    pub(super) fn parse_enum_decl(&mut self) -> EnumDecl {
        self.advance();
        let backing = self.parse_enum_backing();
        let name = self.ident();
        let variants = self.parse_variants();
        EnumDecl { name, backing, variants }
    }

    pub(super) fn parse_variants(&mut self) -> Vec<Variant> {
        if !self.expect(tt!['{']) {
            return Vec::new();
        }
        self.comma_list(tt!['}'], |p| {
            let start = p.start();
            let docs = p.take_docs();
            let name = p.ident();
            let value = if p.advance_if(tt![=]) { Some(p.parse_expr()) } else { None };
            Variant { docs, name, value, span: p.span_from(start) }
        })
    }

    pub(super) fn parse_member_items(&mut self, ctx: ItemContext) -> Vec<ItemId> {
        let mut items = Vec::new();
        if !self.expect(tt!['{']) {
            return items;
        }
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            if self.advance_if(tt![;]) {
                continue;
            }
            let before = self.pos;
            if let Some(item) = self.parse_item(ctx) {
                items.push(item);
            }
            if self.pos == before {
                self.advance();
            }
        }
        self.expect(tt!['}']);
        items
    }

    pub(super) fn parse_trait(&mut self) -> TraitDecl {
        self.advance();
        let name = self.ident();
        let params = self.parse_type_params();
        let supers = if self.advance_if(tt![is]) { Some(self.parse_prefix(Restrictions::NO_STRUCT)) } else { None };
        let preds = self.parse_where();
        let items = self.parse_member_items(ItemContext::Trait);
        TraitDecl { name, params, supers, preds, items }
    }

    pub(super) fn parse_impl(&mut self) -> ImplDecl {
        self.advance();
        let generics = if self.at(tt![<]) { self.parse_generic_params() } else { Vec::new() };
        let first = self.parse_prefix(Restrictions::NO_STRUCT);
        let (trait_ref, self_ty) = if self.advance_if(tt![for]) {
            (Some(first), self.parse_prefix(Restrictions::NO_STRUCT))
        } else {
            (None, first)
        };
        let preds = self.parse_where();
        let items = self.parse_member_items(ItemContext::Impl);
        ImplDecl { generics, trait_ref, self_ty, preds, items }
    }

    pub(super) fn parse_const(&mut self) -> ConstDecl {
        self.advance();
        let name = self.ident();
        let ty = if self.advance_if(tt![:]) { Some(self.parse_type()) } else { None };
        let value = if self.advance_if(tt![=]) { Some(self.parse_expr()) } else { None };
        self.expect(tt![;]);
        ConstDecl { name, ty, value }
    }

    pub(super) fn parse_global(&mut self) -> GlobalDecl {
        self.advance();
        let name = self.ident();
        let ty = if self.advance_if(tt![:]) { Some(self.parse_type()) } else { None };
        let value = if self.expect(tt![=]) { self.parse_expr() } else { self.error_expr() };
        self.expect(tt![;]);
        GlobalDecl { name, ty, value }
    }

    pub(super) fn parse_use(&mut self) -> UseTree {
        self.advance();
        let tree = self.parse_use_tree();
        self.expect(tt![;]);
        tree
    }

    pub(super) fn parse_use_tree(&mut self) -> UseTree {
        let start = self.start();
        let mut path = vec![self.ident()];
        loop {
            if !self.at(tt![::]) {
                break;
            }
            if self.nth(1) == tt!['{'] {
                self.advance();
                self.advance();
                let trees = self.comma_list(tt!['}'], |p| p.parse_use_tree());
                return UseTree {
                    path,
                    kind: UseKind::Group(trees),
                    span: self.span_from(start),
                };
            }
            self.advance();
            path.push(self.ident());
        }
        let alias = if self.advance_if(tt![as]) { Some(self.ident()) } else { None };
        UseTree {
            path,
            kind: UseKind::Single { alias },
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_mod(&mut self) -> ModDecl {
        self.advance();
        let name = self.ident();
        if self.advance_if(tt!['{']) {
            let items = self.parse_module_items(true);
            self.expect(tt!['}']);
            ModDecl { name, items: Some(items) }
        } else {
            self.expect(tt![;]);
            ModDecl { name, items: None }
        }
    }
}
