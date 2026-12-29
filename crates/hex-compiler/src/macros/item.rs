//! The `Item` that a macro is given for a declaration (spec 7.10.15): all that is written of
//! it, as the parser reads it. Its parts are tokens, so nothing here knows what they mean.

use std::rc::Rc;

use hex_syntax::{
    ast::{
        Ast, ExprKind, FieldDecl, FnDecl, GenericKind, GenericParam, ImplDecl, ItemId, ItemKind, Stands, TraitDecl,
        TypeDecl, Visibility, WherePred,
    },
    list::List,
    parser::{ParseError, Part},
    span::Span,
};

use super::{Built, Db, Piece, Written};
use crate::{
    bodies::tree::Node,
    describe::{Of, What, Writer},
};

/// A declaration that a macro is given, with the tokens that it is made of.
pub struct Given {
    ast: Rc<Ast>,
    item: ItemId,
    text: Rc<str>,
    /// Where each token is in `text`, and the number of its piece
    tokens: Rc<[(Span, u32)]>,
    pieces: Rc<[Piece]>,
}

/// The parts of `Given` that a description reads.
struct Source {
    ast: Rc<Ast>,
    text: Rc<str>,
    tokens: Rc<[(Span, u32)]>,
    pieces: Rc<[Piece]>,
}

impl Db {
    /// Reads the declaration that the token of `built`, made of `pieces`, numbered `from`
    /// starts. Gives what describes it, and the number of the token after it.
    pub(crate) fn given_item(
        &mut self,
        built: &mut Built,
        pieces: Rc<[Piece]>,
        from: usize,
    ) -> Result<(What, usize), ParseError> {
        let (end, ast) = self.read(built, from, Part::Item)?;
        let Some(&item) = ast.list(ast.root).first() else {
            unreachable!("what is no declaration is an error")
        };
        let spans = built.lexed.tokens.iter().map(|token| token.span);
        let given = Given {
            ast: Rc::new(ast),
            item,
            text: built.text.as_str().into(),
            tokens: spans.zip(built.pieces.iter().copied()).collect(),
            pieces,
        };
        self.macros.given.push(given);
        Ok((What::Item(self.macros.given.len() as u32 - 1), end))
    }
}

/// The pieces of `all` from the one numbered `first` to the one numbered `last`, without the
/// marks of groups that are not whole.
pub(crate) fn part_of(all: &[Piece], first: u32, last: u32) -> Vec<Piece> {
    let mut out: Vec<Piece> = Vec::with_capacity((last - first) as usize + 1);
    let mut open: Vec<usize> = Vec::new();
    for piece in &all[(first as usize)..=(last as usize)] {
        match piece {
            Piece::Open(_) => open.push(out.len()),
            Piece::Close if open.pop().is_none() => continue,
            _ => {}
        }
        out.push(*piece);
    }
    for at in open.into_iter().rev() {
        out.remove(at);
    }
    out
}

impl Source {
    /// The numbers of the first and the last piece at `span`.
    fn range(&self, span: Span) -> Option<(u32, u32)> {
        let start = self.tokens.partition_point(|(own, _)| own.start < span.start);
        let end = self.tokens.partition_point(|(own, _)| own.end <= span.end);
        (start < end).then(|| (self.tokens[start].1, self.tokens[end - 1].1))
    }
}

impl Writer<'_> {
    pub fn item(&mut self, given: u32) -> Node {
        let given = &self.db.macros.given[given as usize];
        let item = given.item;
        let source = Source {
            ast: given.ast.clone(),
            text: given.text.clone(),
            tokens: given.tokens.clone(),
            pieces: given.pieces.clone(),
        };
        self.declaration(&source, item)
    }

    // ---------------------------------------------------------------------
    // Tokens

    fn list_node(&mut self, list: u32) -> Node {
        let list = self.small(list);
        self.structure("Tokens", &[("list", list)])
    }

    /// The `Tokens` of what is at `span`.
    fn tokens(&mut self, source: &Source, span: Span) -> Node {
        let pieces = source
            .range(span)
            .map_or_else(Vec::new, |(first, last)| part_of(&source.pieces, first, last));
        let list = self.db.list(pieces);
        self.list_node(list)
    }

    fn maybe(&mut self, source: &Source, span: Option<Span>) -> Node {
        let value = span.map(|span| self.tokens(source, span));
        self.optional(Of::Core("Tokens"), value)
    }

    fn each(&mut self, source: &Source, spans: impl Iterator<Item = Span>) -> Node {
        let parts = spans.map(|span| self.tokens(source, span)).collect();
        self.slice(Of::Core("Tokens"), parts)
    }

    /// The `Name` at `span`.
    fn name(&mut self, source: &Source, span: Span) -> Node {
        let text = self.text(span.text(&source.text));
        let pieces = source
            .range(span)
            .map_or_else(Vec::new, |(first, last)| part_of(&source.pieces, first, last));
        let list = self.db.list(pieces);
        let list = self.small(list);
        self.structure("Name", &[("text", text), ("list", list)])
    }

    fn docs(&mut self, source: &Source, docs: List<Span>) -> Node {
        let mut lines = Vec::new();
        for line in source.ast.list(docs) {
            let line = line.text(&source.text).trim_start_matches('/');
            lines.push(self.text(line.strip_prefix(' ').unwrap_or(line).trim_end()));
        }
        let text = self.text_ty();
        self.slice(Of::Ty(text), lines)
    }

    /// What `vis` says, which stands before the byte `before`.
    fn vis(&mut self, source: &Source, vis: Visibility, before: u32) -> Node {
        // The tokens of `pub`, `pub(super)`, and `pub(package)`
        let count = match vis {
            Visibility::Private => 0,
            Visibility::Pub => 1,
            Visibility::PubSuper | Visibility::PubPackage => 4,
        };
        let end = source.tokens.partition_point(|(own, _)| own.start < before);
        let span = match count {
            0 => Span::new(before, before),
            _ => Span::new(source.tokens[end - count].0.start, source.tokens[end - 1].0.end),
        };
        self.tokens(source, span)
    }

    fn preds(&mut self, source: &Source, preds: List<WherePred>) -> Node {
        let ast = &source.ast;
        let ends = |pred: &WherePred| match *pred {
            WherePred::Expr(expr) => ast[expr].span,
            WherePred::Bound { subject, bound } => ast[subject].span.to(ast[bound].span),
            WherePred::Outlives { origin, bound } => origin.span.to(bound.span),
        };
        let span = match ast.list(preds) {
            [] => Span::new(0, 0),
            [only] => ends(only),
            [first, .., last] => ends(first).to(ends(last)),
        };
        self.tokens(source, span)
    }

    // ---------------------------------------------------------------------
    // Declarations

    fn declaration(&mut self, source: &Source, id: ItemId) -> Node {
        let ast = source.ast.clone();
        let item = &ast[id];
        let docs = self.docs(source, item.docs);
        let attrs = self.each(source, ast.list(item.attrs).iter().map(|attr| attr.span));
        let user_attrs = self.each(source, ast.list(item.user_attrs).iter().map(|&attr| ast[attr].span));
        let above = ast.calls.iter().filter(|own| own.stands == Stands::Above(id));
        let calls = self.each(source, above.map(|own| ast[own.call].span));
        let vis = self.vis(source, item.vis, item.decl);
        let (kind, own) = match &item.kind {
            ItemKind::Fn(decl) => ("fn_item", self.fn_item(source, decl)),
            ItemKind::Struct(decl) => ("struct_item", self.struct_item(source, decl)),
            ItemKind::Union(decl) => ("union_item", self.union_item(source, decl)),
            ItemKind::Trait(decl) => ("trait_item", self.trait_item(source, decl)),
            ItemKind::Impl(decl) => ("impl_item", self.impl_item(source, decl)),
            ItemKind::Const(decl) => {
                let name = self.name(source, decl.name.span);
                let params = self.params(source, decl.params);
                let ty = self.maybe(source, decl.ty.map(|ty| ast[ty].span));
                let value = self.maybe(source, decl.value.map(|value| ast[value].span));
                let fields = [("name", name), ("params", params), ("ty", ty), ("value", value)];
                ("const_item", self.structure("ConstItem", &fields))
            }
            ItemKind::Static(decl) => {
                let name = self.name(source, decl.name.span);
                let ty = self.tokens(source, ast[decl.ty].span);
                let value = self.maybe(source, decl.value.map(|value| ast[value].span));
                let fields = [("name", name), ("ty", ty), ("value", value)];
                ("static_item", self.structure("StaticItem", &fields))
            }
            _ => ("other", self.tokens(source, Span::new(item.decl, item.span.end))),
        };
        let kind = self.variant("ItemKind", kind, Some(own));
        let fields = [
            ("docs", docs),
            ("attrs", attrs),
            ("user_attrs", user_attrs),
            ("calls", calls),
            ("vis", vis),
            ("kind", kind),
        ];
        self.structure("Item", &fields)
    }

    fn items(&mut self, source: &Source, items: List<ItemId>) -> Node {
        let ast = source.ast.clone();
        let items = ast
            .list(items)
            .iter()
            .map(|&item| self.declaration(source, item))
            .collect();
        self.slice(Of::Core("Item"), items)
    }

    fn params(&mut self, source: &Source, params: List<GenericParam>) -> Node {
        let ast = source.ast.clone();
        let mut out = Vec::new();
        for param in ast.list(params) {
            let (kind, own) = match param.kind {
                GenericKind::Origin { outlives } => {
                    ("of_origin", self.maybe(source, outlives.map(|origin| origin.span)))
                }
                GenericKind::Value(ty) => match ty.map(|ty| ast[ty].kind) {
                    None => ("of_type", self.each(source, std::iter::empty())),
                    Some(ExprKind::TypeType { bounds }) => {
                        let bounds = ast.list_or_empty(bounds).iter();
                        ("of_type", self.each(source, bounds.map(|&bound| ast[bound].span)))
                    }
                    Some(_) => {
                        let span = ty.map_or(param.span, |ty| ast[ty].span);
                        ("of_value", self.tokens(source, span))
                    }
                },
            };
            let kind = self.variant("ParamKind", kind, Some(own));
            let name = self.name(source, param.name.span);
            out.push(self.structure("ParamItem", &[("name", name), ("kind", kind)]));
        }
        self.slice(Of::Core("ParamItem"), out)
    }

    fn fn_item(&mut self, source: &Source, decl: &FnDecl) -> Node {
        let ast = source.ast.clone();
        let mut args = Vec::new();
        for param in ast.list(decl.params) {
            let user_attrs = self.each(source, ast.list(param.user_attrs).iter().map(|&attr| ast[attr].span));
            let is_comptime = self.flag(param.comptime);
            let pattern = self.tokens(source, ast[param.pat].span);
            // With the fields that a reference is to
            let start = param.ty.map_or(param.span.end, |ty| ast[ty].span.start);
            let ty = self.tokens(source, Span::new(start, param.span.end));
            let fields = [
                ("user_attrs", user_attrs),
                ("is_comptime", is_comptime),
                ("pattern", pattern),
                ("ty", ty),
            ];
            args.push(self.structure("ArgItem", &fields));
        }
        let args = self.slice(Of::Core("ArgItem"), args);
        let fields = [
            ("name", self.name(source, decl.name.span)),
            ("is_unsafe", self.flag(decl.quals.is_unsafe)),
            ("abi", self.maybe(source, decl.quals.abi.map(|abi| abi.span))),
            ("generics", self.params(source, decl.generics)),
            ("params", args),
            ("ret", self.maybe(source, decl.ret.map(|ret| ast[ret].span))),
            ("preds", self.preds(source, decl.preds)),
            ("body", self.maybe(source, decl.body.map(|body| body.span))),
        ];
        self.structure("FnItem", &fields)
    }

    fn struct_item(&mut self, source: &Source, decl: &TypeDecl) -> Node {
        let ast = source.ast.clone();
        let mut out = Vec::new();
        for (index, field) in ast.list(decl.fields).iter().enumerate() {
            let &FieldDecl { docs, user_attrs, vis, name, ty, .. } = field;
            let ty = ty.map_or(field.span, |ty| ast[ty].span);
            let (before, name) = match name {
                Some(name) => (name.span.start, self.name(source, name.span)),
                // One of a tuple has the number that it is used by.
                None => (ty.start, self.number_name(source, index, ty)),
            };
            let fields = [
                ("docs", self.docs(source, docs)),
                (
                    "user_attrs",
                    self.each(source, ast.list(user_attrs).iter().map(|&attr| ast[attr].span)),
                ),
                ("vis", self.vis(source, vis, before)),
                ("name", name),
                ("ty", self.tokens(source, ty)),
            ];
            out.push(self.structure("FieldItem", &fields));
        }
        let is_tuple = ast.list(decl.fields).first().is_some_and(|field| field.name.is_none());
        let fields = [
            ("name", self.name(source, decl.name.span)),
            ("params", self.params(source, decl.params)),
            ("preds", self.preds(source, decl.preds)),
            ("backing", self.maybe(source, decl.backing.map(|ty| ast[ty].span))),
            ("fields", self.slice(Of::Core("FieldItem"), out)),
            ("is_tuple", self.flag(is_tuple)),
            ("blocks", self.blocks(source, decl)),
        ];
        self.structure("StructItem", &fields)
    }

    /// The name `index` of a field of the type at `ty`.
    fn number_name(&mut self, source: &Source, index: usize, ty: Span) -> Node {
        let text = index.to_string();
        let at = source.range(ty).and_then(|(first, last)| {
            let own = &source.pieces[(first as usize)..=(last as usize)];
            own.iter().find_map(|piece| match piece {
                Piece::Token(token) => Some(token.at),
                _ => None,
            })
        });
        let list = at.map_or(0, |at: Written| self.db.made_list(&text, at));
        let (text, list) = (self.text(&text), self.small(list));
        self.structure("Name", &[("text", text), ("list", list)])
    }

    /// The `comptime` blocks of a type.
    fn blocks(&mut self, source: &Source, decl: &TypeDecl) -> Node {
        let ast = source.ast.clone();
        self.each(source, ast.list(decl.blocks).iter().map(|&block| ast[block].span))
    }

    fn union_item(&mut self, source: &Source, decl: &TypeDecl) -> Node {
        let ast = source.ast.clone();
        let mut out = Vec::new();
        for field in ast.list(decl.fields) {
            let fields = [
                ("docs", self.docs(source, field.docs)),
                (
                    "user_attrs",
                    self.each(source, ast.list(field.user_attrs).iter().map(|&attr| ast[attr].span)),
                ),
                (
                    "name",
                    self.name(source, field.name.map_or(field.span, |name| name.span)),
                ),
                ("payload", self.maybe(source, field.ty.map(|ty| ast[ty].span))),
                ("value", self.maybe(source, field.value.map(|value| ast[value].span))),
            ];
            out.push(self.structure("VariantItem", &fields));
        }
        let fields = [
            ("name", self.name(source, decl.name.span)),
            ("params", self.params(source, decl.params)),
            ("preds", self.preds(source, decl.preds)),
            ("is_raw", self.flag(decl.raw)),
            ("tag", self.maybe(source, decl.backing.map(|ty| ast[ty].span))),
            ("variants", self.slice(Of::Core("VariantItem"), out)),
            ("is_open", self.flag(decl.open)),
            ("blocks", self.blocks(source, decl)),
        ];
        self.structure("UnionItem", &fields)
    }

    fn trait_item(&mut self, source: &Source, decl: &TraitDecl) -> Node {
        let fields = [
            ("name", self.name(source, decl.name.span)),
            ("is_unsafe", self.flag(decl.is_unsafe)),
            ("params", self.params(source, decl.params)),
            (
                "supers",
                self.maybe(source, decl.supers.map(|supers| source.ast[supers].span)),
            ),
            ("preds", self.preds(source, decl.preds)),
            ("items", self.items(source, decl.items)),
        ];
        self.structure("TraitItem", &fields)
    }

    fn impl_item(&mut self, source: &Source, decl: &ImplDecl) -> Node {
        let fields = [
            ("is_unsafe", self.flag(decl.is_unsafe)),
            ("generics", self.params(source, decl.generics)),
            ("of", self.maybe(source, decl.trait_ref.map(|of| source.ast[of].span))),
            ("self_ty", self.tokens(source, source.ast[decl.self_ty].span)),
            ("preds", self.preds(source, decl.preds)),
            ("items", self.items(source, decl.items)),
        ];
        self.structure("ImplItem", &fields)
    }
}
