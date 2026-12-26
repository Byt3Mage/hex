//! Builtins (spec 7.7). Most are functions that `core` declares, and called as
//! any other. Those here act like syntax, so what they take and give is worked
//! out by hand.

use hex_syntax::{
    ast::{ExprId, ExprKind, Lit},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    calls::Args,
    lookup::Callee,
    places::{Part, Shape},
    tree::{Kind, Node},
};
use crate::{
    resolve::{DefId, Res},
    types::ty::{Field, TyId, TyKind},
};

impl Checker<'_> {
    /// `@name(args)`
    pub fn builtin(&mut self, expr: ExprId, args: List<ExprId>, want: Want, span: Span) -> Node {
        let Some(&Res::Def(def)) = self.res.names.get(&expr) else {
            return self.failed_earlier(expr);
        };
        let parsed = self.parsed.clone();
        let args = parsed.ast.list(args);
        let name = self.db.name_of(def);
        let count = |this: &mut Self, expected: usize| {
            let kind = BodyErrorKind::ArgCount { expected, found: args.len() };
            this.fail(span, kind)
        };
        match name.as_str() {
            "raw" | "raw_mut" => {
                let &[place] = args else { return count(self, 1) };
                let mutable = name == "raw_mut";
                let place = self.expr(place, Want::Nothing);
                if !self.body.is_place(place) {
                    return self.fail(self.body[place].span, BodyErrorKind::NotAPlace);
                }
                self.borrowed(place, mutable, span);
                self.only_addressed(place);
                let to = self.body[place].ty;
                let ty = self.intern(TyKind::Raw { mutable, to });
                self.node(Kind::RawBorrow { mutable, place }, ty, span)
            }
            "tag" | "tagname" => {
                let &[value] = args else { return count(self, 1) };
                let at = self.span(value);
                let value = self.expr(value, Want::Nothing);
                let value = self.peel(value, at);
                let ty = self.shallow(self.body[value].ty);
                if self.is_error(ty) {
                    return self.node(Kind::Error, ty, span);
                }
                let parts = self.parts(ty).filter(|parts| parts.shape == Shape::Union);
                let Some(parts) = parts.filter(|_| !self.is_open_union(ty)) else {
                    let hint = match self.is_open_union(ty) {
                        true => ", whose value may be no variant; `as` gives its number",
                        false => "",
                    };
                    let kind = BodyErrorKind::NoTag { name: name.clone(), ty: self.show(ty), hint };
                    return self.fail(at, kind);
                };
                let ty = match name.as_str() {
                    // The anonymous union of the same variants, each `void`.
                    "tag" => {
                        let void = self.void();
                        let variants: Vec<(Field, TyId)> = parts.fields.iter().map(|part| (part.name, void)).collect();
                        let fields = self.db.types.list_of(&variants);
                        self.intern(TyKind::Record { union: true, fields })
                    }
                    _ => {
                        let text = self.intern(TyKind::Str);
                        self.reference(false, text)
                    }
                };
                self.node(Kind::Special { def, args: vec![value] }, ty, span)
            }
            "destruct" => {
                let &[value] = args else { return count(self, 1) };
                self.destruct(def, value, span)
            }
            "field"
                if let &[base, name] = args
                    && let ExprKind::Lit(Lit::Str(text)) = parsed.ast[name].kind =>
            {
                let base = self.expr(base, Want::Nothing);
                let name = match self.db.text(text).parse() {
                    Ok(index) => Field::Index(index),
                    Err(_) => Field::Named(text),
                };
                self.field(base, name, self.span(args[1]), span)
            }
            "error" if let &[message] = args => self.error_call(message, span),
            "field" | "typeof" | "offsetof" | "tagoffset" | "decl" | "typeinfo" | "decls" | "reify" | "construct" => {
                let what = self.source(span);
                self.fail(span, BodyErrorKind::NotYet { what })
            }
            _ => {
                let callee = Callee {
                    def,
                    outer: List::EMPTY,
                    self_ty: None,
                    written: None,
                };
                self.call_fn(callee, Args::of(args), want, span)
            }
        }
    }

    /// `@destruct(value)`: what the value is made of, as an anonymous type (spec
    /// 10.5.9).
    fn destruct(&mut self, def: DefId, value: ExprId, span: Span) -> Node {
        let at = self.span(value);
        let value = self.expr(value, Want::Nothing);
        let ty = self.known(self.body[value].ty, at);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        if matches!(self.kind(ty), TyKind::Param(_) | TyKind::Assoc { .. }) {
            let what = self.source(span);
            return self.fail(span, BodyErrorKind::NotYet { what });
        }
        let parts = self.parts(ty).filter(|parts| parts.shape != Shape::Raw);
        let Some(parts) = parts.filter(|_| !self.is_open_union(ty)) else {
            let ty = self.show(ty);
            return self.fail(at, BodyErrorKind::NoParts { ty });
        };
        if let Some(hidden) = parts.fields.iter().find(|part| !part.visible) {
            let kind = BodyErrorKind::PrivateField {
                ty: self.show(ty),
                name: self.db.show_field(hidden.name),
            };
            return self.fail(at, kind);
        }
        let fields: Vec<(Field, TyId)> = parts.fields.iter().map(|&Part { name, ty, .. }| (name, ty)).collect();
        let fields = self.db.types.list_of(&fields);
        let ty = self.intern(TyKind::Record { union: parts.shape == Shape::Union, fields });
        self.node(Kind::Special { def, args: vec![value] }, ty, span)
    }
}
