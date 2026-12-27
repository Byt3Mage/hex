//! Builtins (spec 7.7). Most are functions that `core` declares, and called as
//! any other. Those here act like syntax, so what they take and give is worked
//! out by hand.

use hex_syntax::{ast::ExprId, list::List, span::Span};

use super::{
    BodyErrorKind, Checker, Want,
    calls::Args,
    lookup::Callee,
    places::{Part, Shape},
    tree::{Deciding, Kind, Node},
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
                if self.is_error(self.body[place].ty) {
                    return self.node(Kind::Error, self.body[place].ty, span);
                }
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
                self.destruct(expr, def, value, want, span)
            }
            "error" if let &[message] = args => self.error_call(message, span),
            "embed_file" => {
                let &[path] = args else { return count(self, 1) };
                self.embed_file(expr, path, span)
            }
            "typeof" => {
                let &[_] = args else { return count(self, 1) };
                self.type_value(expr)
            }
            "field" => {
                let &[base, by] = args else { return count(self, 2) };
                self.field_by(expr, base, by, want, span)
            }
            "offsetof" => {
                let &[ty, by] = args else { return count(self, 2) };
                self.offset(expr, ty, Some(by), span)
            }
            "tagoffset" => {
                let &[ty] = args else { return count(self, 1) };
                self.offset(expr, ty, None, span)
            }
            "construct" => {
                let &[ty, fields, values] = args else { return count(self, 3) };
                self.construct(expr, ty, fields, values, span)
            }
            "typeinfo" => {
                let &[_] = args else { return count(self, 1) };
                self.type_info(def, args, want, span)
            }
            "decls" => {
                let &[of] = args else { return count(self, 1) };
                self.decls(of, span)
            }
            "decl" => {
                let item = self.decl_item(expr);
                self.item_value(item, span)
            }
            // Nothing says yet what it does.
            _ if !self.db.has_default(def) && self.db.attr_name(def, "intrinsic").is_none() => {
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
    fn destruct(&mut self, expr: ExprId, def: DefId, value: ExprId, want: Want, span: Span) -> Node {
        let at = self.span(value);
        let value = self.expr(value, Want::Nothing);
        let ty = self.known(self.body[value].ty, at);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        if self.is_opaque(ty) {
            let on = self.asked_of(None, ty);
            return self.vary(expr, Deciding::Again, on, want.ty(), span);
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
