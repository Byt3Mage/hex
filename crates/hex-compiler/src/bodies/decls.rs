//! `@decls(x)`, which lists the items that something declares, and `@decl(x, d)`, which
//! is one of them (spec 7.8.10, 7.8.13).

use hex_syntax::{
    ast::{ExprId, ExprKind},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    lookup::{Found, Item},
    tree::{FnRef, Kind, Node},
};
use crate::{
    describe::{Owner, What},
    eval::{DataId, Spot},
    mir::instance::Code,
    resolve::{DefId, DefKind, Res},
    types::{
        items::ConstKind,
        subst::Subst,
        ty::{Arg, Field, TyId, TyKind},
    },
};

impl Checker<'_> {
    /// What `expr` names, a path or an `@decl(x, d)`. When that depends on parameters, they
    /// are added to `Checker::depends`.
    pub fn item(&mut self, expr: ExprId) -> Item {
        match self.is_decl_call(expr) {
            true => self.decl_item(expr),
            false => self.path(expr),
        }
    }

    pub fn is_decl_call(&self, expr: ExprId) -> bool {
        let is_builtin = matches!(self.parsed.ast[expr].kind, ExprKind::Builtin { .. });
        let def = match self.res.names.get(&expr) {
            Some(&Res::Def(def)) if is_builtin => def,
            _ => return false,
        };
        self.db.name_of(def) == "decl"
    }

    /// `item` where a value is written.
    pub fn item_value(&mut self, item: Item, span: Span) -> Node {
        match item {
            Item::Value(node) => node,
            Item::Fn(callee) => self.fn_value(callee, None, span),
            Item::Open(def) => {
                let name = self.db.name_of(def);
                self.fail(span, BodyErrorKind::NeedsArgs { name })
            }
        }
    }

    /// `@decls(of)`
    pub fn decls(&mut self, of: ExprId, span: Span) -> Node {
        let Some(def) = self.db.core_path(&["reflect", "Decl"]) else {
            let name = "reflect::Decl".to_string();
            return self.fail(span, BodyErrorKind::MissingCore { name });
        };
        let decl = self.intern(TyKind::Named { def, args: List::EMPTY });
        let slice = self.intern(TyKind::Slice(decl));
        let ty = self.reference(false, slice);
        let before = self.depends.len();
        match self.owner(of) {
            Some(owner) => {
                let found = self.db.described(What::Decls(owner), self.module);
                self.node(Kind::Const(found), ty, span)
            }
            // It is listed in each instance.
            None if self.depends.len() > before => self.node(Kind::Void, ty, span),
            None => self.failed_here(span),
        }
    }

    /// What declares the items that `expr` asks for. `None` when it has an error, which is
    /// reported, or depends on parameters, which are added to `Checker::depends`.
    fn owner(&mut self, expr: ExprId) -> Option<Owner> {
        let at = self.span(expr);
        let ty = if self.lower(|lower| lower.is_type_expr(expr)) {
            // `vary` asks for what looking at a parameter needs.
            let ty = self.lower(|lower| lower.ty(expr));
            self.db.types.erase(ty)
        } else {
            let (data, ty) = self.known_value(expr, Want::Nothing)?;
            match self.kind(ty) {
                TyKind::Module => return Some(Owner::Module(self.db.module_at(data.into()))),
                TyKind::Type(_) => self.db.type_at(data.into()),
                _ => {
                    let what = format!("a value of the type `{}`", self.show(ty));
                    self.error(at, BodyErrorKind::NoDecls { what });
                    return None;
                }
            }
        };
        if self.is_error(ty) {
            return None;
        }
        let mut found = Vec::new();
        self.db.params_in(Arg::Ty(ty), self.def, &mut found);
        if !found.is_empty() {
            let own = self.def;
            let on = found.into_iter().filter_map(|param| self.db.member_index(own, param));
            self.depends.extend(on.collect::<Vec<u32>>());
            return None;
        }
        let is_declared = matches!(self.kind(ty), TyKind::Named { .. });
        if !is_declared && self.db.only_trait(ty).is_none() {
            let what = format!("`{}`", self.show(ty));
            self.error(at, BodyErrorKind::NoDecls { what });
            return None;
        }
        Some(Owner::Ty(ty))
    }

    /// The value of `expr` at compile time, with its type. `None` as `owner` gives it.
    fn known_value(&mut self, expr: ExprId, want: Want) -> Option<(DataId, TyId)> {
        let at = self.span(expr);
        let of = self.value(at, |inner| inner.expr(expr, want))?;
        let (of, on) = self.db.settled(of);
        if !on.is_empty() {
            self.depends.extend(on);
            return None;
        }
        let ty = self.value_ty(of);
        let data = self.computed(of);
        if data.is_none() {
            self.failed_already(at);
        }
        Some((data?, ty))
    }

    /// What the call `expr` of `@decl` names, exactly as a path to it would.
    pub fn decl_item(&mut self, expr: ExprId) -> Item {
        let span = self.span(expr);
        let parsed = self.parsed.clone();
        let ExprKind::Builtin { args, .. } = parsed.ast[expr].kind else {
            unreachable!("it is a call of `@decl`")
        };
        let args = parsed.ast.list(args);
        let &[of, decl] = args else {
            let kind = BodyErrorKind::ArgCount { expected: 2, found: args.len() };
            return Item::Value(self.fail(span, kind));
        };
        let before = self.depends.len();
        let found = self
            .owner(of)
            .and_then(|owner| Some((owner, self.listed_item(owner, of, decl)?)));
        match found {
            Some((owner, item)) => self.item_of(owner, item, span),
            // The whole expression is checked in each instance.
            None if self.depends.len() > before => {
                let void = self.void();
                Item::Value(self.node(Kind::Void, void, span))
            }
            None => Item::Value(self.failed_here(span)),
        }
    }

    /// The item that the `Decl` `decl` was listed for from `owner`, which `of` is.
    fn listed_item(&mut self, owner: Owner, of: ExprId, decl: ExprId) -> Option<DefId> {
        let at = self.span(decl);
        let decl_ty = self.db.core_path(&["reflect", "Decl"])?;
        let decl_ty = self.intern(TyKind::Named { def: decl_ty, args: List::EMPTY });
        let (data, ty) = self.known_value(decl, Want::To(decl_ty))?;
        let of = self.source(self.span(of));
        let part = |this: &mut Self, name: &str| {
            let name = Field::Named(this.db.interner.intern(name));
            this.db.part_at(Spot::from(data), ty, name)
        };
        let ((name, _), (from, from_ty)) = (part(self, "name")?, part(self, "owner")?);
        let (item, item_ty) = part(self, "item")?;
        let (_, from, from_ty) = self.db.variant_at(from, from_ty)?;
        let from = match self.kind(from_ty) {
            TyKind::Module => Owner::Module(self.db.module_at(from)),
            _ => Owner::Ty(self.db.type_at(from)),
        };
        if from != owner {
            let name = self.db.text_at(name);
            self.error(at, BodyErrorKind::DeclOwner { name, of });
            return None;
        }
        let number = self.db.known_at(item, item_ty)?;
        let items = self.db.items_of(owner);
        let item = items.into_iter().find(|item| item.index() as i128 == number);
        // It says of the item what it said when it was listed.
        let whole = item.and_then(|item| {
            let of = self.db.described(What::Decl(owner, item), self.module);
            let whole = self.db.value_of(Code::Fn(of))?;
            self.db.same_data(whole, ty)
        });
        if whole.is_none() || (whole != self.db.same_data(data, ty)) {
            self.error(at, BodyErrorKind::DeclChanged { of });
            return None;
        }
        item
    }

    /// `item`, one of the items of `owner`, as a path to it would name it.
    fn item_of(&mut self, owner: Owner, item: DefId, span: Span) -> Item {
        let args = match owner {
            Owner::Module(_) => List::EMPTY,
            Owner::Ty(ty) => match self.db.only_trait(ty) {
                Some(of) if !self.is_type_item(item) => {
                    let self_ty = self.fresh();
                    return self.trait_member(of.def, of.args, self_ty, item, span);
                }
                Some(_) => return self.no_value(item, span),
                None => self.db.args_around(item, ty),
            },
        };
        if let Owner::Ty(ty) = owner {
            if self.db.def(item).kind == DefKind::Fn {
                return Item::Fn(self.callee_of(Found::Inherent { args, member: item }, ty));
            }
            if !self.is_type_item(item) {
                self.require_impl(item, args, span);
                return Item::Value(self.constant_use(FnRef { def: item, args }, span));
            }
        }
        if !self.db.param_shapes(item).is_empty() && (self.db.def(item).kind != DefKind::Fn) {
            return match self.db.def(item).kind {
                DefKind::Trait => self.no_value(item, span),
                _ => Item::Open(item),
            };
        }
        if !self.is_type_item(item)
            && let Some(found) = self.def_item(item, span)
        {
            return found;
        }
        let ty = match self.db.def(item).kind {
            DefKind::Struct | DefKind::Union | DefKind::ForeignType => {
                self.intern(TyKind::Named { def: item, args: List::EMPTY })
            }
            _ => match (self.db.const_item(item).kind, self.db.impl_or_trait(item)) {
                (ConstKind::Type { value: Some(value), .. }, Some(parent)) => self.put(&Subst::of(parent, args), value),
                (ConstKind::Type { value: Some(value), .. }, None) => value,
                _ => return self.no_value(item, span),
            },
        };
        Item::Value(self.type_node(ty, span))
    }

    /// Whether `item` is a constant that is a type.
    fn is_type_item(&mut self, item: DefId) -> bool {
        (self.db.def(item).kind == DefKind::Const) && matches!(self.db.const_item(item).kind, ConstKind::Type { .. })
    }

    fn no_value(&mut self, item: DefId, span: Span) -> Item {
        let name = self.db.name_of(item);
        Item::Value(self.fail(span, BodyErrorKind::NotAValue { name }))
    }

    /// The type `ty` as a value, which only code that runs at compile time has.
    fn type_node(&mut self, ty: TyId, span: Span) -> Node {
        if !self.in_comptime {
            let name = self.show(ty);
            return self.fail(span, BodyErrorKind::NotAValue { name });
        }
        let ty = self.db.types.as_value(ty);
        let type_ty = self.type_ty();
        self.node(Kind::Type(ty), type_ty, span)
    }

    /// `name(written)`, where `name` is an `@decl` of the type or the constant `def`, which
    /// takes arguments.
    pub fn applied_decl(&mut self, name: ExprId, def: DefId, written: &[ExprId], span: Span) -> Node {
        let args = match self.lower(|lower| lower.applied(name, def, written)) {
            Ok(args) => args,
            Err(reported) => {
                let ty = self.db.types.error(reported);
                return self.node(Kind::Error, ty, span);
            }
        };
        let args: Vec<Arg> = self.db.types.list(args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
        let args = self.db.types.list_of(&args);
        let ty = match self.db.def(def).kind {
            DefKind::Struct | DefKind::Union => self.intern(TyKind::Named { def, args }),
            _ => match self.db.const_item(def).kind {
                ConstKind::Type { value: Some(value), .. } => self.put(&Subst::of(def, args), value),
                _ => return self.constant_use(FnRef { def, args }, span),
            },
        };
        self.type_node(ty, span)
    }
}
