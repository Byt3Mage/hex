//! What a name after a type or a value finds (spec 6.1.2, 9.8.2), and the
//! places on the way to it.

use hex_syntax::{
    ast::{ExprId, ExprKind, Ident},
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    BodyErrorKind, Checker,
    tree::{FnRef, Kind, Node},
};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, DefKind, Res},
    types::{
        impls,
        items::{ConstKind, ParamKind},
        subst::Subst,
        traits::{self, Answer},
        ty::{Arg, Field, GenericId, TraitRef, TyId, TyKind, VarClass},
        values,
    },
};

/// How many times lookup goes on through `Deref`.
pub const DEREFS: usize = 16;

/// A function or constant that a name after a type finds.
#[derive(Clone, Copy)]
pub enum Found {
    /// In an inherent impl, with the arguments for the impl's parameters.
    Inherent { args: List<Arg>, member: DefId },
    /// In a trait, with its arguments.
    Trait { def: DefId, args: List<Arg>, member: DefId },
}

/// What a path names.
pub enum Item {
    /// A function, whose own `<...>` parameters are not given yet.
    Fn(Callee),
    Value(Node),
}

/// A function named somewhere, with what its name tells of its arguments.
#[derive(Clone, Copy)]
pub struct Callee {
    pub def: DefId,
    /// The arguments for the parameters of the trait or impl it is in, `Self`
    /// first in a trait.
    pub outer: List<Arg>,
    /// The type that implements the trait it is in.
    pub self_ty: Option<TyId>,
}

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Places

    /// The outside of `ty`, which must be known where it is used, at `span`.
    pub fn known(&mut self, ty: TyId, span: Span) -> TyId {
        if !matches!(self.kind(ty), TyKind::Var { .. }) {
            return self.shallow(ty);
        }
        self.select();
        let known = self.shallow(ty);
        if matches!(self.db.types.kind(known), TyKind::Var { class: VarClass::Any, .. }) {
            // An error reported already may be why it is not known.
            let error = match self.reported() {
                Some(reported) => self.db.types.error(reported),
                None => self.error_ty(span, BodyErrorKind::TypeNeeded),
            };
            self.unify(known, error);
            return error;
        }
        known
    }

    /// The place behind the reference or raw pointer `node`.
    pub fn deref_of(&mut self, node: Node) -> Node {
        let ty = match self.kind_of(node) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => to,
            _ => self.body[node].ty,
        };
        let span = self.body[node].span;
        self.node(Kind::Deref(node), ty, span)
    }

    /// A reference to `place`. The one to a place behind a `&` is that `&`.
    pub fn borrow(&mut self, mutable: bool, place: Node) -> Node {
        if let Kind::Deref(node) = self.body[place].kind
            && !mutable
            && matches!(self.kind_of(node), TyKind::Ref { mutable: false, .. })
        {
            return node;
        }
        let ty = self.reference(mutable, self.body[place].ty);
        let span = self.body[place].span;
        self.node(Kind::Borrow { mutable, place }, ty, span)
    }

    /// The place reached from `node` through every reference, whose type is
    /// known.
    pub fn peel(&mut self, node: Node, span: Span) -> Node {
        let mut node = node;
        loop {
            self.known(self.body[node].ty, span);
            match self.kind_of(node) {
                TyKind::Ref { .. } => node = self.deref_of(node),
                _ => return node,
            }
        }
    }

    /// The place behind `place` through its type's `Deref`, or `None` when it
    /// has none.
    pub fn deref_target(&mut self, place: Node) -> Option<Node> {
        let ty = self.shallow(self.body[place].ty);
        if matches!(self.db.types.kind(ty), TyKind::Error(_) | TyKind::Var { .. }) {
            return None;
        }
        let deref = self.db.core_def("Deref")?;
        if !self.may_implement(ty, deref) {
            return None;
        }
        let span = self.body[place].span;
        let callee = self.trait_method(deref, "deref", ty, List::EMPTY).ok()?;
        let trait_ref = TraitRef {
            def: deref,
            args: List::EMPTY,
            fixed: List::EMPTY,
            notrap: false,
        };
        self.implements(ty, trait_ref, span);
        let target = self.assoc(ty, deref, List::EMPTY, "Target");
        self.select();
        let receiver = self.reference(false, ty);
        let receiver = self.node(Kind::Borrow { mutable: false, place }, receiver, span);
        let ty = self.reference(false, target);
        let call = self.node(Kind::Call { callee, args: vec![receiver] }, ty, span);
        self.overloaded.insert(call);
        Some(self.deref_of(call))
    }

    /// Makes each overloaded dereference and index on the way to `place` give
    /// a `&mut`, since the place is changed or borrowed `&mut` (spec 9.7.5).
    pub fn make_mutable(&mut self, place: Node, span: Span) {
        let mut place = place;
        loop {
            match self.body[place].kind {
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => place = base,
                Kind::OptValue(base) | Kind::Unwrap(base) => place = self.body.optional_place(base),
                Kind::Deref(node) if self.overloaded.remove(&node) => {
                    let Kind::Call { callee, ref args } = self.body[node].kind else { return };
                    let receiver = args[0];
                    let ty = match self.db.types.at(callee.args, 0) {
                        Arg::Ty(ty) => ty,
                        _ => return,
                    };
                    let rest = self.db.types.list(callee.args)[1..].to_vec();
                    let rest = self.db.types.list_of(&rest);
                    let of = self.db.def(callee.def).parent;
                    let is_deref = of.is_some_and(|of| self.db.core_name(of) == Some("Deref"));
                    let (name, method) = match is_deref {
                        true => ("DerefMut", "deref_mut"),
                        false => ("IndexMut", "index_mut"),
                    };
                    let Ok(def) = self.core_trait(name) else { return };
                    let Ok(callee) = self.trait_method(def, method, ty, rest) else { return };
                    let trait_ref = TraitRef { def, args: rest, fixed: List::EMPTY, notrap: false };
                    self.implements(ty, trait_ref, span);
                    if let Kind::Call { callee: own, .. } = &mut self.body[node].kind {
                        *own = callee;
                    }
                    self.body[node].ty = self.reference(true, self.body[place].ty);
                    let Kind::Borrow { place: base, .. } = self.body[receiver].kind else { return };
                    self.body[receiver].kind = Kind::Borrow { mutable: true, place: base };
                    self.body[receiver].ty = self.reference(true, self.body[base].ty);
                    self.after.changed.push((base, false));
                    place = base;
                }
                Kind::Deref(node) if matches!(self.kind_of(node), TyKind::Ref { mutable: true, .. }) => place = node,
                _ => return,
            }
        }
    }

    // ---------------------------------------------------------------------
    // Lookup

    /// The function or constant `name` that is looked for after the type `ty`:
    /// in its inherent impls, then in the traits in scope that it implements.
    /// `hidden` is set when one is not visible here.
    pub fn find(&mut self, ty: TyId, name: Symbol, methods: bool, span: Span) -> Result<Option<Found>, Reported> {
        let ty = self.resolve(ty);
        if let Some(head) = impls::head_of(&mut self.db.types, ty) {
            let table = self.db.impl_table();
            for &impl_def in table.inherent.get(&head).into_iter().flatten() {
                let Some(member) = self.item_in(impl_def, name, methods) else { continue };
                if !self.db.visible(self.db.def(member).vis, self.module) {
                    self.hidden = true;
                    continue;
                }
                if let Some(args) = self.enter_impl(impl_def, ty, List::EMPTY) {
                    return Ok(Some(Found::Inherent { args, member }));
                }
            }
        }
        let mut found: Vec<(DefId, List<Arg>, DefId)> = Vec::new();
        let declared = match self.db.types.kind(ty) {
            TyKind::Any { traits, .. } => Some(traits),
            _ => traits::bounds_of(self.db, self.env, ty).map(|bounds| bounds.traits),
        };
        let bounds = declared.map_or(Vec::new(), |traits| traits::elaborate(self.db, self.env, traits, ty));
        for bound in bounds {
            let Some(member) = self.item_in(bound.def, name, methods) else { continue };
            match found.iter_mut().find(|(def, ..)| *def == bound.def) {
                // The arguments of the trait tell the two apart.
                Some((_, args, _)) if *args != bound.args => *args = self.fresh_args(bound.def),
                Some(_) => {}
                None => found.push((bound.def, bound.args, member)),
            }
        }
        if declared.is_none() || matches!(self.db.types.kind(ty), TyKind::Any { .. }) {
            let scope = self.scopes.last().copied().unwrap_or(self.db.def(self.def).scope);
            let in_scope: Vec<DefId> = self.db.traits_in_scope(scope).collect();
            for def in in_scope {
                if found.iter().any(|&(other, ..)| other == def) {
                    continue;
                }
                let Some(member) = self.item_in(def, name, methods) else { continue };
                if self.may_implement(ty, def) {
                    let args = self.fresh_args(def);
                    found.push((def, args, member));
                }
            }
        }
        match found[..] {
            [] => Ok(None),
            [(def, args, member)] => Ok(Some(Found::Trait { def, args, member })),
            _ => {
                let names: Vec<String> = found.iter().map(|&(def, ..)| self.db.name_of(def)).collect();
                let kind = BodyErrorKind::AmbiguousMethod {
                    ty: self.show(ty),
                    name: self.db.text(name).to_string(),
                    traits: names.join("`, `"),
                };
                Err(self.error(span, kind))
            }
        }
    }

    /// The function `name` of a trait or impl, or, when not only `methods` are
    /// looked for, the constant that is a value.
    fn item_in(&mut self, parent: DefId, name: Symbol, methods: bool) -> Option<DefId> {
        if let Some(member) = self.db.member(parent, name, DefKind::Fn) {
            return Some(member);
        }
        let member = self.db.member(parent, name, DefKind::Const).filter(|_| !methods)?;
        let is_type = matches!(self.db.const_item(member).kind, ConstKind::Type { .. });
        (!is_type).then_some(member)
    }

    /// The function that `found` in `ty` is, with the arguments of what it is
    /// in.
    pub fn callee_of(&mut self, found: Found, ty: TyId) -> Callee {
        match found {
            Found::Inherent { args, member } => Callee { def: member, outer: args, self_ty: None },
            Found::Trait { args, member, .. } => {
                let mut outer = vec![Arg::Ty(ty)];
                outer.extend_from_slice(self.db.types.list(args));
                let outer = self.db.types.list_of(&outer);
                Callee { def: member, outer, self_ty: Some(ty) }
            }
        }
    }

    // ---------------------------------------------------------------------
    // Paths

    /// The type that `expr` names at the start of a path or a literal, with an
    /// unknown for each argument that is left out.
    pub fn open_ty(&mut self, expr: ExprId) -> TyId {
        let def = match self.res.names.get(&expr) {
            Some(&Res::Def(def)) => def,
            _ => {
                let ty = self.lower(|lower| lower.ty(expr));
                return self.db.types.erase(ty);
            }
        };
        let kind = self.db.def(def).kind;
        let is_type = matches!(kind, DefKind::Struct | DefKind::Union);
        if self.db.param_shapes(def).is_empty() {
            let ty = self.lower(|lower| lower.ty(expr));
            return self.db.types.erase(ty);
        }
        let args = self.fresh_args(def);
        if is_type {
            let subst = Subst::of(def, args);
            self.require(def, args, &subst, self.span(expr));
            return self.intern(TyKind::Named { def, args });
        }
        if kind == DefKind::Const
            && let ConstKind::Type { value: Some(value), .. } = self.db.const_item(def).kind
        {
            return self.put(&Subst::of(def, args), value);
        }
        let ty = self.lower(|lower| lower.ty(expr));
        self.db.types.erase(ty)
    }

    /// What the name or path `expr` is.
    pub fn path(&mut self, expr: ExprId) -> Item {
        let parsed = self.parsed.clone();
        let span = self.span(expr);
        let Some(&res) = self.res.names.get(&expr) else {
            return match parsed.ast[expr].kind {
                ExprKind::Path { base, name } => self.member_path(base, name, span),
                _ => Item::Value(self.failed_earlier(expr)),
            };
        };
        let kind = match res {
            Res::Def(def) => self.db.def(def).kind,
            _ => DefKind::Module,
        };
        let node = match res {
            Res::Local(local) => {
                let ty = self.body.locals[local.index()].ty;
                self.node(Kind::Local(local), ty, span)
            }
            Res::Generic { owner, index } => {
                let id = GenericId { owner, index };
                match self.db.generic_param(id).map(|param| param.kind) {
                    Some(ParamKind::Value(ty)) => {
                        let ty = self.db.types.erase(ty);
                        self.node(Kind::Generic(id), ty, span)
                    }
                    _ => self.not_a_value(expr),
                }
            }
            Res::SelfType(_) | Res::Builtin(_) => self.not_a_value(expr),
            Res::Def(def) if kind == DefKind::Fn => {
                return Item::Fn(Callee { def, outer: List::EMPTY, self_ty: None });
            }
            Res::Def(def) => match kind {
                DefKind::Static => {
                    let ty = match self.db.const_item(def).kind {
                        ConstKind::Value { ty, .. } => self.db.types.erase(ty),
                        ConstKind::Failed(reported) => self.db.types.error(reported),
                        _ => return Item::Value(self.not_a_value(expr)),
                    };
                    self.node(Kind::Static(def), ty, span)
                }
                DefKind::Const if self.db.param_shapes(def).is_empty() => {
                    self.constant_use(FnRef { def, args: List::EMPTY }, span)
                }
                _ => self.not_a_value(expr),
            },
        };
        Item::Value(node)
    }

    /// Reports that `expr`, which names a type, a trait, or a module, is used
    /// as a value.
    pub fn not_a_value(&mut self, expr: ExprId) -> Node {
        let span = self.span(expr);
        let name = self.source(span);
        let kind = match self.in_comptime {
            true => BodyErrorKind::NotYet { what: name },
            false => BodyErrorKind::NotAValue { name },
        };
        self.fail(span, kind)
    }

    /// The constant `of`, whose arguments are in the order of `member_args`.
    pub fn constant_use(&mut self, of: FnRef, span: Span) -> Node {
        let subst = self.db.member_subst(of.def, of.args);
        let ty = match self.db.const_item(of.def).kind {
            ConstKind::Value { ty, .. } => self.put(&subst, ty),
            ConstKind::Failed(reported) => self.db.types.error(reported),
            ConstKind::Inferred => {
                let ty = self.db.body(of.def).ret;
                self.put(&subst, ty)
            }
            ConstKind::Type { .. } => {
                let name = self.source(span);
                let kind = match self.in_comptime {
                    true => BodyErrorKind::NotYet { what: name },
                    false => BodyErrorKind::NotAValue { name },
                };
                return self.fail(span, kind);
            }
        };
        self.node(Kind::Const(of), ty, span)
    }

    /// `base::name`, which goes on from a type or a trait.
    fn member_path(&mut self, base: ExprId, name: Ident, span: Span) -> Item {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        // `(S as Trait(args))::name`
        if let ExprKind::Paren(inner) = ast[base].kind
            && let ExprKind::Cast { expr, ty } = ast[inner].kind
        {
            let self_ty = self.open_ty(expr);
            let Some(trait_ref) = self.lower(|lower| lower.trait_ref(ty)) else {
                return Item::Value(self.failed_here(span));
            };
            let args = self.db.types.list(trait_ref.args).to_vec();
            let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
            let args = self.db.types.list_of(&args);
            return self.trait_item_path(trait_ref.def, args, self_ty, name, span);
        }
        let (head, applied) = match ast[base].kind {
            ExprKind::Call { callee, inferred: None, .. } => (callee, true),
            _ => (base, false),
        };
        if let Some(&Res::Def(def)) = self.res.names.get(&head)
            && (self.db.def(def).kind == DefKind::Trait)
        {
            let args = match applied {
                true => match self.lower(|lower| lower.trait_ref(base)) {
                    Some(trait_ref) => {
                        let args = self.db.types.list(trait_ref.args).to_vec();
                        let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
                        self.db.types.list_of(&args)
                    }
                    None => return Item::Value(self.failed_here(span)),
                },
                false => self.fresh_args(def),
            };
            let self_ty = self.fresh();
            return self.trait_item_path(def, args, self_ty, name, span);
        }
        if !self.lower(|lower| lower.is_type_expr(base)) {
            // What parsing or name resolution did not find is reported.
            let failed = match self.res.names.contains_key(&base) || self.res.diagnostics.is_empty() {
                true => self.not_a_value(base),
                false => self.failed_earlier(base),
            };
            return Item::Value(failed);
        }
        let ty = self.open_ty(base);
        let ty = self.known(ty, self.span(base));
        if self.is_error(ty) {
            return Item::Value(self.node(Kind::Error, ty, span));
        }
        // One with a payload has no value of its own, so a function may have its
        // name.
        let variant = self.variant(ty, name.name);
        if let Some(variant) = variant
            && (self.kind(variant.1.ty) == TyKind::Void)
        {
            return Item::Value(self.variant_value(ty, variant, name, span));
        }
        self.hidden = false;
        match self.find(ty, name.name, false, span) {
            Ok(Some(Found::Trait { def, args, .. })) => self.trait_item_path(def, args, ty, name, span),
            Ok(Some(found @ Found::Inherent { args, member })) => match self.db.def(member).kind {
                DefKind::Fn => Item::Fn(self.callee_of(found, ty)),
                _ => Item::Value(self.constant_use(FnRef { def: member, args }, span)),
            },
            Ok(None) if let Some(variant) = variant => Item::Value(self.variant_value(ty, variant, name, span)),
            Ok(None) => {
                let (ty, name) = (self.show(ty), self.db.text(name.name).to_string());
                let kind = match self.hidden {
                    true => BodyErrorKind::PrivateMethod { name },
                    false => BodyErrorKind::NoAssocItem { ty, name },
                };
                Item::Value(self.fail(span, kind))
            }
            Err(reported) => {
                let ty = self.db.types.error(reported);
                Item::Value(self.node(Kind::Error, ty, span))
            }
        }
    }

    /// A node for a mistake reported just before.
    pub fn failed_here(&mut self, span: Span) -> Node {
        let ty = match self.reported() {
            Some(reported) => self.db.types.error(reported),
            None => self.void(),
        };
        self.node(Kind::Error, ty, span)
    }

    /// The function or constant `name` of a trait, for `self_ty`.
    fn trait_item_path(&mut self, def: DefId, args: List<Arg>, self_ty: TyId, name: Ident, span: Span) -> Item {
        let Some(member) = self.item_in(def, name.name, false) else {
            let kind = BodyErrorKind::NoAssocItem {
                ty: self.db.name_of(def),
                name: self.db.text(name.name).to_string(),
            };
            return Item::Value(self.fail(span, kind));
        };
        let callee = self.callee_of(Found::Trait { def, args, member }, self_ty);
        if self.db.def(member).kind == DefKind::Fn {
            return Item::Fn(callee);
        }
        let trait_ref = TraitRef { def, args, fixed: List::EMPTY, notrap: false };
        self.implements(self_ty, trait_ref, span);
        Item::Value(self.constant_use(FnRef { def: member, args: callee.outer }, span))
    }

    // ---------------------------------------------------------------------
    // Variants

    /// Whether `ty` is a tagged union.
    pub fn is_union(&mut self, ty: TyId) -> bool {
        self.parts(ty).is_some_and(|parts| parts.shape == Shape::Union)
    }

    /// Whether `ty` is an all-void union (spec 5.3.2).
    pub fn is_tag(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        values::tags(self.db, ty).is_some()
    }

    /// The variant `name` of the tagged union `ty`, with its index.
    pub fn variant(&mut self, ty: TyId, name: Symbol) -> Option<(u32, Part)> {
        let parts = self.parts(ty).filter(|parts| parts.shape == Shape::Union)?;
        let index = parts.fields.iter().position(|part| part.name == Field::Named(name))?;
        Some((index as u32, parts.fields[index]))
    }

    /// Reports the variant `name` of `ty` when it is not visible here.
    pub fn see_variant(&mut self, ty: TyId, part: Part, name: Ident) -> Result<(), Reported> {
        if part.visible {
            return Ok(());
        }
        let (ty, name_text) = (self.show(ty), self.db.text(name.name).to_string());
        Err(self.error(name.span, BodyErrorKind::PrivateVariant { ty, name: name_text }))
    }

    /// The value of a variant of `ty` that is written by its name alone, which
    /// only one that is `void` is (spec 9.9.2).
    pub fn variant_value(&mut self, ty: TyId, (variant, part): (u32, Part), name: Ident, span: Span) -> Node {
        if self.see_variant(ty, part, name).is_err() {
            return self.failed_here(span);
        }
        match self.kind(part.ty) {
            TyKind::Void => self.node(Kind::Union { variant, payload: None }, ty, span),
            TyKind::Error(_) => self.node(Kind::Error, part.ty, span),
            _ => {
                let (name, ty) = (self.db.text(name.name).to_string(), self.show(part.ty));
                self.fail(span, BodyErrorKind::PayloadNeeded { name, ty })
            }
        }
    }

    /// The union and the name of its variant that the path `expr` gives, as
    /// `State::idle` does.
    pub fn variant_path(&mut self, expr: ExprId) -> Option<(TyId, Ident)> {
        let ExprKind::Path { base, name } = self.parsed.ast[expr].kind else { return None };
        if self.res.names.contains_key(&expr) || !self.lower(|lower| lower.is_type_expr(base)) {
            return None;
        }
        // What the path is a mistake in is reported where it is read as one.
        let before = (self.body.diagnostics.len(), self.goals.len());
        let ty = self.open_ty(base);
        if self.variant(ty, name.name).is_some() {
            return Some((ty, name));
        }
        self.body.diagnostics.truncate(before.0);
        self.goals.truncate(before.1);
        None
    }

    // ---------------------------------------------------------------------
    // Fields

    /// The field `name` of what `base` is, or is a reference to.
    pub fn field(&mut self, base: Node, name: Field, at: Span, span: Span) -> Node {
        let base_span = self.body[base].span;
        let base = self.peel(base, base_span);
        let ty = self.shallow(self.body[base].ty);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let Some(parts) = self.parts(ty) else {
            let kind = BodyErrorKind::NoField { ty: self.show(ty), name: self.db.show_field(name) };
            return self.fail(at, kind);
        };
        let found = parts.fields.iter().position(|part| part.name == name);
        let Some(index) = found.filter(|&index| parts.fields[index].shown) else {
            let kind = BodyErrorKind::NoField { ty: self.show(ty), name: self.db.show_field(name) };
            return self.fail(at, kind);
        };
        let part = parts.fields[index];
        if !part.visible {
            let (ty, name) = (self.show(ty), self.db.show_field(name));
            let kind = match parts.shape {
                Shape::Union => BodyErrorKind::PrivateVariant { ty, name },
                _ => BodyErrorKind::PrivateField { ty, name },
            };
            return self.fail(at, kind);
        }
        let index = index as u32;
        match parts.shape {
            Shape::Union => {
                let ty = self.intern(TyKind::Optional(part.ty));
                self.node(Kind::Payload { base, variant: index }, ty, span)
            }
            Shape::Raw => {
                let node = self.node(Kind::Field { base, index }, part.ty, span);
                if !self.in_unsafe {
                    self.after.raw_reads.push(node);
                }
                node
            }
            Shape::Struct | Shape::Packed => self.node(Kind::Field { base, index }, part.ty, span),
        }
    }

    /// The fields or variants of `ty`, as they are seen in this body. `None`
    /// for a type that has none.
    pub fn parts(&mut self, ty: TyId) -> Option<Parts> {
        match self.kind(ty) {
            TyKind::Named { def, args } => {
                let shape = self.db.def(def).kind;
                let declared = self.db.fields(def);
                let shape = match shape {
                    DefKind::Struct if declared.backing.is_some() => Shape::Packed,
                    DefKind::Struct => Shape::Struct,
                    DefKind::Union if declared.raw => Shape::Raw,
                    DefKind::Union => Shape::Union,
                    _ => return None,
                };
                let subst = Subst::of(def, args);
                let mut fields = Vec::with_capacity(declared.fields.len());
                for field in &declared.fields {
                    fields.push(Part {
                        name: field.name,
                        ty: self.put(&subst, field.ty),
                        visible: self.db.visible(field.vis, self.module),
                        shown: true,
                    });
                }
                Some(Parts { shape, fields })
            }
            TyKind::Record { union, fields } => {
                let fields = self.db.types.list(fields).to_vec();
                let part = |(name, ty)| Part { name, ty, visible: true, shown: true };
                Some(Parts {
                    shape: if union { Shape::Union } else { Shape::Struct },
                    fields: fields.into_iter().map(part).collect(),
                })
            }
            TyKind::View { of, fields } => {
                let mut parts = self.parts(of)?;
                let paths = self.db.types.list(fields).to_vec();
                for part in &mut parts.fields {
                    let below: Vec<List<Field>> = paths
                        .iter()
                        .copied()
                        .filter(|&path| self.db.types.list(path).first() == Some(&part.name))
                        .collect();
                    part.shown = !below.is_empty();
                    // A field of which only some parts are listed is seen as a
                    // view too.
                    if part.shown && below.iter().all(|path| path.len() > 1) {
                        let mut rest = Vec::new();
                        for path in below {
                            let names = self.db.types.list(path)[1..].to_vec();
                            rest.push(self.db.types.list_of(&names));
                        }
                        let fields = self.db.types.list_of(&rest);
                        part.ty = self.intern(TyKind::View { of: part.ty, fields });
                    }
                }
                Some(parts)
            }
            _ => None,
        }
    }

    /// Whether the free function `def` takes a receiver of the type `ty`, or a
    /// reference to one, as its first parameter.
    pub fn accepts(&mut self, def: DefId, ty: TyId) -> bool {
        let generics = self.db.generics(def);
        // The first parameter is one passed at run time.
        if generics.params.iter().any(|param| param.position == Some(0)) {
            return false;
        }
        let signature = self.db.signature(def);
        let Some(&first) = signature.params.first() else { return false };
        self.probe(|this| {
            let args = this.fresh_args(def);
            let subst = this.db.member_subst(def, args);
            let first = this.put(&subst, first);
            let first = this.behind_refs(first);
            let fits = match (this.kind(first), this.kind(ty)) {
                // A trait object or a view takes any type that becomes one.
                (TyKind::Any { traits, .. }, TyKind::Any { .. }) => traits.is_empty() || this.unify(first, ty),
                (TyKind::Any { traits, .. }, _) => (0..traits.len()).all(|index| {
                    let trait_ref = this.db.types.trait_ref(this.db.types.at(traits, index));
                    traits::solve(this.db, this.env, trait_ref.def, trait_ref.args, ty) != Answer::No
                }),
                (TyKind::View { of, .. }, _) => this.unify(of, ty),
                _ => this.unify(first, ty),
            };
            fits && generics.params.iter().enumerate().all(|(index, param)| {
                let (ParamKind::Type(bounds), Arg::Ty(arg)) = (param.kind, this.db.types.at(args, index)) else {
                    return true;
                };
                let arg = this.resolve(arg);
                let bounds = subst.bounds(this.db, this.env, bounds);
                this.db.types.has_vars(Arg::Ty(arg)) || traits::unsatisfied(this.db, this.env, bounds, arg).is_none()
            })
        })
    }

    /// The type behind every reference of `ty`.
    pub fn behind_refs(&self, ty: TyId) -> TyId {
        let mut ty = self.shallow(ty);
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty) {
            ty = self.shallow(to);
        }
        ty
    }
}

/// What holds fields or variants.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Struct,
    /// A packed struct, whose fields are not places of their own.
    Packed,
    Union,
    Raw,
}

pub struct Parts {
    pub shape: Shape,
    pub fields: Vec<Part>,
}

#[derive(Clone, Copy)]
pub struct Part {
    pub name: Field,
    pub ty: TyId,
    pub visible: bool,
    /// Whether the view it is seen through lists it.
    pub shown: bool,
}
