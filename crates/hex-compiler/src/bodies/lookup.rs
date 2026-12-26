//! What a name after a type or a value finds (spec 6.1.2, 9.8.2), and what a
//! path names.

use hex_syntax::{
    ast::{ExprId, ExprKind, Ident},
    list::List,
    span::Span,
    symbol::Symbol,
};

use super::{
    BodyErrorKind, Checker, Unsafe,
    places::{Part, Shape},
    tree::{FnRef, Kind, Node},
};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, DefKind, Res},
    types::{
        impls,
        items::{ConstKind, ParamKind},
        subst::{Subst, param_value},
        traits::{self, Answer},
        ty::{Arg, Field, GenericId, TyId, TyKind},
        values,
    },
};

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
    /// The type before the `::`, when it is written with origins.
    pub written: Option<TyId>,
}

impl Checker<'_> {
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
            Found::Inherent { args, member } => Callee {
                def: member,
                outer: args,
                self_ty: None,
                written: None,
            },
            Found::Trait { args, member, .. } => {
                let mut outer = vec![Arg::Ty(ty)];
                outer.extend_from_slice(self.db.types.list(args));
                let outer = self.db.types.list_of(&outer);
                Callee {
                    def: member,
                    outer,
                    self_ty: Some(ty),
                    written: None,
                }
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
                return self.unwritten(ty);
            }
        };
        let kind = self.db.def(def).kind;
        let is_type = matches!(kind, DefKind::Struct | DefKind::Union);
        if self.db.param_shapes(def).is_empty() {
            let ty = self.lower(|lower| lower.ty(expr));
            return self.unwritten(ty);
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
        self.unwritten(ty)
    }

    /// `ty` without the origins that are written in it, which are kept for the
    /// path that it starts.
    fn unwritten(&mut self, ty: TyId) -> TyId {
        self.written = self.db.types.has_origins(Arg::Ty(ty)).then_some(ty);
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
            Res::Local(local) if let Some(&value) = self.values.get(&local) => self.constant_use(value, span),
            Res::Local(local) => {
                let ty = self.body.locals[local.index()].ty;
                self.node(Kind::Local(local), ty, span)
            }
            Res::Generic { owner, index } => {
                let id = GenericId { owner, index };
                match self.db.generic_param(id).map(|param| param.kind) {
                    Some(ParamKind::Value(ty)) => {
                        let given = self.db.given(self.def).unwrap_or_default();
                        let ty = self.put(&given, ty);
                        let value = param_value(&mut self.db.types, id);
                        let known = match given.arg(self.db, self.env, Arg::Value(value)) {
                            Arg::Value(value) => self.db.types.value(value).as_constant(),
                            _ => None,
                        };
                        self.node(known.map_or(Kind::Generic(id), Kind::Int), ty, span)
                    }
                    _ => self.not_a_value(expr),
                }
            }
            Res::SelfType(_) | Res::Builtin(_) => self.not_a_value(expr),
            Res::Def(def) if kind == DefKind::Fn => {
                return Item::Fn(Callee {
                    def,
                    outer: List::EMPTY,
                    self_ty: None,
                    written: None,
                });
            }
            Res::Def(def) => match kind {
                DefKind::Static if self.db.has_attr(def, "thread_local") => {
                    let name = self.source(span);
                    self.fail(span, BodyErrorKind::ThreadLocal { name })
                }
                DefKind::Static => {
                    let ty = match self.db.const_item(def).kind {
                        ConstKind::Value { ty, .. } => self.db.types.erase(ty),
                        ConstKind::Failed(reported) => self.db.types.error(reported),
                        _ => return Item::Value(self.not_a_value(expr)),
                    };
                    let node = self.node(Kind::Static(def), ty, span);
                    if self.is_foreign(def) && !self.in_unsafe {
                        self.after.unsafe_places.push((node, Unsafe::ForeignStatic));
                    }
                    node
                }
                DefKind::Const if self.db.param_shapes(def).is_empty() => {
                    self.constant_use(FnRef { def, args: List::EMPTY }, span)
                }
                _ => self.not_a_value(expr),
            },
        };
        Item::Value(node)
    }

    /// Whether an `extern` block declares `def`.
    pub fn is_foreign(&self, def: DefId) -> bool {
        let parent = self.db.def(def).parent;
        parent.is_some_and(|parent| self.db.def(parent).kind == DefKind::Foreign)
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
        self.written = None;
        let ty = self.open_ty(base);
        let written = self.written.take();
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
            Ok(Some(Found::Trait { def, args, .. })) => match self.trait_item_path(def, args, ty, name, span) {
                Item::Fn(callee) => Item::Fn(Callee { written, ..callee }),
                other => other,
            },
            Ok(Some(found @ Found::Inherent { args, member })) => match self.db.def(member).kind {
                DefKind::Fn => Item::Fn(Callee { written, ..self.callee_of(found, ty) }),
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
        self.implements(self_ty, def, args, span);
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
        match self.part(ty, Field::Named(name))? {
            (Shape::Union, index, part) => Some((index, part)),
            _ => None,
        }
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

    /// Whether the free function `def` takes a value of the type `ty`, or a
    /// reference to one, first. An error may suggest it then (spec 9.8.2).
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
                // A trait object takes any type that becomes one.
                (TyKind::Any { traits, .. }, TyKind::Any { .. }) => traits.is_empty() || this.unify(first, ty),
                (TyKind::Any { traits, .. }, _) => (0..traits.len()).all(|index| {
                    let trait_ref = this.db.types.trait_ref(this.db.types.at(traits, index));
                    traits::solve(this.db, this.env, trait_ref.def, trait_ref.args, ty) != Answer::No
                }),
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
}
