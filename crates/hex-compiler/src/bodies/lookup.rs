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
    comptime::within,
    infer::Resolve,
    places::{Part, Shape},
    tree::{FnRef, Kind, Node, Stands},
};
use crate::{
    db::Db,
    diagnostics::Reported,
    resolve::{DefId, DefKind, LocalId, Res},
    types::{
        impls,
        items::{ConstKind, ParamKind},
        subst::{Subst, param_value},
        traits::{self, Answer},
        ty::{Arg, Field, Fold, GenericId, TyId, TyKind},
        value::Place,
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
    /// A type or a constant whose arguments are not given yet, which only a `Decl` names
    /// here.
    Open(DefId),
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
        // The name is what `span` ends with.
        let name_at = Span::new(span.end.saturating_sub(1), span.end);
        self.see_from(name_at);
        let ty = self.resolve(ty);
        if let Some(head) = impls::head_of(&mut self.db.types, ty) {
            let table = self.db.impl_table();
            for &impl_def in table.inherent.get(&head).into_iter().flatten() {
                let Some(member) = self.item_in(impl_def, name, methods) else { continue };
                if !self.is_visible(self.db.def(member).vis) {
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
            let scope = self.db.traits_from(self.file, name_at.start, scope, self.module);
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
                ExprKind::Path { base, name } => self.member_path(expr, base, name, span),
                _ => Item::Value(self.failed_earlier(expr)),
            };
        };
        let node = match res {
            Res::Local(local) => match self.stands_for(local) {
                Stands::Value(value) => self.constant_use(value, span),
                Stands::Failed(reported) => {
                    let ty = self.db.types.error(reported);
                    self.node(Kind::Error, ty, span)
                }
                Stands::Local(_) if self.is_outside(local) => self.outside_local(local, span),
                Stands::Local(local) => {
                    let ty = self.body.locals[local.index()].ty;
                    self.node(Kind::Local(local), ty, span)
                }
            },
            Res::Generic { owner, index } => {
                let id = GenericId { owner, index };
                match self.db.generic_param(id).map(|param| param.kind) {
                    Some(ParamKind::Value(ty)) => {
                        let given = self.db.given(self.def).unwrap_or_default();
                        let ty = self.put(&given, ty);
                        let value = param_value(&mut self.db.types, id);
                        let value = given.arg(self.db, self.env, Arg::Value(value));
                        let kind = self.known_argument(value).unwrap_or(Kind::Generic(id));
                        self.node(kind, ty, span)
                    }
                    _ => self.type_value(expr),
                }
            }
            Res::SelfType(_) | Res::Builtin(_) => self.type_value(expr),
            Res::Def(def) => match self.def_item(def, span) {
                Some(item) => return item,
                None => self.type_value(expr),
            },
        };
        Item::Value(node)
    }

    /// What a path that names `def` gives, which is written at `span`. `None` for what is
    /// no function and no value.
    pub fn def_item(&mut self, def: DefId, span: Span) -> Option<Item> {
        let kind = self.db.def(def).kind;
        let node = match kind {
            DefKind::Fn => {
                return Some(Item::Fn(Callee {
                    def,
                    outer: List::EMPTY,
                    self_ty: None,
                    written: None,
                }));
            }
            DefKind::Static if self.db.has_attr(def, "thread_local") => {
                let name = self.source(span);
                self.fail(span, BodyErrorKind::ThreadLocal { name })
            }
            DefKind::Static => {
                let ty = match self.db.const_item(def).kind {
                    ConstKind::Value { ty, .. } => self.db.types.erase(ty),
                    ConstKind::Failed(reported) => self.db.types.error(reported),
                    _ => return None,
                };
                let node = self.node(Kind::Static(def), ty, span);
                if self.is_foreign(def) && !self.in_unsafe {
                    self.after.unsafe_places.push((node, Unsafe::ForeignStatic));
                }
                node
            }
            DefKind::Module if self.in_comptime => self.module_value(def, span),
            DefKind::Const if self.db.param_shapes(def).is_empty() => {
                if let ConstKind::Type { .. } = self.db.const_item(def).kind {
                    return None;
                }
                self.constant_use(FnRef { def, args: List::EMPTY }, span)
            }
            _ => return None,
        };
        Some(Item::Value(node))
    }

    /// The module `def` as a value, which is the number of its definition.
    fn module_value(&mut self, def: DefId, span: Span) -> Node {
        let ty = self.intern(TyKind::Module);
        self.node(Kind::Int(def.index() as i128), ty, span)
    }

    /// Whether the part that is checked on its own does not declare `name`.
    pub fn is_outside(&self, name: LocalId) -> bool {
        let span = self.res.locals[name.index()].name.span;
        self.outside.as_ref().is_some_and(|outside| !within(span, outside.part))
    }

    /// The error for the local `name` where its value is needed before the program runs.
    pub fn run_time_name(&self, name: LocalId, text: Symbol) -> BodyErrorKind {
        let own = self.res.locals.get(name.index());
        let is_param = own.is_some_and(|local| local.is_param && local.closure.is_none());
        let name = self.db.text(text).to_string();
        match is_param {
            true => BodyErrorKind::RunTimeParam { name },
            false => BodyErrorKind::RunTimeName { name },
        }
    }

    /// The local `name` of the body around, which has its value only when the program
    /// runs, and this is computed before. In a `@typeof` one of its type stands in.
    fn outside_local(&mut self, name: LocalId, span: Span) -> Node {
        if !self.in_typeof {
            let kind = self.run_time_name(name, self.res.locals[name.index()].name.name);
            return self.fail(span, kind);
        }
        let declared = self.res.locals[name.index()].name.span;
        let at = Place(self.file, span);
        let mut outside = self.outside.as_mut();
        while let Some(own) = outside {
            if own.around.as_ref().is_some_and(|around| !within(declared, around.part)) {
                outside = own.around.as_mut();
                continue;
            }
            let local = match own.names.get(&name) {
                Some(&Stands::Local(local)) => local,
                _ => name,
            };
            let ty = own.locals[local.index()].ty;
            let ty = Resolve::new(&mut self.db.types, &own.table, &mut own.inside, at).fold_ty(ty);
            if self.db.types.has_vars(Arg::Ty(ty)) {
                return self.fail(span, BodyErrorKind::TypeNeeded);
            }
            let local = self.declare(name);
            self.body.locals[local.index()].ty = ty;
            return self.node(Kind::Local(local), ty, span);
        }
        unreachable!("some body around declares it")
    }

    /// What `local` of the source is here.
    pub fn stands_for(&self, local: LocalId) -> Stands {
        self.names.get(&local).copied().unwrap_or(Stands::Local(local))
    }

    /// The local of the body that `local` of the source is.
    pub fn local(&self, local: LocalId) -> LocalId {
        match self.stands_for(local) {
            Stands::Local(own) => own,
            // Only a pattern of what is not checked binds one that has a value.
            Stands::Value(_) | Stands::Failed(_) => local,
        }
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
        self.fail(span, BodyErrorKind::NotAValue { name })
    }

    /// The constant `of`, whose arguments are in the order of `member_args`.
    /// The value that is given for a parameter, when it is known.
    pub fn known_argument(&mut self, value: Arg) -> Option<Kind> {
        let Arg::Value(value) = value else { return None };
        let value = self.db.types.value(value);
        match (value.as_constant(), value.as_data()) {
            (Some(number), _) => Some(Kind::Int(number)),
            (_, Some(data)) => Some(Kind::Const(self.db.constant_of(data))),
            _ => None,
        }
    }

    pub fn constant_use(&mut self, of: FnRef, span: Span) -> Node {
        match self.constant_ty(of) {
            Some(ty) => self.node(Kind::Const(of), ty, span),
            None => {
                let name = self.source(span);
                self.fail(span, BodyErrorKind::NotAValue { name })
            }
        }
    }

    /// The type of what the constant `of` holds. `None` for one that is a type.
    fn constant_ty(&mut self, of: FnRef) -> Option<TyId> {
        let ty = match self.db.const_item(of.def).kind {
            ConstKind::Value { ty, .. } => ty,
            ConstKind::Failed(reported) => return Some(self.db.types.error(reported)),
            ConstKind::Inferred => self.db.body(of.def).ret,
            ConstKind::Type { .. } => return None,
        };
        let subst = self.db.member_subst(of.def, of.args);
        Some(self.put(&subst, ty))
    }

    /// The type of what `of` holds, a value that was computed.
    pub fn value_ty(&mut self, of: FnRef) -> TyId {
        match self.constant_ty(of) {
            Some(ty) => self.shallow(ty),
            None => unreachable!("a value that was computed has a type"),
        }
    }

    /// `base::name`, which goes on from a type or a trait and is `whole`.
    fn member_path(&mut self, whole: ExprId, base: ExprId, name: Ident, span: Span) -> Item {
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
        let is_module = |db: &Db, res: &Res| matches!(res, &Res::Def(def) if db.def(def).kind == DefKind::Module);
        if self.res.names.get(&base).is_some_and(|res| is_module(self.db, res)) {
            // What it does not have, or does not show, is reported.
            return Item::Value(self.failed_earlier(whole));
        }
        if !self.lower(|lower| lower.is_path_type(base)) {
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
                _ => {
                    self.require_impl(member, args, span);
                    Item::Value(self.constant_use(FnRef { def: member, args }, span))
                }
            },
            Ok(None) if let Some(variant) = variant => Item::Value(self.variant_value(ty, variant, name, span)),
            Ok(None) if !self.hidden && self.lower(|lower| lower.has_assoc_ty(whole)) => {
                Item::Value(self.type_value(whole))
            }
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
        let reported = self.failed_already(span);
        let ty = self.db.types.error(reported);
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
        self.trait_member(def, args, self_ty, member, span)
    }

    /// The function or constant `member` of a trait, for `self_ty`.
    pub fn trait_member(&mut self, def: DefId, args: List<Arg>, self_ty: TyId, member: DefId, span: Span) -> Item {
        let callee = self.callee_of(Found::Trait { def, args, member }, self_ty);
        if self.db.def(member).kind == DefKind::Fn {
            return Item::Fn(callee);
        }
        self.implements(self_ty, def, args, span);
        let subst = Subst::of_trait(def, args, self_ty);
        self.require(def, args, &subst, span);
        Item::Value(self.constant_use(FnRef { def: member, args: callee.outer }, span))
    }

    /// The impl that the constant `member` is in, with the arguments `args`, has what it
    /// asks for.
    pub fn require_impl(&mut self, member: DefId, args: List<Arg>, span: Span) {
        if let Some(parent) = self.db.impl_or_trait(member) {
            self.require(parent, args, &Subst::of(parent, args), span);
        }
    }

    // ---------------------------------------------------------------------
    // Variants

    /// Whether `ty` is a tagged union.
    pub fn is_union(&mut self, ty: TyId) -> bool {
        self.parts(ty).is_some_and(|parts| parts.shape == Shape::Union)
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
        if self.res.names.contains_key(&expr) || !self.lower(|lower| lower.is_path_type(base)) {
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
                this.db.types.has_vars(Arg::Ty(arg)) || traits::may_satisfy(this.db, this.env, bounds, arg)
            })
        })
    }
}
