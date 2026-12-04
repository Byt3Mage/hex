//! Methods and associated items: `x.f(args)`, `x?.f(args)`, and paths
//! such as `Color::Red`, `Vec::new` and `Show::show`.
//!
//! A method call looks in three places, in order, and the first that has a
//! match wins; two matches in the same place are an error:
//!
//! 1. functions in the inherent impls of the receiver's type;
//! 2. methods of traits in scope that the type implements, including the
//!    traits that bound a generic parameter or make up an `any(...)`;
//! 3. a free function of that name in scope whose first parameter accepts
//!    the receiver.
//!
//! References in front of the receiver are looked through to find its
//! type. The receiver is then passed as the first parameter wants it: as
//! it is, as `&x` or `&mut x`, or as `*x`.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind, ItemScope, Res},
    sema::{
        errors::SemaErrorKind,
        impls, items,
        thir::{Callee, Receiver, Value},
        traits::{self, Answer},
        ty::{GenericId, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, symbol::Symbol},
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Paths

    /// `base::name` used as a value: an item reached through modules, a
    /// trait's method, an enum variant, or a function of a type.
    pub(super) fn path_value(&mut self, expr: ExprId, base: ExprId, name: Ident, explicit: &[ExprId]) -> TyId {
        if self.res.names.contains_key(&expr) {
            // Name resolution followed the path through modules.
            return self.name_value(expr, explicit);
        }
        if let Some(&Res::Def(def)) = self.res.names.get(&base)
            && self.db.def(def).kind == DefKind::Trait
        {
            return match items::child_named(self.db, def, name.name, DefKind::Fn) {
                Some(method) => self.item_value(expr, method, None, explicit),
                None => {
                    let (name, on) = (self.db.name(name.name).to_string(), self.text(base));
                    self.fail(expr, SemaErrorKind::NoAssocItem { name, on })
                }
            };
        }
        let ty = self.named_type(base);
        self.record(base, ty);
        if ty == TyId::ERROR {
            return TyId::ERROR;
        }
        self.assoc_value(expr, base, ty, name, explicit)
    }

    /// The item `name` of the type `ty`: a variant, or a function from an
    /// inherent impl or an implemented trait.
    fn assoc_value(&mut self, expr: ExprId, base: ExprId, ty: TyId, name: Ident, explicit: &[ExprId]) -> TyId {
        if let Some(variants) = self.enum_variants(ty)
            && variants.contains(&name.name)
        {
            return self.variant_value(expr, ty, name);
        }
        let found = match self.inherent_fns(ty, name.name).as_slice() {
            [] => self.trait_fns(ty, name.name),
            inherent => inherent.to_vec(),
        };
        match found.as_slice() {
            [def] => self.item_value(expr, *def, Some(ty), explicit),
            [] => {
                let (name, on) = (self.db.name(name.name).to_string(), self.text(base));
                self.fail(expr, SemaErrorKind::NoAssocItem { name, on })
            }
            _ => {
                let (name, ty) = (self.db.name(name.name).to_string(), self.show(ty));
                self.fail(expr, SemaErrorKind::AmbiguousMethod { name, ty })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Method calls

    /// `base.name(args)`, or `base?.name(args)` when `optional`, where
    /// `field` is the `base.name` expression.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn method_call(
        &mut self,
        expr: ExprId,
        field: ExprId,
        base: ExprId,
        name: FieldName,
        args: &[ExprId],
        hint: Option<TyId>,
        optional: bool,
    ) -> TyId {
        let base_ty = self.expr(base, None);
        let receiver = match optional {
            true => self.optional_inner(base, base_ty),
            false => Some(base_ty),
        };
        let Some(receiver) = receiver else {
            self.check_args_loosely(args);
            return TyId::ERROR;
        };
        let (lookup, _) = self.strip_refs(receiver);
        let FieldName::Named(name) = name else {
            self.check_args_loosely(args);
            let (name, ty) = (self.text(field), self.show(lookup));
            return self.fail(field, SemaErrorKind::NoMethod { name, ty });
        };
        match self.kind(lookup) {
            TyKind::Error => {
                self.check_args_loosely(args);
                return TyId::ERROR;
            }
            TyKind::Var(_, VarKind::Any) => {
                self.check_args_loosely(args);
                return self.fail(base, SemaErrorKind::TypeAnnotationsNeeded);
            }
            _ => {}
        }
        let Some((def, self_ty)) = self.find_method(field, lookup, name.name) else {
            self.check_args_loosely(args);
            return TyId::ERROR;
        };
        let span = self.span(field);
        let (fn_ty, mut callee) = self.instantiate_fn(def, span, self_ty, &[]);
        // A trait method on a trait object goes through the vtable; a method
        // of an impl for `any` is an ordinary call.
        let in_trait = self
            .db
            .def(def)
            .parent
            .is_some_and(|parent| self.db.def(parent).kind == DefKind::Trait);
        if matches!(self.kind(lookup), TyKind::Any(_)) && in_trait {
            callee = Callee::Dynamic { method: def };
        }
        self.record(field, fn_ty);
        self.t().values.insert(field, Value::Item(callee.clone()));
        let TyKind::Fn { params, ret } = self.kind(fn_ty) else {
            unreachable!("functions have function types")
        };
        let Some((&first, rest)) = params.split_first() else {
            let (expected, found) = (0, args.len() + 1);
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::WrongCallArgs { expected, found });
        };
        let how = self.pass_receiver(base, receiver, first);
        self.t().receivers.insert(expr, how);
        self.t().calls.insert(expr, callee);
        // The method's comptime parameters take their arguments here; the
        // arguments start after the receiver.
        let Some(args) = self.comptime_args(expr, field, args, 1) else { return TyId::ERROR };
        self.check_args(expr, rest, &args, ret, if optional { None } else { hint });
        match optional {
            true => self.intern(TyKind::Optional(ret)),
            false => ret,
        }
    }

    /// The method `name` for a receiver whose type, references looked
    /// through, is `ty`, and the type to instantiate it for; `None` after
    /// reporting that there is none, or more than one.
    fn find_method(&mut self, field: ExprId, ty: TyId, name: Symbol) -> Option<(DefId, Option<TyId>)> {
        let mut tiers = vec![self.inherent_fns(ty, name)];
        tiers.push(self.trait_fns(ty, name));
        for found in tiers {
            match found.as_slice() {
                [] => continue,
                [def] => return Some((*def, Some(ty))),
                _ => {
                    let (name, ty) = (self.db.name(name).to_string(), self.show(ty));
                    self.fail(field, SemaErrorKind::AmbiguousMethod { name, ty });
                    return None;
                }
            }
        }
        if let Some(&def) = self.res.method_fns.get(&field)
            && self.first_param_accepts(def, ty)
        {
            return Some((def, None));
        }
        let (name, ty) = (self.db.name(name).to_string(), self.show(ty));
        self.fail(field, SemaErrorKind::NoMethod { name, ty });
        None
    }

    /// Passes the receiver, of type `receiver`, as the first parameter of
    /// type `first`: as it is, by reference, or by dereferencing.
    fn pass_receiver(&mut self, base: ExprId, receiver: TyId, first: TyId) -> Receiver {
        let wants_ref = match self.kind(first) {
            TyKind::Ref { mutable, .. } => Some(mutable),
            _ => None,
        };
        let has_ref = matches!(self.kind(receiver), TyKind::Ref { .. });
        let (how, passed) = match (wants_ref, has_ref) {
            (Some(mutable), false) => {
                // A shared borrow only reads, so it may borrow a union
                // payload's copy. A mutable one would change that copy and
                // not the union.
                match self.place(base) {
                    super::place::Place::Immutable if mutable => {
                        self.fail(base, SemaErrorKind::Immutable { what: "borrow `&mut`" });
                    }
                    super::place::Place::Payload if mutable => {
                        self.fail(base, SemaErrorKind::PayloadNotAPlace);
                    }
                    _ => {}
                }
                let how = if mutable { Receiver::RefMut } else { Receiver::Ref };
                (how, self.intern(TyKind::Ref { mutable, to: receiver }))
            }
            (None, true) => {
                let TyKind::Ref { to, .. } = self.kind(receiver) else { unreachable!("checked above") };
                (Receiver::Deref, to)
            }
            _ => (Receiver::AsIs, receiver),
        };
        self.coerce_to(base, passed, first);
        how
    }

    // ---------------------------------------------------------------------
    // Where functions are found

    /// The functions named `name` in the inherent impls of `ty`'s
    /// constructor.
    fn inherent_fns(&mut self, ty: TyId, name: Symbol) -> Vec<DefId> {
        let ty = self.resolved(ty);
        let Some(head) = impls::head_of(self.db, ty) else { return Vec::new() };
        let table = self.db.impl_table();
        let mut found = Vec::new();
        for &impl_def in table.inherent(head) {
            if let Some(def) = items::child_named(self.db, impl_def, name, DefKind::Fn)
                && self.item_visible(def)
            {
                found.push(def);
            }
        }
        found
    }

    /// The methods named `name` of traits in scope that `ty` implements or
    /// may yet implement.
    fn trait_fns(&mut self, ty: TyId, name: Symbol) -> Vec<DefId> {
        let ty = self.resolved(ty);
        let mut found = Vec::new();
        for trait_def in self.traits_in_scope(ty) {
            let Some(method) = items::child_named(self.db, trait_def, name, DefKind::Fn) else { continue };
            let args = self.fresh_args(trait_def);
            if traits::solve(self.db, trait_def, &args, ty) != Answer::No {
                found.push(method);
            }
        }
        found
    }

    /// The traits whose methods `x.f()` may call on a value of type `ty`:
    /// those named in scope here, the `core` prelude's, and those that
    /// bound `ty` when it is a generic parameter or an `any(...)`.
    fn traits_in_scope(&mut self, ty: TyId) -> Vec<DefId> {
        let mut candidates: Vec<DefId> = Vec::new();
        let data = self.db.def(self.owner).clone();
        let mut scope = data.scope;
        loop {
            match scope {
                ItemScope::Block(block) => {
                    let block = self.db.block_scope(block).clone();
                    candidates.extend(block.items.values().copied());
                    scope = block.parent;
                }
                ItemScope::Module(module) => {
                    let map = self.db.def_map(data.package);
                    candidates.extend(map.modules[&module].names.values().map(|b| b.def));
                    break;
                }
            }
        }
        let core = self.db.core_package();
        if data.package != core {
            let root = self.db.package_items(core).root;
            let map = self.db.def_map(core);
            candidates.extend(
                map.modules[&root]
                    .names
                    .values()
                    .filter(|b| b.vis == Visibility::Pub)
                    .map(|b| b.def),
            );
        }
        let bounds: Vec<TraitRef> = match self.kind(ty) {
            TyKind::Param(param) => items::param_bounds(self.db, param),
            TyKind::Any(traits) => traits.to_vec(),
            _ => Vec::new(),
        };
        candidates.extend(traits::elaborate(self.db, &bounds, ty).iter().map(|b| b.def));
        let mut out: Vec<DefId> = Vec::new();
        for def in candidates {
            if (self.db.def(def).kind == DefKind::Trait) && !out.contains(&def) {
                out.push(def);
            }
        }
        out
    }

    /// Whether the free function `def`'s first parameter can take a
    /// receiver of type `ty`: its type, references looked through, has the
    /// same constructor, or is one of the function's own type parameters.
    fn first_param_accepts(&mut self, def: DefId, ty: TyId) -> bool {
        let sig = self.db.fn_sig(def);
        let Some(&first) = sig.params.first() else { return false };
        let mut param = first;
        while let TyKind::Ref { to, .. } = self.db.types.kind(param) {
            param = *to;
        }
        if let TyKind::Param(GenericId { owner, .. }) = self.db.types.kind(param)
            && *owner == def
        {
            return true;
        }
        let ty = self.resolved(ty);
        match (impls::head_of(self.db, param), impls::head_of(self.db, ty)) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self.could_unify(param, ty),
            _ => false,
        }
    }

    /// Whether a function in an impl is visible from this body.
    fn item_visible(&mut self, def: DefId) -> bool {
        let data = self.db.def(def).clone();
        let here = self.db.def(self.owner).module;
        crate::resolve::visible(self.db, data.vis, data.module, here)
    }
}
