//! Methods and associated items: `x.f(args)`, `x?.f(args)`, and paths
//! such as `Color::Red`, `List::new` and `Show::show`.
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
//! A receiver that is still an untyped integer or float literal takes its
//! default type, `int` or `float`, before any of this (spec 7.2.6), so its
//! type's own functions are found as its traits' are.
//!
//! References in front of the receiver are looked through to find its
//! type. The receiver is then passed as the first argument of an ordinary
//! call, as the first parameter wants it: as it is, as `&x` or `&mut x`,
//! or as `*x`. `x?.f(args)` calls `f` on the value inside the optional,
//! where it is, and gives `null` when there is none.

use super::{Checker, call::Receiver, place::MAX_DEREFS};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, DefKind, ItemScope, Res},
    sema::{
        assoc_ty,
        errors::SemaErrorKind,
        impls, items,
        tables::intrinsics::Intrinsic,
        thir::{Callee, TExprId, TExprKind},
        traits::{self, Answer},
        ty::{Arg, GenericId, List, Prim, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, symbol::Symbol},
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Paths

    /// `base::name` used as a value: an item reached through modules, a
    /// trait's method, an enum variant, or a function of a type.
    pub(super) fn path_value(&mut self, expr: ExprId, base: ExprId, name: Ident, explicit: &[ExprId]) -> TExprId {
        if self.res.names.contains_key(&expr) {
            // Name resolution followed the path through modules.
            return self.name_value(expr, explicit);
        }
        let ast = self.ast();
        if let Some((of, trait_expr)) = assoc_ty::qualified_head(&ast.ast, base) {
            return self.qualified_value(expr, of, trait_expr, name, explicit);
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
        if self.broken_module_path(base) {
            let span = self.span(expr);
            let reported = self.unresolved(base);
            return self.error_node(span, reported);
        }
        let ty = self.named_type(base);
        if let Some(reported) = self.db.types.as_error(ty) {
            let span = self.span(expr);
            return self.error_node(span, reported);
        }
        self.assoc_value(expr, base, ty, name, explicit)
    }

    /// Whether `base`, the part of a path before its last name, goes through
    /// modules that name resolution could not follow to the end. A module
    /// that lacks the next name, and a name that is not found at all, have
    /// both been reported, so the path is not looked at again as a type.
    fn broken_module_path(&self, base: ExprId) -> bool {
        crate::stack::deep(|| match self.res.names.get(&base) {
            Some(&Res::Def(def)) => self.db.def(def).kind == DefKind::Module,
            Some(_) => false,
            None => match self.ast().ast[base].kind {
                ExprKind::Name(_) => true,
                ExprKind::Path { base, .. } => self.broken_module_path(base),
                _ => false,
            },
        })
    }

    /// The item `name` of the type `ty`: a variant, or a function or a
    /// constant from an inherent impl or an implemented trait.
    fn assoc_value(&mut self, expr: ExprId, base: ExprId, ty: TyId, name: Ident, explicit: &[ExprId]) -> TExprId {
        if let Some(variants) = self.enum_variants(ty)
            && variants.contains(&name.name)
        {
            return self.variant_value(expr, ty, name);
        }
        let found = match self.inherent_items(ty, name.name, DefKind::Fn).as_slice() {
            [] => self.trait_items(ty, name.name, DefKind::Fn),
            inherent => inherent.to_vec(),
        };
        match found.as_slice() {
            [def] => self.item_value(expr, *def, Some(ty), explicit),
            [] => match self.assoc_const(expr, ty, name) {
                Some(node) => node,
                None => {
                    let (name, on) = (self.db.name(name.name).to_string(), self.text(base));
                    self.fail(expr, SemaErrorKind::NoAssocItem { name, on })
                }
            },
            _ => {
                let (name, ty) = (self.db.name(name.name).to_string(), self.show(ty));
                self.fail(expr, SemaErrorKind::AmbiguousMethod { name, ty })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Method calls

    /// `base.name(args)`, or `base?.name(args)` when `optional`, where
    /// `field` is the `base.name` expression; `explicit` are the method's
    /// explicit inference arguments, as in `base.name<T>(args)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn method_call(
        &mut self,
        expr: ExprId,
        field: ExprId,
        base: ExprId,
        name: FieldName,
        explicit: &[ExprId],
        args: &[ExprId],
        hint: Option<TyId>,
        optional: bool,
    ) -> TExprId {
        let span = self.span(expr);
        let mut base_node = self.expr(base, None);
        let base_ty = self.ty_of(base_node);
        let receiver_ty = match optional {
            true => self.optional_inner(base, base_ty),
            false => Ok(base_ty),
        };
        let mut receiver_ty = match receiver_ty {
            Ok(receiver_ty) => receiver_ty,
            Err(reported) => {
                self.check_args_loosely(args);
                return self.error_node(span, reported);
            }
        };
        let (mut lookup, _) = self.strip_refs(receiver_ty);
        let FieldName::Named(name) = name else {
            self.check_args_loosely(args);
            let (name, ty) = (self.text(field), self.show(lookup));
            return self.fail(field, SemaErrorKind::NoMethod { name, ty });
        };
        match self.known_kind(lookup) {
            TyKind::Error(reported) => {
                self.check_args_loosely(args);
                return self.error_node(span, reported);
            }
            TyKind::Var(_, VarKind::Any) => {
                self.check_args_loosely(args);
                return self.fail(base, SemaErrorKind::TypeAnnotationsNeeded);
            }
            TyKind::Var(_, kind @ (VarKind::Int | VarKind::Float)) => {
                let default = match kind {
                    VarKind::Int => self.prim(Prim::I64),
                    _ => self.prim(Prim::F64),
                };
                self.unify(span, default, lookup);
                lookup = default;
            }
            _ => {}
        }
        // A type with no such method of its own is looked through its
        // `Deref` target, as a `List(T)` finds the methods of `[T]`, and
        // the receiver becomes the target's place.
        for _ in 0..MAX_DEREFS {
            if optional || self.has_method(field, lookup, name.name) {
                break;
            }
            let Some(target) = self.deref_target(lookup, false) else { break };
            let (_, derefs) = self.strip_refs(self.ty_of(base_node));
            let place = self.derefs(base_node, derefs);
            base_node = self.deref_place(place, lookup, target);
            (receiver_ty, lookup) = (target, target);
        }
        let (def, self_ty) = match self.find_method(field, lookup, name.name) {
            Ok(found) => found,
            Err(reported) => {
                self.check_args_loosely(args);
                return self.error_node(span, reported);
            }
        };
        let def = self.mutable_cast(def, receiver_ty, lookup);
        let field_span = self.span(field);
        // The receiver is the first parameter (spec 9.8.2), which a value
        // computed at run time cannot be when it is a comptime parameter.
        if self.comptime_first(def) {
            // Only the arguments for run-time parameters are expressions.
            let runtime = items::runtime_args(self.db, def, args, Receiver::Runtime.first());
            self.check_args_loosely(&runtime);
            let name = self.db.name(name.name).to_string();
            return self.fail(field, SemaErrorKind::ComptimeReceiver { name });
        }
        let (fn_ty, mut callee) = self.instantiate_fn(def, field_span, self_ty, explicit);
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
        let TyKind::Fn { params, ret } = self.kind(fn_ty) else {
            let reported = self.internal(span, "a method has a type other than a function type");
            return self.error_node(span, reported);
        };
        let params = self.db.types.list(params).to_vec();
        let Some((&first, rest)) = params.split_first() else {
            let (expected, found) = (0, args.len() + 1);
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::WrongCallArgs { expected, found });
        };
        // Inside `x?.f()`, the receiver is the value in the optional, which
        // is never borrowed in place (`chained_receiver`).
        let (receiver, take) = match optional {
            true => {
                let base_span = self.span(base);
                let chained = self.node(TExprKind::Chained, receiver_ty, base_span);
                self.chained_receiver(chained, first)
            }
            false => (base_node, false),
        };
        let receiver = self.pass_receiver(receiver, base_node, first);
        // The method's comptime parameters take their arguments here; the
        // arguments start after the receiver. A trait method's own
        // arguments are listed on their own. A method called through a
        // vtable has no comptime parameters (spec 8.3.2).
        let written = match self.expand(args) {
            Ok(Some(items)) => items,
            Ok(None) => {
                let ty = hint.unwrap_or_else(|| self.fresh());
                return self.deferred(expr, ty);
            }
            Err(reported) => {
                self.check_args_loosely(args);
                return self.error_node(span, reported);
            }
        };
        let args = match callee {
            Callee::Fn { def, args: generic_args } => {
                self.bind_comptime_args(expr, def, generic_args, written, Receiver::Runtime)
            }
            Callee::Trait { method, args: own, .. } => {
                self.bind_comptime_args(expr, method, own, written, Receiver::Runtime)
            }
            Callee::Dynamic { method } if !items::comptime_positions(self.db, method).is_empty() => {
                Err(self.internal(span, "a method with comptime parameters is called through a vtable"))
            }
            _ => Ok(written),
        };
        let args = match args {
            Ok(args) => args,
            Err(reported) => return self.error_node(span, reported),
        };
        let (rest, prelude) = match self.check_args(expr, rest, &args, ret, if optional { None } else { hint }) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let mut all = Vec::with_capacity(rest.len() + 1);
        all.push(receiver);
        all.extend_from_slice(self.out.list(rest));
        let args = self.list(&all);
        let call = self.node(TExprKind::Call { callee, args }, ret, span);
        let call = self.with_prelude(prelude, call);
        match optional {
            true => {
                let ty = self.intern(TyKind::Optional(ret));
                self.node(
                    TExprKind::OptChain { base: base_node, then: call, flatten: false, take },
                    ty,
                    span,
                )
            }
            false => call,
        }
    }

    /// Whether `find_method` finds anything named `name` for `ty`, without
    /// reporting.
    fn has_method(&mut self, field: ExprId, ty: TyId, name: Symbol) -> bool {
        if !self.inherent_items(ty, name, DefKind::Fn).is_empty() || !self.trait_items(ty, name, DefKind::Fn).is_empty()
        {
            return true;
        }
        match self.res.method_fns.get(&field) {
            Some(&def) => self.first_param_accepts(def, ty),
            None => false,
        }
    }

    /// The method `name` for a receiver whose type, references looked
    /// through, is `ty`, and the type to instantiate it for; otherwise the
    /// proof that there is none, or more than one, is reported.
    fn find_method(&mut self, field: ExprId, ty: TyId, name: Symbol) -> Result<(DefId, Option<TyId>), Reported> {
        let mut tiers = vec![self.inherent_items(ty, name, DefKind::Fn)];
        tiers.push(self.trait_items(ty, name, DefKind::Fn));
        for found in tiers {
            match found.as_slice() {
                [] => continue,
                [def] => return Ok((*def, Some(ty))),
                _ => {
                    let (name, ty) = (self.db.name(name).to_string(), self.show(ty));
                    return Err(self.reject(field, SemaErrorKind::AmbiguousMethod { name, ty }));
                }
            }
        }
        if let Some(&def) = self.res.method_fns.get(&field)
            && self.first_param_accepts(def, ty)
        {
            return Ok((def, None));
        }
        let (name, ty) = (self.db.name(name).to_string(), self.show(ty));
        Err(self.reject(field, SemaErrorKind::NoMethod { name, ty }))
    }

    /// `cast_mut` in place of `any`'s `cast` when the receiver reaches the
    /// trait object through a `&mut`, so the result is a `?&mut T`; `def`
    /// otherwise.
    fn mutable_cast(&mut self, def: DefId, receiver: TyId, lookup: TyId) -> DefId {
        let data = self.db.def(def);
        let Some(parent) = data.parent else { return def };
        let is_cast = data.name.is_some_and(|name| self.db.name(name) == "cast");
        if !matches!(self.kind(lookup), TyKind::Any(_)) || !is_cast || (self.db.def(parent).kind != DefKind::Impl) {
            return def;
        }
        // The innermost reference is the one to the trait object itself.
        let mut ty = self.shallow(receiver);
        let mut mutable = false;
        while let TyKind::Ref { mutable: m, to } = self.kind(ty) {
            mutable = m;
            ty = self.shallow(to);
        }
        let Some(name) = self.db.interner.get("cast_mut").filter(|_| mutable) else { return def };
        items::child_named(self.db, parent, name, DefKind::Fn).unwrap_or(def)
    }

    /// The receiver of `x?.f()`, the value `chained` inside the optional,
    /// for a method whose first parameter is `first`, and whether the
    /// chain takes the value out while the method runs. An optional's
    /// value is a union payload and is never borrowed (spec 10.6):
    ///
    /// - A method that borrows its receiver `&` gets a copy, read without
    ///   moving the value; nothing runs when the copy goes, so this is never
    ///   seen.
    /// - A method that borrows it `&mut` gets the value taken out into a
    ///   local, as `@take` would, which the chain puts back afterwards
    ///   (`TExprKind::OptChain`). The optional must be a mutable place.
    /// - A method that takes its receiver by value, or a value that is
    ///   already a reference, gets it as it is.
    fn chained_receiver(&mut self, chained: TExprId, first: TyId) -> (TExprId, bool) {
        let receiver_ty = self.ty_of(chained);
        let (_, has) = self.strip_refs(receiver_ty);
        let (_, wants) = self.strip_refs(first);
        let borrowed = match self.kind(first) {
            TyKind::Ref { mutable, .. } if (has + 1) == wants => mutable,
            _ => return (chained, false),
        };
        if borrowed {
            return (chained, true);
        }
        let span = self.out[chained].span;
        let reference = self.intern(TyKind::Ref { mutable: false, to: receiver_ty });
        let borrow = self.node(TExprKind::Borrow { place: chained, mutable: false }, reference, span);
        let args = self.db.types.intern_list(&[Arg::Ty(receiver_ty)]);
        let callee = Callee::Intrinsic { which: Intrinsic::Read, def: None, args };
        let operands = self.list(&[borrow]);
        (
            self.node(TExprKind::Call { callee, args: operands }, receiver_ty, span),
            false,
        )
    }

    /// Passes the receiver node as the first argument, of type `first`:
    /// borrowed when the parameter takes one reference more than the
    /// receiver has, and otherwise dereferenced until both have as many
    /// references. `written` is the receiver as written, whose place
    /// decides whether it can be borrowed mutably.
    fn pass_receiver(&mut self, receiver: TExprId, written: TExprId, first: TyId) -> TExprId {
        let receiver_ty = self.ty_of(receiver);
        let wants_ref = match self.kind(first) {
            TyKind::Ref { mutable, .. } => Some(mutable),
            _ => None,
        };
        let (_, has) = self.strip_refs(receiver_ty);
        let (_, wants) = self.strip_refs(first);
        let passed = match wants_ref {
            Some(mutable) if (has + 1) == wants => {
                if mutable {
                    self.make_mutable(written);
                }
                // A shared borrow only reads, so it may borrow a union
                // payload's copy. A mutable one would change that copy and
                // not the union.
                let error = match mutable {
                    true => {
                        let found = self.place(written);
                        self.not_writable(found, "borrow `&mut`")
                    }
                    false => None,
                };
                if let Some(error) = error {
                    let span = self.out[written].span;
                    let _ = self.error(span, error);
                }
                let ty = self.intern(TyKind::Ref { mutable, to: receiver_ty });
                let span = self.out[receiver].span;
                self.node(TExprKind::Borrow { place: receiver, mutable }, ty, span)
            }
            _ if has > wants => self.derefs(receiver, has - wants),
            _ => receiver,
        };
        self.coerce_to(passed, first)
    }

    // ---------------------------------------------------------------------
    // Where functions and constants are found

    /// The items of kind `kind`, functions or constants, named `name` in
    /// the inherent impls of `ty`'s constructor.
    pub(super) fn inherent_items(&mut self, ty: TyId, name: Symbol, kind: DefKind) -> Vec<DefId> {
        let ty = self.resolved(ty);
        let Some(head) = impls::head_of(&mut self.db.types, ty) else { return Vec::new() };
        let table = self.db.impl_table();
        let mut found = Vec::new();
        for &impl_def in table.inherent(head) {
            if let Some(def) = items::child_named(self.db, impl_def, name, kind)
                && self.item_visible(def)
            {
                found.push(def);
            }
        }
        found
    }

    /// The items of kind `kind`, methods or constants, named `name` of
    /// traits in scope that `ty` implements or may yet implement.
    pub(super) fn trait_items(&mut self, ty: TyId, name: Symbol, kind: DefKind) -> Vec<DefId> {
        let ty = self.resolved(ty);
        let mut found = Vec::new();
        for trait_def in self.traits_in_scope(ty) {
            let Some(item) = items::child_named(self.db, trait_def, name, kind) else { continue };
            let args = self.fresh_args(trait_def);
            let args = self.db.types.intern_list(&args);
            // A trait object has the items of every trait it lists or
            // requires; whether a method can be called through the vtable
            // is checked at the call.
            let answer = match self.kind(ty) {
                TyKind::Any(listed) => traits::listed(self.db, listed, trait_def, args, ty),
                _ => traits::solve(self.db, trait_def, args, ty),
            };
            if answer != Answer::No {
                found.push(item);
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
                    // Collection gives every item the scope of a module it
                    // collects into its package's modules, and the map has
                    // every one of those modules, its cycle fallback too.
                    let map = self.db.def_map(data.package);
                    match map.modules.get(&module) {
                        Some(names) => candidates.extend(names.names.values().map(|b| b.def)),
                        None => {
                            let _ = self.internal(data.name_span, "a body's module is not in its package");
                        }
                    }
                    break;
                }
            }
        }
        // The prelude: the root of `core`, all of it inside `core`.
        let core = self.db.core_package();
        let root = self.db.package_items(core).root;
        let map = self.db.def_map(core);
        let inside = data.package == core;
        match map.modules.get(&root) {
            Some(names) => candidates.extend(
                names
                    .names
                    .values()
                    .filter(|b| inside || (b.vis == Visibility::Pub))
                    .map(|b| b.def),
            ),
            None => {
                let _ = self.internal(data.name_span, "the root of `core` is not among its modules");
            }
        }
        let bounds = match self.kind(ty) {
            TyKind::Param(param) => items::param_bounds(self.db, param),
            TyKind::Any(traits) => traits,
            _ => List::EMPTY,
        };
        candidates.extend(traits::elaborate(self.db, bounds, ty).iter().map(|b| b.def));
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
        // A comptime first parameter accepts no receiver (spec 9.8.2).
        if self.comptime_first(def) {
            return false;
        }
        let sig = self.db.fn_sig(def);
        let Some(&first) = sig.params.first() else { return false };
        let mut param = first;
        while let TyKind::Ref { to, .. } = self.db.types.kind(param) {
            param = to;
        }
        if let TyKind::Param(GenericId { owner, .. }) = self.db.types.kind(param)
            && owner == def
        {
            return true;
        }
        let ty = self.resolved(ty);
        match (
            impls::head_of(&mut self.db.types, param),
            impls::head_of(&mut self.db.types, ty),
        ) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self.could_unify(param, ty),
            _ => false,
        }
    }

    /// Whether the first parameter `def` declares is a comptime one.
    fn comptime_first(&mut self, def: DefId) -> bool {
        items::comptime_positions(self.db, def)
            .iter()
            .any(|&(position, _)| position == 0)
    }

    /// Whether a function in an impl is visible from this body.
    fn item_visible(&mut self, def: DefId) -> bool {
        let data = self.db.def(def).clone();
        let here = self.db.def(self.owner).module;
        crate::resolve::visible(self.db, data.vis, data.module, here)
    }
}
