//! Associated items read through a type: constants as `T::N`, `S::N` and
//! `Self::N`, and any trait item through a qualified path,
//! `(S as Trait(args))::item`.
//!
//! A constant is looked for as a function is: in the inherent impls of the
//! type first, then in the traits in scope that the type implements. An
//! inherent impl's constant is that impl's, with the impl's arguments
//! found by matching its `Self` with the type. A trait's constant is
//! chosen once the type is known, from the impl or the trait's default, so
//! its node records the trait's constant, the type and the trait's
//! arguments, as a trait method call does (`mir::resolve::trait_const`).
//!
//! A qualified path names the trait, and its arguments, so it reads the
//! item from that trait alone: it picks between two traits that declare
//! one name, and between impls of one trait with different arguments.
//!
//! An associated type, `const Output: type`, is a type: it reads as the
//! type the same path names (`sema::assoc_ty`), which only code that runs
//! at compile time can hold, as in `where T::Output == T`.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        items,
        subst::Subst,
        thir::{Callee, ConstRef, TExprId, TExprKind},
        ty::{Arg, GenericId, List, TraitRef, TyId},
    },
    syntax::{
        ast::{ExprId, Ident},
        span::Span,
    },
};

impl Checker<'_> {
    /// The constant `name` of the type `ty` as the value of `expr`, or
    /// `None` when `ty` has no constant of that name.
    pub(super) fn assoc_const(&mut self, expr: ExprId, ty: TyId, name: Ident) -> Option<TExprId> {
        let found = match self.inherent_items(ty, name.name, DefKind::Const).as_slice() {
            [] => self.trait_items(ty, name.name, DefKind::Const),
            inherent => inherent.to_vec(),
        };
        let def = match found.as_slice() {
            [] => return None,
            [def] => *def,
            _ => {
                let (name, ty) = (self.db.name(name.name).to_string(), self.show(ty));
                return Some(self.fail(expr, SemaErrorKind::AmbiguousConst { name, ty }));
            }
        };
        if items::is_assoc_type(self.db, def) {
            return Some(self.type_as_value(expr));
        }
        let parent = self.db.container(def);
        if self.db.def(parent).kind == DefKind::Trait {
            let args = self.fresh_args(parent);
            let args = self.db.types.intern_list(&args);
            return Some(self.trait_const(expr, def, ty, args));
        }
        Some(self.impl_const(expr, def, ty))
    }

    /// The constant `def` of an inherent impl, read through `ty`, as the
    /// value of `expr`: the impl's arguments are found by matching its
    /// `Self` with `ty`.
    pub(super) fn impl_const(&mut self, expr: ExprId, def: DefId, ty: TyId) -> TExprId {
        let parent = self.db.container(def);
        let args = self.fresh_args(parent);
        let args = self.db.types.intern_list(&args);
        let span = self.span(expr);
        let subst = self.parent_subst(parent, args);
        let impl_ty = self.db.impl_header(parent).self_ty;
        let impl_ty = subst.ty(self.db, impl_ty);
        self.unify(span, impl_ty, ty);
        self.require_bounds(parent, &subst, span);
        self.const_node(expr, ConstRef::Item { def, args }, &subst)
    }

    /// `(of as Trait(args))::name` used as a value, where `of` and the trait
    /// are the parts of the qualified head: the trait's function or
    /// constant `name` for that type, or its associated type at compile
    /// time.
    pub(super) fn qualified_value(
        &mut self,
        expr: ExprId,
        of: ExprId,
        trait_expr: ExprId,
        name: Ident,
        explicit: &[ExprId],
    ) -> TExprId {
        let span = self.span(expr);
        let of = self.named_type(of);
        let bound = match self.lower_trait(trait_expr) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if let Some(reported) = self.db.types.as_error(of) {
            return self.error_node(span, reported);
        }
        if let Some(def) = items::child_named(self.db, bound.def, name.name, DefKind::Fn) {
            let node = self.item_value(expr, def, Some(of), explicit);
            if let TExprKind::Fn(Callee::Trait { trait_args, .. }) = self.out[node].kind {
                self.unify_args(span, trait_args, bound.args);
            }
            return node;
        }
        match items::child_named(self.db, bound.def, name.name, DefKind::Const) {
            Some(def) if items::is_assoc_type(self.db, def) => self.type_as_value(expr),
            Some(def) => self.trait_const(expr, def, of, bound.args),
            None => {
                let (name, on) = (self.db.name(name.name).to_string(), self.text(trait_expr));
                self.fail(expr, SemaErrorKind::NoAssocItem { name, on })
            }
        }
    }

    /// The constant `def` of a trait with arguments `args`, for `ty`, which
    /// must implement it.
    fn trait_const(&mut self, expr: ExprId, def: DefId, ty: TyId, args: List<Arg>) -> TExprId {
        let span = self.span(expr);
        let parent = self.db.container(def);
        let mut subst = self.parent_subst(parent, args);
        // The trait's constant is written in terms of its `Self`.
        subst.insert(GenericId { owner: parent, index: GenericId::SELF }, Arg::Ty(ty));
        let bound = TraitRef { def: parent, args, assoc: List::EMPTY };
        self.require(bound, ty, span);
        self.const_node(
            expr,
            ConstRef::Trait { item: def, self_ty: ty, trait_args: args },
            &subst,
        )
    }

    /// `C(args)` as the value of `expr`, where `callee` names `def`, a
    /// constant with parameters (spec 7.6). The arguments are written as a
    /// type's are, and must satisfy the parameters' bounds. A constant
    /// whose value is a type is a value only at compile time.
    pub(super) fn const_application(&mut self, expr: ExprId, callee: ExprId, def: DefId, args: &[ExprId]) -> TExprId {
        if let Some(reported) = self.refuse_spreads(args) {
            let span = self.span(expr);
            return self.error_node(span, reported);
        }
        let expected = self.db.generics(def).params.len();
        if args.len() != expected {
            let name = self.text(callee);
            let found = args.len();
            return self.fail(expr, SemaErrorKind::WrongArgCount { name, expected, found });
        }
        let fresh = self.fresh_args(def);
        for (&arg, &written) in fresh.iter().zip(args) {
            self.bind_explicit(arg, written);
        }
        let args = self.db.types.intern_list(&fresh);
        let subst = Subst::of_params(&self.db.types, def, args);
        let span = self.span(expr);
        self.require_bounds(def, &subst, span);
        if let Some(ty) = self.db.const_type(def)
            && !self.comptime
            && self.is_type(ty)
        {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        self.const_node(expr, ConstRef::Item { def, args }, &subst)
    }

    /// The node reading `constant`, whose type is the constant's own with
    /// `subst` applied.
    fn const_node(&mut self, expr: ExprId, constant: ConstRef, subst: &Subst) -> TExprId {
        let def = match constant {
            ConstRef::Item { def, .. } => def,
            ConstRef::Trait { item, .. } => item,
        };
        let Some(ty) = self.db.const_type(def) else {
            let name = self.text(expr);
            return self.fail(expr, SemaErrorKind::CyclicConstant { name });
        };
        let ty = subst.ty(self.db, ty);
        self.node_at(expr, TExprKind::AssocConst(constant), ty)
    }

    /// The substitution giving the impl or trait `parent`'s parameters
    /// `args`.
    fn parent_subst(&mut self, parent: DefId, args: List<Arg>) -> Subst {
        let mut subst = Subst::new();
        for (index, &arg) in self.db.types.list(args).iter().enumerate() {
            subst.insert(GenericId { owner: parent, index: index as u32 }, arg);
        }
        subst
    }

    /// Unifies two lists of generic arguments of one trait, pairwise.
    fn unify_args(&mut self, span: Span, found: List<Arg>, wanted: List<Arg>) {
        for i in 0..found.len().min(wanted.len()) {
            match (self.db.types.at(found, i), self.db.types.at(wanted, i)) {
                (Arg::Ty(found), Arg::Ty(wanted)) => {
                    self.unify(span, wanted, found);
                }
                (Arg::Value(found), Arg::Value(wanted)) => {
                    let _ = self.infer.unify_values(&mut self.db.types, found, wanted);
                }
                _ => {}
            }
        }
    }
}
