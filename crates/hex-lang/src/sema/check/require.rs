//! Trait requirements: a type must implement a trait, as a generic
//! function's bounds or an operator ask. A requirement is decided as soon
//! as inference knows enough; until then it waits, and the waiting ones are
//! decided again as inference learns more, and finally after literals take
//! their default types.

use super::{Checker, Obligation, finish::Unknowns};
use crate::sema::{
    display,
    errors::SemaErrorKind,
    poly::Poly,
    traits::{self, Answer},
    ty::{Arg, Fold, TraitRef, TyId, TyKind},
};
use crate::syntax::span::Span;

impl Checker<'_> {
    /// Requires `ty` to implement `bound`, now if inference knows enough,
    /// or at the end of the body otherwise.
    pub(super) fn require(&mut self, bound: TraitRef, ty: TyId, span: Span) {
        let obligation = Obligation { bound, ty, span };
        if !self.decide(&obligation, false) {
            self.pending.push(obligation);
        }
    }

    /// Tries to decide one requirement, reporting a failure. Returns false
    /// when it must wait; with `last_chance`, it is reported as needing an
    /// annotation instead.
    pub(super) fn decide(&mut self, obligation: &Obligation, last_chance: bool) -> bool {
        let ty = self.resolved(obligation.ty);
        let args: Box<[Arg]> = obligation.bound.args.iter().map(|arg| self.resolve_arg(arg)).collect();
        match traits::solve(self.db, obligation.bound.def, &args, ty) {
            Answer::Yes(found) => {
                let mut fits = true;
                for (want, have) in args.iter().zip(found.trait_args.iter()) {
                    fits &= match (want, have) {
                        (Arg::Ty(want), Arg::Ty(have)) => self.infer.unify(&mut self.db.types, *want, *have).is_ok(),
                        (Arg::Value(want), Arg::Value(have)) => self.infer.unify_values(want, have).is_ok(),
                        _ => false,
                    };
                }
                for &(item, want) in obligation.bound.assoc.iter() {
                    let have = match traits::assoc_of(self.db, ty, &args, item) {
                        Some(have) => have,
                        // Without an impl to look in, as for a generic
                        // parameter, the associated type stays abstract:
                        // `T::Output`.
                        None if !self.has_vars(ty) => {
                            let of = ty;
                            self.intern(TyKind::Assoc { of, args: args.clone(), item })
                        }
                        None if !last_chance => return false,
                        None => {
                            fits = false;
                            continue;
                        }
                    };
                    fits &= self.infer.unify(&mut self.db.types, want, have).is_ok();
                }
                if !fits {
                    self.unsatisfied(obligation);
                }
                true
            }
            Answer::No => {
                self.unsatisfied(obligation);
                true
            }
            Answer::Unknown if last_chance => {
                if !self.is_error(ty) {
                    self.error(obligation.span, SemaErrorKind::TypeAnnotationsNeeded);
                }
                true
            }
            Answer::Unknown => false,
        }
    }

    /// Reports a requirement that does not hold. Its associated types,
    /// such as an operator's result, become the error type, so nothing
    /// that depends on them is reported again.
    pub(super) fn unsatisfied(&mut self, obligation: &Obligation) {
        for &(_, want) in obligation.bound.assoc.iter() {
            let _ = self.infer.unify(&mut self.db.types, want, TyId::ERROR);
        }
        if self.is_error(obligation.ty) {
            return;
        }
        let ty = self.show(obligation.ty);
        // The associated types are what the requirement was asked to find,
        // not part of what failed.
        let bound = TraitRef { assoc: Box::new([]), ..obligation.bound.clone() };
        let resolved = bound.fold(&mut ResolveFold { checker: self });
        let bound = display::show_trait(self.db, &resolved);
        self.error(obligation.span, SemaErrorKind::Unsatisfied { ty, bound });
    }

    /// Whether `ty`, resolved, still holds an inference variable.
    pub(super) fn has_vars(&mut self, ty: TyId) -> bool {
        let ty = self.resolved(ty);
        let mut search = Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            found: false,
        };
        search.fold_ty(ty);
        search.found
    }

    pub(super) fn resolve_arg(&mut self, arg: &Arg) -> Arg {
        match arg {
            Arg::Ty(ty) => Arg::Ty(self.resolved(*ty)),
            Arg::Value(value) => Arg::Value(self.infer.resolve_value(value)),
        }
    }

    /// Decides every waiting requirement that can now be decided, as often
    /// as deciding one teaches inference something new.
    pub(super) fn settle(&mut self, last_chance: bool) {
        loop {
            let waiting = std::mem::take(&mut self.pending);
            let before = waiting.len();
            for obligation in waiting {
                if !self.decide(&obligation, last_chance) {
                    self.pending.push(obligation);
                }
            }
            if self.pending.is_empty() || (self.pending.len() == before) {
                return;
            }
        }
    }
}

/// The fold that resolves inference variables in a trait reference for a
/// message.
struct ResolveFold<'c, 'db> {
    checker: &'c mut Checker<'db>,
}

impl Fold for ResolveFold<'_, '_> {
    fn fold_ty(&mut self, ty: TyId) -> TyId {
        self.checker.resolved(ty)
    }

    fn fold_value(&mut self, value: &Poly) -> Poly {
        self.checker.infer.resolve_value(value)
    }
}
