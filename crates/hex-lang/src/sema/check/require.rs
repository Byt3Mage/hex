//! Trait requirements: a type must implement a trait, as a generic
//! function's bounds or an operator ask. A requirement is decided as soon
//! as inference knows enough; until then it waits, and the waiting ones are
//! decided again as inference learns more, and finally after literals take
//! their default types.

use super::{Checker, Obligation, finish::Unknowns};
use crate::sema::{
    display,
    errors::SemaErrorKind,
    objects,
    traits::{self, Answer},
    ty::{Arg, Fold, List, PolyId, TraitRef, TyId, TyKind, Types, fold_trait_ref},
};
use crate::syntax::span::Span;
use crate::{diagnostics::Reported, resolve::DefId};

impl Checker<'_> {
    /// Requires `ty` to implement `bound`, now if inference knows enough,
    /// or at the end of the body otherwise.
    pub(super) fn require(&mut self, bound: TraitRef, ty: TyId, span: Span) {
        self.require_for(bound, ty, span, None);
    }

    /// `require`, for the `Self` of a call of the trait method `method`
    /// when one is given.
    pub(super) fn require_for(&mut self, bound: TraitRef, ty: TyId, span: Span, method: Option<DefId>) {
        let obligation = Obligation { bound, ty, span, method };
        if !self.decide(&obligation, false) {
            self.pending.push(obligation);
        }
    }

    /// Tries to decide one requirement, reporting a failure. Returns false
    /// when it must wait; with `last_chance`, it is reported as needing an
    /// annotation instead.
    pub(super) fn decide(&mut self, obligation: &Obligation, last_chance: bool) -> bool {
        let ty = self.resolved(obligation.ty);
        let args = self.resolve_args(obligation.bound.args);
        // A method called on a trait object: the trait must be listed, and
        // the method must be in the vtable.
        let answer = match (obligation.method, self.db.types.kind(ty)) {
            (Some(method), TyKind::Any(listed)) => {
                let answer = traits::listed(self.db, listed, obligation.bound.def, args, ty);
                if let (Answer::Yes(_), Err(why)) = (&answer, objects::dynamic(self.db, method)) {
                    let method = display::def_name(self.db, method);
                    let _ = self.error(
                        obligation.span,
                        SemaErrorKind::NotDynamic { method, reason: why.reason() },
                    );
                    return true;
                }
                answer
            }
            _ => traits::solve(self.db, obligation.bound.def, args, ty),
        };
        match answer {
            Answer::Yes(found) => {
                let mut fits = true;
                for i in 0..args.len().min(found.trait_args.len()) {
                    let (want, have) = (self.db.types.at(args, i), self.db.types.at(found.trait_args, i));
                    fits &= match (want, have) {
                        (Arg::Ty(want), Arg::Ty(have)) => self.infer.unify(&mut self.db.types, want, have).is_ok(),
                        (Arg::Value(want), Arg::Value(have)) => {
                            self.infer.unify_values(&mut self.db.types, want, have).is_ok()
                        }
                        _ => false,
                    };
                }
                for i in 0..obligation.bound.assoc.len() {
                    let (item, want) = self.db.types.at(obligation.bound.assoc, i);
                    let have = match traits::assoc_of(self.db, ty, args, item) {
                        Some(have) => have,
                        // Without an impl to look in, as for a generic
                        // parameter, the associated type stays abstract:
                        // `T::Output`.
                        None if !self.has_vars(ty) => {
                            let of = ty;
                            self.intern(TyKind::Assoc { of, args, item })
                        }
                        None if !last_chance => return false,
                        None => {
                            fits = false;
                            continue;
                        }
                    };
                    // An associated type the impl gives in terms of another,
                    // as `struct { int, I::Item }`, of a type still being
                    // inferred, becomes a variable that type's impl fixes.
                    let have = self.normalize(have, obligation.span);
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
                    let _ = self.error(obligation.span, SemaErrorKind::TypeAnnotationsNeeded);
                }
                true
            }
            Answer::Unknown => {
                // The one impl that fits may already fix the associated
                // types, so what depends on them can be checked meanwhile.
                for i in 0..obligation.bound.assoc.len() {
                    let (item, want) = self.db.types.at(obligation.bound.assoc, i);
                    // Fixed once is enough: normalizing again would add a
                    // requirement each time this one is tried.
                    if !self.unknown(want) {
                        continue;
                    }
                    if let Some(have) = traits::assoc_of_sole_impl(self.db, ty, args, item) {
                        let have = self.normalize(have, obligation.span);
                        let _ = self.infer.unify(&mut self.db.types, want, have);
                    }
                }
                false
            }
        }
    }

    /// Reports a requirement that does not hold. Its associated types,
    /// such as an operator's result, become the error type, so nothing
    /// that depends on them is reported again.
    pub(super) fn unsatisfied(&mut self, obligation: &Obligation) {
        let reported = match self.erroneous(obligation.ty) {
            Some(reported) => reported,
            None => self.report_unsatisfied(obligation),
        };
        let error = self.error_ty(reported);
        for i in 0..obligation.bound.assoc.len() {
            let (_, want) = self.db.types.at(obligation.bound.assoc, i);
            let _ = self.infer.unify(&mut self.db.types, want, error);
        }
    }

    /// Reports `obligation`, a requirement that does not hold on a type
    /// with no error in it.
    fn report_unsatisfied(&mut self, obligation: &Obligation) -> Reported {
        let ty = self.show(obligation.ty);
        // The associated types are what the requirement was asked to find,
        // not part of what failed.
        let bound = TraitRef { assoc: List::EMPTY, ..obligation.bound };
        let resolved = fold_trait_ref(bound, &mut ResolveFold { checker: self });
        let object = self.resolved(obligation.ty);
        let why = match self.db.types.kind(object) {
            TyKind::Any(listed) => match traits::listed(self.db, listed, resolved.def, resolved.args, object) {
                Answer::Yes(_) => objects::gap(self.db, listed, resolved, object).map(|gap| self.gap_text(gap)),
                _ => None,
            },
            _ => None,
        };
        let bound = display::show_trait(self.db, resolved);
        match why {
            Some(why) => self.error(obligation.span, SemaErrorKind::ObjectIncomplete { ty, bound, why }),
            None => self.error(obligation.span, SemaErrorKind::Unsatisfied { ty, bound }),
        }
    }

    /// Why a trait object lacks a trait, for a message.
    fn gap_text(&mut self, gap: objects::Gap) -> String {
        match gap {
            objects::Gap::Method(method, why) => {
                let name = display::def_name(self.db, method);
                format!("`{name}` cannot be called through it, because {}", why.reason())
            }
            objects::Gap::Const(item) => {
                let name = display::def_name(self.db, item);
                format!("it does not fix the associated const `{name}`")
            }
        }
    }

    /// Whether `ty`, resolved, still holds an inference variable.
    pub(super) fn has_vars(&mut self, ty: TyId) -> bool {
        let ty = self.resolved(ty);
        let mut search = Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            stand_in: None,
            found: false,
            failed: None,
        };
        search.fold_ty(ty);
        search.found
    }

    pub(super) fn resolve_arg(&mut self, arg: Arg) -> Arg {
        match arg {
            Arg::Ty(ty) => Arg::Ty(self.resolved(ty)),
            Arg::Value(value) => Arg::Value(self.infer.resolve_value(&mut self.db.types, value)),
        }
    }

    /// `args` with every bound inference variable replaced.
    pub(super) fn resolve_args(&mut self, args: List<Arg>) -> List<Arg> {
        let mark = self.db.types.begin();
        for i in 0..args.len() {
            let arg = self.db.types.at(args, i);
            let arg = self.resolve_arg(arg);
            self.db.types.push(arg);
        }
        self.db.types.finish(mark)
    }

    /// Decides every waiting requirement that can now be decided, as often
    /// as deciding one teaches inference something new.
    /// Values in types that wait on inference are decided alongside, since
    /// each can teach the other.
    pub(super) fn settle(&mut self, last_chance: bool) {
        loop {
            let waiting = std::mem::take(&mut self.pending);
            let waiting_values = std::mem::take(&mut self.pending_values);
            let before = waiting.len() + waiting_values.len();
            for obligation in waiting {
                if !self.decide(&obligation, last_chance) {
                    self.pending.push(obligation);
                }
            }
            for obligation in waiting_values {
                if !self.decide_value(&obligation, last_chance) {
                    self.pending_values.push(obligation);
                }
            }
            let after = self.pending.len() + self.pending_values.len();
            if (after == 0) || (after == before) {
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
    fn types(&mut self) -> &mut Types {
        &mut self.checker.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        self.checker.resolved(ty)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        self.checker.infer.resolve_value(&mut self.checker.db.types, value)
    }
}
