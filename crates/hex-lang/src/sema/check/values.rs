//! Values in types computed from types still being inferred: the
//! `@sizeof(T)` in the return type `[u8; @sizeof(T)]` of a generic
//! function, at a call whose `T` is not known yet.
//!
//! Instantiating the signature puts an inference variable in for `T`, so
//! the value is a comptime term whose arguments hold that variable
//! (`poly::ComptimeTerm::vars`). It cannot be computed, and its form names
//! the variable, so it would compare unequal to the value it stands for.
//! `defer_value` puts a fresh value variable in its place, which unifies
//! like any other, and keeps a `ValueObligation` that ties the two.
//! `decide_value` computes the value once the arguments are known: a
//! number for concrete arguments, or the term written with the body's own
//! parameters, and unifies the variable with it.

use super::Checker;
use crate::{
    mir::instance::ComptimeExpr,
    sema::{
        display,
        errors::SemaErrorKind,
        poly::{Atom, Poly, Unmapped},
        subst,
        ty::{Arg, Fold, List, PolyId, TyId, Types, fold_kind},
    },
    syntax::span::Span,
};

/// A value variable standing for `value`, a value whose comptime terms
/// have arguments that hold inference variables, waiting until they are
/// known.
#[derive(Clone, Copy, Debug)]
pub(super) struct ValueObligation {
    var: PolyId,
    value: PolyId,
    span: Span,
    /// The innermost type that holds `var`, for a message.
    holder: Option<TyId>,
}

/// What became of one comptime term while deciding a value.
enum Settled {
    /// Its arguments are known, and this is what it is.
    Known(Poly),
    /// An argument still holds an inference variable.
    Waiting,
    /// Computing it failed, and the failure is reported.
    Failed,
}

impl Checker<'_> {
    /// `value`, or a value variable standing for it when it holds comptime
    /// terms whose arguments hold inference variables (see the module).
    pub(super) fn defer_value(&mut self, value: PolyId, span: Span) -> PolyId {
        if !self.db.types.poly(value).has_var_terms() {
            return value;
        }
        let var = self.infer.fresh_value(&mut self.db.types);
        let obligation = ValueObligation { var, value, span, holder: None };
        if !self.decide_value(&obligation, false) {
            self.pending_values.push(obligation);
        }
        var
    }

    /// `ty`, resolved, with every comptime term whose arguments inference
    /// now knows computed: what the end of the body makes of values that
    /// never waited, as in a type no call instantiated. A term that fails
    /// is reported and left as it is.
    pub(super) fn settle_values(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_vars(ty) {
            return ty;
        }
        let mut fold = SettleValues { checker: self };
        fold.fold_ty(ty)
    }

    /// Notes `holder` as the type holding the variables of the waiting
    /// values from `first` on that have no holder yet: the types are
    /// rebuilt from the inside out, so each is held by the innermost.
    pub(super) fn values_held_by(&mut self, first: usize, holder: TyId) {
        for obligation in &mut self.pending_values[first..] {
            obligation.holder.get_or_insert(holder);
        }
    }

    /// Computes the value `obligation` waits on and unifies its variable
    /// with it. Returns false when it must wait; with `last_chance`, it is
    /// reported as needing an annotation instead.
    pub(super) fn decide_value(&mut self, obligation: &ValueObligation, last_chance: bool) -> bool {
        let value = self.db.types.poly(obligation.value).clone();
        let mut waiting = false;
        let settled = value.map_atoms(&mut |atom| {
            let Atom::Comptime(term) = atom else { return Ok(None) };
            if !term.vars {
                return Ok(None);
            }
            match self.settle_term(term.key, term.args) {
                Settled::Known(known) => Ok(Some(known)),
                Settled::Waiting => {
                    waiting = true;
                    Ok(None)
                }
                // Reported.
                Settled::Failed => Err(()),
            }
        });
        let settled = match settled {
            Err(Unmapped::Atom) => return true,
            // Left unbound, the variable is reported as unknown when the
            // body is finished.
            _ if waiting => return last_chance,
            Ok(settled) => settled,
            Err(Unmapped::Op { term, lhs, rhs }) => {
                let _ = match subst::value_failed(self.db, &term, &lhs, &rhs) {
                    Some(diagnostic) => self.report(diagnostic),
                    None => self.error(obligation.span, SemaErrorKind::ValueOverflow),
                };
                return true;
            }
            Err(Unmapped::Overflow) => {
                let _ = self.error(obligation.span, SemaErrorKind::ValueOverflow);
                return true;
            }
        };
        let settled = self.db.types.intern_poly(settled);
        if self
            .infer
            .unify_values(&mut self.db.types, obligation.var, settled)
            .is_err()
        {
            self.value_mismatch(obligation, settled);
        }
        true
    }

    /// Reports that the variable of `obligation`, already fixed by
    /// inference, is not the value `settled` it stands for: as the types
    /// that hold them when the holder is known, and otherwise as values.
    fn value_mismatch(&mut self, obligation: &ValueObligation, settled: PolyId) {
        let (expected, found) = match obligation.holder {
            Some(holder) => {
                let mut replace = Replace {
                    types: &mut self.db.types,
                    from: obligation.var,
                    to: settled,
                };
                let found = replace.fold_ty(holder);
                (self.show(holder), self.show(found))
            }
            None => {
                let bound = self.infer.resolve_value(&mut self.db.types, obligation.var);
                let (bound, settled) = (self.db.types.poly(bound).clone(), self.db.types.poly(settled).clone());
                (
                    display::show_poly(self.db, &bound),
                    display::show_poly(self.db, &settled),
                )
            }
        };
        let _ = self.error(obligation.span, SemaErrorKind::Mismatch { expected, found });
    }

    /// One comptime term of a waiting value, with what inference knows of
    /// its arguments put in.
    fn settle_term(&mut self, key: ComptimeExpr, args: List<Arg>) -> Settled {
        let args = self.resolve_args(args);
        if self
            .db
            .types
            .list(args)
            .iter()
            .any(|&arg| self.db.types.arg_has_vars(arg))
        {
            return Settled::Waiting;
        }
        match subst::comptime_value(self.db, key, args) {
            Ok(known) => Settled::Known(known),
            Err(failure) => {
                // `None` is a failure already reported where it happened.
                if let Some(diagnostic) = failure {
                    let _ = self.report(diagnostic);
                }
                Settled::Failed
            }
        }
    }
}

/// The fold that puts the value `to` in for the value `from`.
struct Replace<'a> {
    types: &'a mut Types,
    from: PolyId,
    to: PolyId,
}

impl Fold for Replace<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let folded = fold_kind(self.types.kind(ty), self);
        self.types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        if value == self.from { self.to } else { value }
    }
}

/// The fold behind `Checker::settle_values`.
struct SettleValues<'c, 'db> {
    checker: &'c mut Checker<'db>,
}

impl Fold for SettleValues<'_, '_> {
    fn types(&mut self) -> &mut Types {
        &mut self.checker.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.checker.db.types.has_vars(ty) {
            return ty;
        }
        let folded = fold_kind(self.checker.db.types.kind(ty), self);
        self.checker.db.types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        let poly = self.checker.db.types.poly(value).clone();
        if !poly.has_var_terms() {
            return value;
        }
        let settled = poly.map_atoms(&mut |atom| match atom {
            Atom::Comptime(term) if term.vars => match self.checker.settle_term(term.key, term.args) {
                Settled::Known(known) => Ok(Some(known)),
                // A failure is reported; the term is left as it is.
                Settled::Waiting | Settled::Failed => Ok(None),
            },
            _ => Ok(None),
        });
        match settled {
            Ok(settled) => self.checker.db.types.intern_poly(settled),
            Err(failure) => {
                if let Unmapped::Op { term, lhs, rhs } = failure
                    && let Some(diagnostic) = subst::value_failed(self.checker.db, &term, &lhs, &rhs)
                {
                    let _ = self.checker.report(diagnostic);
                }
                value
            }
        }
    }
}
