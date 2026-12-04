//! Control flow: `if`, `match`, `while`, `for`, `loop`, `break`,
//! `continue`, `return`, `try`, and `catch`.
//!
//! Branches agree on one type: the context's, when it expects one, or else
//! the first branch's that finishes. A branch whose type is `never`, such
//! as one that returns, fits any type.

use super::{Checker, IrrefutableUse, MatchUse};
use crate::{
    resolve::DefKind,
    sema::{
        errors::SemaErrorKind,
        items,
        tables::intrinsics::Intrinsic,
        thir::Iteration,
        ty::{Arg, Prim, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Branches

    /// The condition of `if` or `while`: a `bool`, or `let pattern = value`,
    /// which binds when the pattern matches.
    fn condition(&mut self, cond: Cond) {
        match cond {
            Cond::Expr(expr) => {
                let bool_ty = self.prim(Prim::Bool);
                self.check_expr(expr, bool_ty);
            }
            Cond::Let { mutable, pat, value } => {
                let ty = self.expr(value, None);
                if mutable {
                    self.mark_mutable(pat);
                }
                self.pattern(pat, ty);
            }
        }
    }

    pub(super) fn if_expr(&mut self, cond: Cond, then: &Block, otherwise: Option<ExprId>, hint: Option<TyId>) -> TyId {
        self.condition(cond);
        match (otherwise, hint) {
            (None, _) => {
                // Without `else`, the `then` branch gives nothing.
                let void = self.prim(Prim::Void);
                self.block(then, Some(void));
                void
            }
            (Some(otherwise), Some(expected)) => {
                self.block(then, Some(expected));
                self.check_expr(otherwise, expected);
                expected
            }
            (Some(otherwise), None) => {
                let then_ty = self.block(then, None);
                if self.kind(then_ty) == TyKind::Prim(Prim::Never) {
                    return self.expr(otherwise, None);
                }
                self.check_expr(otherwise, then_ty);
                then_ty
            }
        }
    }

    pub(super) fn match_expr(
        &mut self,
        expr: ExprId,
        scrutinee: ExprId,
        arms: &[MatchArm],
        hint: Option<TyId>,
    ) -> TyId {
        let ty = self.expr(scrutinee, None);
        let mut result = hint;
        let bool_ty = self.prim(Prim::Bool);
        for arm in arms {
            self.pattern(arm.pat, ty);
            if let Some(guard) = arm.guard {
                self.check_expr(guard, bool_ty);
            }
            match result {
                Some(result) => self.check_expr(arm.body, result),
                None => {
                    let body = self.expr(arm.body, None);
                    if self.kind(body) != TyKind::Prim(Prim::Never) {
                        result = Some(body);
                    }
                }
            }
        }
        let arms = arms.iter().map(|arm| (arm.pat, arm.guard.is_some())).collect();
        self.matches
            .push(MatchUse { frame: self.frame, expr, scrutinee: ty, arms });
        result.unwrap_or_else(|| self.prim(Prim::Never))
    }

    // ---------------------------------------------------------------------
    // Loops

    pub(super) fn while_loop(&mut self, expr: ExprId, cond: Cond, body: &Block) -> TyId {
        self.breaks.insert(expr, None);
        self.condition(cond);
        let void = self.prim(Prim::Void);
        self.block(body, Some(void));
        void
    }

    pub(super) fn for_loop(&mut self, expr: ExprId, pat: PatId, iter: ExprId, body: &Block) -> TyId {
        self.breaks.insert(expr, None);
        let iter_ty = self.expr(iter, None);
        let elem = match self.iteration(iter, iter_ty) {
            Some((elem, iteration)) => {
                self.t().loops.insert(expr, iteration);
                elem
            }
            None => TyId::ERROR,
        };
        self.pattern(pat, elem);
        self.irrefutable
            .push(IrrefutableUse { frame: self.frame, pat, ty: elem });
        let void = self.prim(Prim::Void);
        self.block(body, Some(void));
        void
    }

    /// What `for` iterates over in a value of type `ty`, and the type of
    /// each element. Only built-in iterables are allowed: ranges of
    /// integers or `char`, arrays by value, and references to arrays,
    /// slices and `Vec(T)`.
    fn iteration(&mut self, iter: ExprId, ty: TyId) -> Option<(TyId, Iteration)> {
        let ranges = ["Range", "RangeInclusive", "RangeFrom"].map(|name| self.core(name));
        match self.kind(ty) {
            TyKind::Named { def, args } if ranges.contains(&def) => {
                let [Arg::Ty(elem)] = args[..] else { return None };
                let steps = match self.kind(elem) {
                    TyKind::Prim(prim) => prim.is_int() || (prim == Prim::Char),
                    TyKind::Var(_, VarKind::Int) => true,
                    _ => false,
                };
                if steps {
                    return Some((elem, Iteration::Range));
                }
            }
            TyKind::Array(elem, _) => return Some((elem, Iteration::Array)),
            TyKind::Ref { mutable, to } => {
                let elem = match self.kind(to) {
                    TyKind::Array(elem, _) | TyKind::Slice(elem) => Some(elem),
                    TyKind::Named { def, args } if self.db.adt(def).attrs.intrinsic == Some(Intrinsic::Vec) => {
                        match args[..] {
                            [Arg::Ty(elem)] => Some(elem),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(elem) = elem {
                    let elem = self.intern(TyKind::Ref { mutable, to: elem });
                    return Some((elem, Iteration::Elements { mutable }));
                }
            }
            TyKind::Error => return None,
            TyKind::Var(_, VarKind::Any) => {
                self.fail(iter, SemaErrorKind::TypeAnnotationsNeeded);
                return None;
            }
            _ => {}
        }
        let ty = self.show(ty);
        self.fail(iter, SemaErrorKind::NotIterable { ty });
        None
    }

    /// `loop { ... }`: the type of its `break` values, or `never` when
    /// nothing breaks out of it.
    pub(super) fn loop_expr(&mut self, expr: ExprId, body: &Block, hint: Option<TyId>) -> TyId {
        let break_ty = match hint {
            Some(hint) => hint,
            None => self.fresh(),
        };
        self.breaks.insert(expr, Some(break_ty));
        let void = self.prim(Prim::Void);
        self.block(body, Some(void));
        match self.broken.contains(&expr) {
            true => break_ty,
            false => self.prim(Prim::Never),
        }
    }

    // ---------------------------------------------------------------------
    // Jumps

    pub(super) fn break_expr(&mut self, expr: ExprId, value: Option<ExprId>) -> TyId {
        let target = self.res.labels.get(&expr).copied();
        let never = self.prim(Prim::Never);
        let Some(target) = target else {
            // A `break` outside a loop was reported by name resolution.
            if let Some(value) = value {
                self.expr(value, None);
            }
            return never;
        };
        match (self.breaks.get(&target).copied().flatten(), value) {
            (Some(break_ty), Some(value)) => {
                self.broken.insert(target);
                self.check_expr(value, break_ty);
            }
            (Some(break_ty), None) => {
                self.broken.insert(target);
                let void = self.prim(Prim::Void);
                let span = self.span(expr);
                self.unify(span, break_ty, void);
            }
            (None, Some(value)) => {
                self.expr(value, None);
                self.fail(value, SemaErrorKind::BreakWithValue);
            }
            (None, None) => {}
        }
        never
    }

    pub(super) fn return_expr(&mut self, expr: ExprId, value: Option<ExprId>) -> TyId {
        let ret = self.ret;
        match value {
            Some(value) => self.check_expr(value, ret),
            None => {
                let void = self.prim(Prim::Void);
                let span = self.span(expr);
                self.unify(span, ret, void);
            }
        }
        self.prim(Prim::Never)
    }

    // ---------------------------------------------------------------------
    // `try` and `catch`

    /// The `Output` and `Residual` of the `Try` implementation of `ty`,
    /// required at `at`.
    fn try_parts(&mut self, at: ExprId, ty: TyId) -> (TyId, TyId) {
        let try_trait = self.core("Try");
        let output_name = self.db.interner.intern("Output");
        let residual_name = self.db.interner.intern("Residual");
        let output = items::child_named(self.db, try_trait, output_name, DefKind::Const).expect("Try declares Output");
        let residual =
            items::child_named(self.db, try_trait, residual_name, DefKind::Const).expect("Try declares Residual");
        let (output_ty, residual_ty) = (self.fresh(), self.fresh());
        let bound = TraitRef {
            def: try_trait,
            args: Box::new([]),
            assoc: Box::new([(output, output_ty), (residual, residual_ty)]),
        };
        let span = self.span(at);
        self.require(bound, ty, span);
        (output_ty, residual_ty)
    }

    /// `try e`: the value `e` carries on with, while its residual leaves the
    /// function, which must be able to return it.
    pub(super) fn try_expr(&mut self, expr: ExprId, operand: ExprId) -> TyId {
        let ty = self.expr(operand, None);
        if let TyKind::Var(_, VarKind::Any) = self.kind(ty) {
            return self.fail(operand, SemaErrorKind::TypeAnnotationsNeeded);
        }
        let (output, residual) = self.try_parts(operand, ty);
        let from_residual = self.core("FromResidual");
        let bound = TraitRef {
            def: from_residual,
            args: Box::new([Arg::Ty(residual)]),
            assoc: Box::new([]),
        };
        let span = self.span(expr);
        let ret = self.ret;
        self.require(bound, ret, span);
        output
    }

    /// `lhs catch |r| handler`: `lhs`'s value, or the handler's when `lhs`
    /// leaves with residual `r`.
    pub(super) fn catch(&mut self, lhs: ExprId, binding: Option<PatId>, handler: ExprId) -> TyId {
        let ty = self.expr(lhs, None);
        if let TyKind::Var(_, VarKind::Any) = self.kind(ty) {
            self.expr(handler, None);
            return self.fail(lhs, SemaErrorKind::TypeAnnotationsNeeded);
        }
        let (output, residual) = self.try_parts(lhs, ty);
        if let Some(binding) = binding {
            self.pattern(binding, residual);
            self.irrefutable
                .push(IrrefutableUse { frame: self.frame, pat: binding, ty: residual });
        }
        self.check_expr(handler, output);
        output
    }
}
