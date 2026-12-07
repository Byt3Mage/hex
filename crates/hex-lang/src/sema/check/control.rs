//! Control flow: `if`, `match`, `while`, `for`, `loop`, `break`,
//! `continue`, `return`, `try`, and `catch`.
//!
//! Branches agree on one type: the context's, when it expects one, or else
//! the first branch's that finishes. A branch whose type is `never`, such
//! as one that returns, fits any type.
//!
//! Every loop becomes a `Loop` node, which runs its body and then its
//! `next` part until a `break`:
//!
//! - `while cond { body }` is `loop { if cond { body } else { break } }`.
//! - `for pat in iter { body }` is
//!   `{ var it = iterator; loop { if let pat! = next(&mut it) { body } else { break } } }`,
//!   where the iterator comes from `iter` as spec 9.11 says: `iter()` or
//!   `iter_mut()` on a reference, through `Deref` targets; the iterator
//!   itself; or `into_iter()`. A `&mut` to an iterator is advanced in
//!   place, so `next` gets that reference instead of `&mut it`.
//!
//! `continue` goes on with a loop's `next` part, or its start.

use super::{Checker, Decision, Jump, LoopTarget, place::MAX_DEREFS};
use crate::{
    resolve::DefKind,
    sema::{
        errors::SemaErrorKind,
        items,
        thir::{Callee, LoopId, TArm, TExprId, TExprKind, TPatKind},
        traits::{self, Answer},
        ty::{Arg, List, Prim, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span},
};

/// Where `for` gets its iterator from (spec 9.11).
#[derive(Clone, Copy, Debug)]
enum Source {
    /// `Iterable::iter`, or `IterableMut::iter_mut` when `mutable`, on the
    /// reference iterated, after following `derefs` `Deref` targets.
    Container { mutable: bool, derefs: u32 },
    /// A `&mut` to an iterator, advanced in place.
    InPlace,
    /// The value itself, an iterator.
    Iterator,
    /// `IntoIterator::into_iter` on the value.
    Into,
}

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Branches

    /// The condition of `if` or `while`: a `bool`, or `let pattern = value`,
    /// which binds when the pattern matches.
    fn condition(&mut self, cond: Cond) -> TExprId {
        let bool_ty = self.prim(Prim::Bool);
        match cond {
            Cond::Expr(expr) => self.check_expr(expr, bool_ty),
            Cond::Let { mutable, pat, value } => {
                let value = self.expr(value, None);
                let ty = self.ty_of(value);
                let pat = self.binding_pattern(pat, ty, mutable);
                let span = self.out[value].span;
                self.node(TExprKind::LetCond { pat, value }, bool_ty, span)
            }
        }
    }

    pub(super) fn if_expr(
        &mut self,
        expr: ExprId,
        cond: Cond,
        then: &Block,
        otherwise: Option<ExprId>,
        hint: Option<TyId>,
    ) -> TExprId {
        let cond = self.condition(cond);
        let (then, otherwise, ty) = match (otherwise, hint) {
            (None, _) => {
                // Without `else`, the `then` branch gives nothing.
                let void = self.prim(Prim::Void);
                (self.block(then, Some(void)), None, void)
            }
            (Some(otherwise), Some(expected)) => {
                let then = self.block(then, Some(expected));
                (then, Some(self.check_expr(otherwise, expected)), expected)
            }
            (Some(otherwise), None) => {
                let then = self.block(then, None);
                let then_ty = self.ty_of(then);
                match self.kind(then_ty) == TyKind::Prim(Prim::Never) {
                    true => {
                        let otherwise = self.expr(otherwise, None);
                        let ty = self.ty_of(otherwise);
                        (then, Some(otherwise), ty)
                    }
                    false => (then, Some(self.check_expr(otherwise, then_ty)), then_ty),
                }
            }
        };
        self.node_at(expr, TExprKind::If { cond, then, otherwise }, ty)
    }

    pub(super) fn match_expr(
        &mut self,
        expr: ExprId,
        scrutinee: ExprId,
        arms: &[MatchArm],
        hint: Option<TyId>,
    ) -> TExprId {
        let scrutinee = self.expr(scrutinee, None);
        let ty = self.ty_of(scrutinee);
        let mut result = hint;
        let bool_ty = self.prim(Prim::Bool);
        let mut checked = Vec::with_capacity(arms.len());
        for arm in arms {
            let pat = self.pattern(arm.pat, ty);
            let guard = arm.guard.map(|guard| self.check_expr(guard, bool_ty));
            let body = match result {
                Some(result) => self.check_expr(arm.body, result),
                None => {
                    let body = self.expr(arm.body, None);
                    let body_ty = self.ty_of(body);
                    if self.kind(body_ty) != TyKind::Prim(Prim::Never) {
                        result = Some(body_ty);
                    }
                    body
                }
            };
            checked.push(TArm { pat, guard, body, span: arm.span });
        }
        let arms = self.list(&checked);
        let result = result.unwrap_or_else(|| self.prim(Prim::Never));
        let node = self.node_at(expr, TExprKind::Match { scrutinee, arms }, result);
        let arms = checked.iter().map(|arm| (arm.pat, arm.guard.is_some())).collect();
        self.decisions.push(Decision::Match { node, scrutinee: ty, arms });
        node
    }

    // ---------------------------------------------------------------------
    // Loops

    /// A new loop for the source loop `expr`, which `break` leaves and
    /// `continue` goes on with, breaking with values of type `value`.
    fn enter_loop(&mut self, expr: ExprId, value: Option<TyId>) -> LoopId {
        let id = self.new_loop();
        self.loops
            .insert(expr, LoopTarget { exit: id, next: Jump::Continue(id), value });
        id
    }

    /// `break` out of loop `id`, at `span`.
    fn break_node(&mut self, id: LoopId, span: Span) -> TExprId {
        let never = self.prim(Prim::Never);
        self.node(TExprKind::Break { id, value: None }, never, span)
    }

    /// A loop that runs `body` and then `next`, as a statement-like `void`.
    fn loop_node(&mut self, id: LoopId, body: TExprId, next: Option<TExprId>, span: Span) -> TExprId {
        let void = self.prim(Prim::Void);
        self.node(TExprKind::Loop { id, body, next }, void, span)
    }

    /// `while cond { body }`: `loop { if cond { body } else { break } }`.
    pub(super) fn while_loop(&mut self, expr: ExprId, cond: Cond, body: &Block) -> TExprId {
        let id = self.enter_loop(expr, None);
        let span = self.span(expr);
        let cond = self.condition(cond);
        let void = self.prim(Prim::Void);
        let then = self.block(body, Some(void));
        let otherwise = Some(self.break_node(id, span));
        let test = self.node(TExprKind::If { cond, then, otherwise }, void, span);
        self.loop_node(id, test, None, span)
    }

    /// `loop { ... }`: the type of its `break` values, or `never` when
    /// nothing breaks out of it.
    pub(super) fn loop_expr(&mut self, expr: ExprId, body: &Block, hint: Option<TyId>) -> TExprId {
        let break_ty = match hint {
            Some(hint) => hint,
            None => self.fresh(),
        };
        let id = self.enter_loop(expr, Some(break_ty));
        let void = self.prim(Prim::Void);
        let body = self.block(body, Some(void));
        let ty = match self.broken.contains(&id) {
            true => break_ty,
            false => self.prim(Prim::Never),
        };
        self.node_at(expr, TExprKind::Loop { id, body, next: None }, ty)
    }

    /// `for pat in iter { body }`, desugared as the module docs describe.
    pub(super) fn for_loop(&mut self, expr: ExprId, pat: PatId, iter: ExprId, body: &Block) -> TExprId {
        let id = self.enter_loop(expr, None);
        let span = self.span(expr);
        let value = self.expr(iter, None);
        let source = self.source(iter, value);
        // The iterator, in a local of the checker's own, and what `next`
        // is passed: `&mut` that local, or the `&mut` to an iterator that
        // is advanced in place.
        let mut stmts = Vec::new();
        let advanced = source.map(|source| {
            let (iterator, in_place) = self.iterator(value, source, span);
            let (declare, local) = self.bind_temp(iterator);
            self.out[local].mutable = true;
            stmts.push(declare);
            match in_place {
                true => self.local_node(local, span),
                false => {
                    let it = self.local_node(local, span);
                    let ty = self.out[local].ty;
                    let borrowed = self.intern(TyKind::Ref { mutable: true, to: ty });
                    self.node(TExprKind::Borrow { place: it, mutable: true }, borrowed, span)
                }
            }
        });
        let next = advanced.map(|advanced| self.next_call(advanced, span));
        let item = match next {
            Some(next) => match self.kind(self.ty_of(next)) {
                TyKind::Optional(item) => item,
                _ => TyId::ERROR,
            },
            None => TyId::ERROR,
        };
        let pat = self.pattern(pat, item);
        self.decisions.push(Decision::Irrefutable(pat));
        let void = self.prim(Prim::Void);
        let body = self.block(body, Some(void));
        let Some(next) = next else {
            return self.error_node(span);
        };
        // `if let pat! = next(it) { body } else { break }`, repeated.
        let optional = self.ty_of(next);
        let present = self.pat_node(TPatKind::Present(pat), optional, span);
        let bool_ty = self.prim(Prim::Bool);
        let cond = self.node(TExprKind::LetCond { pat: present, value: next }, bool_ty, span);
        let otherwise = Some(self.break_node(id, span));
        let test = self.node(TExprKind::If { cond, then: body, otherwise }, void, span);
        let looped = self.loop_node(id, test, None, span);
        self.block_node(&stmts, looped)
    }

    /// Where `for` gets its iterator from in `value`, the checked `iter`
    /// (spec 9.11). Reports an error and gives `None` when nothing fits.
    fn source(&mut self, iter: ExprId, value: TExprId) -> Option<Source> {
        let ty = self.ty_of(value);
        let ty = self.resolved(ty);
        match self.kind(ty) {
            TyKind::Error => return None,
            TyKind::Var(_, VarKind::Any) => {
                self.fail(iter, SemaErrorKind::TypeAnnotationsNeeded);
                return None;
            }
            // A number literal's type is a number, never iterable.
            TyKind::Var(..) => {}
            TyKind::Ref { to, .. } if self.unknown(to) => {
                self.fail(iter, SemaErrorKind::TypeAnnotationsNeeded);
                return None;
            }
            TyKind::Ref { mutable, to } => {
                // The pointee, or one of its `Deref` targets in turn.
                let container = if mutable { "IterableMut" } else { "Iterable" };
                let mut target = Some(to);
                for derefs in 0..=MAX_DEREFS {
                    let Some(at) = target else { break };
                    if self.implements(container, at) {
                        return Some(Source::Container { mutable, derefs });
                    }
                    target = self.deref_target(at, mutable);
                }
                if mutable && self.implements("Iterator", to) {
                    return Some(Source::InPlace);
                }
            }
            _ if self.implements("Iterator", ty) => return Some(Source::Iterator),
            _ if self.implements("IntoIterator", ty) => return Some(Source::Into),
            _ => {}
        }
        let ty = self.show(ty);
        self.fail(iter, SemaErrorKind::NotIterable { ty });
        None
    }

    /// Whether `ty` is a type inference has not found yet.
    pub(super) fn unknown(&mut self, ty: TyId) -> bool {
        let ty = self.resolved(ty);
        matches!(self.kind(ty), TyKind::Var(_, VarKind::Any))
    }

    /// Whether `ty` implements the core trait `name`, or may once its
    /// inference variables are known.
    fn implements(&mut self, name: &str, ty: TyId) -> bool {
        let trait_def = self.core(name);
        let ty = self.resolved(ty);
        !matches!(traits::solve(self.db, trait_def, List::EMPTY, ty), Answer::No)
    }

    /// The iterator `source` makes of `value`, and whether it is a `&mut`
    /// to an iterator to advance in place.
    fn iterator(&mut self, value: TExprId, source: Source, span: Span) -> (TExprId, bool) {
        match source {
            Source::Container { mutable, derefs } => {
                // `value` as a reference to the type that implements the
                // trait, through `derefs` targets.
                let mut reference = value;
                for _ in 0..derefs {
                    let TyKind::Ref { to, .. } = self.kind(self.ty_of(reference)) else { break };
                    let target = self.deref_target(to, mutable).expect("`source` found the target");
                    reference = self.deref_call(reference, mutable, target);
                }
                let (trait_name, method, item) = match mutable {
                    true => ("IterableMut", "iter_mut", "IterMut"),
                    false => ("Iterable", "iter", "Iter"),
                };
                (self.trait_call(trait_name, method, item, reference, span), false)
            }
            Source::InPlace => (value, true),
            Source::Iterator => (value, false),
            Source::Into => (
                self.trait_call("IntoIterator", "into_iter", "IntoIter", value, span),
                false,
            ),
        }
    }

    /// `Trait::method(arg)` for the core trait `trait_name`, whose `Self`
    /// is `arg`'s type, or what it refers to when `arg` is a reference the
    /// method takes. Its type is the trait's associated type `item`.
    fn trait_call(&mut self, trait_name: &str, method: &str, item: &str, arg: TExprId, span: Span) -> TExprId {
        let arg_ty = self.ty_of(arg);
        let self_ty = match (method, self.kind(arg_ty)) {
            ("into_iter", _) => arg_ty,
            (_, TyKind::Ref { to, .. }) => to,
            _ => arg_ty,
        };
        let trait_def = self.core(trait_name);
        let result = self.fresh();
        let item = self.trait_item(trait_def, item, DefKind::Const);
        let assoc = self.db.types.intern_list(&[(item, result)]);
        self.require(TraitRef { def: trait_def, args: List::EMPTY, assoc }, self_ty, span);
        let method = self.trait_item(trait_def, method, DefKind::Fn);
        let callee = Callee::Trait {
            method,
            self_ty,
            trait_args: List::EMPTY,
            args: List::EMPTY,
        };
        let args = self.list(&[arg]);
        self.node(TExprKind::Call { callee, args }, result, span)
    }

    /// `Iterator::next(advanced)`, where `advanced` is a `&mut` to an
    /// iterator. Its type is `?Item`.
    fn next_call(&mut self, advanced: TExprId, span: Span) -> TExprId {
        let TyKind::Ref { to: iterator, .. } = self.kind(self.ty_of(advanced)) else {
            unreachable!("`next` takes a `&mut`")
        };
        let trait_def = self.core("Iterator");
        let item = self.fresh();
        let item_def = self.trait_item(trait_def, "Item", DefKind::Const);
        let assoc = self.db.types.intern_list(&[(item_def, item)]);
        let method = self.trait_item(trait_def, "next", DefKind::Fn);
        let bound = TraitRef { def: trait_def, args: List::EMPTY, assoc };
        self.require_for(bound, iterator, span, Some(method));
        let callee = Callee::Trait {
            method,
            self_ty: iterator,
            trait_args: List::EMPTY,
            args: List::EMPTY,
        };
        let args = self.list(&[advanced]);
        let optional = self.intern(TyKind::Optional(item));
        self.node(TExprKind::Call { callee, args }, optional, span)
    }

    // ---------------------------------------------------------------------
    // Jumps

    /// Where the `break` or `continue` `expr` goes, if it is inside a loop.
    fn jump_target(&self, expr: ExprId) -> Option<LoopTarget> {
        let target = self.res.labels.get(&expr)?;
        self.loops.get(target).copied()
    }

    pub(super) fn break_expr(&mut self, expr: ExprId, value: Option<ExprId>) -> TExprId {
        let never = self.prim(Prim::Never);
        let Some(target) = self.jump_target(expr) else {
            if let Some(value) = value {
                self.expr(value, None);
            }
            // A `break` outside any loop was reported by name resolution;
            // one inside a `defer` aimed at a loop around it is reported here.
            if self.res.labels.contains_key(&expr) {
                return self.fail(expr, SemaErrorKind::LeavesDefer { what: "break" });
            }
            let span = self.span(expr);
            return self.error_node(span);
        };
        let value = match (target.value, value) {
            (Some(break_ty), Some(value)) => {
                self.broken.insert(target.exit);
                Some(self.check_expr(value, break_ty))
            }
            (Some(break_ty), None) => {
                self.broken.insert(target.exit);
                let void = self.prim(Prim::Void);
                let span = self.span(expr);
                self.unify(span, break_ty, void);
                None
            }
            (None, Some(value)) => {
                self.expr(value, None);
                return self.fail(value, SemaErrorKind::BreakWithValue);
            }
            (None, None) => None,
        };
        self.node_at(expr, TExprKind::Break { id: target.exit, value }, never)
    }

    pub(super) fn continue_expr(&mut self, expr: ExprId) -> TExprId {
        let never = self.prim(Prim::Never);
        let kind = match self.jump_target(expr) {
            Some(LoopTarget { next: Jump::Continue(id), .. }) => TExprKind::Continue(id),
            Some(LoopTarget { next: Jump::Break(id), .. }) => TExprKind::Break { id, value: None },
            // A `continue` outside any loop was reported by name resolution.
            None if self.res.labels.contains_key(&expr) => {
                return self.fail(expr, SemaErrorKind::LeavesDefer { what: "continue" });
            }
            None => TExprKind::Error,
        };
        self.node_at(expr, kind, never)
    }

    pub(super) fn return_expr(&mut self, expr: ExprId, value: Option<ExprId>) -> TExprId {
        if self.in_defer {
            if let Some(value) = value {
                self.expr(value, None);
            }
            return self.fail(expr, SemaErrorKind::LeavesDefer { what: "return" });
        }
        let ret = self.ret;
        let value = match value {
            Some(value) => Some(self.check_expr(value, ret)),
            None => {
                let void = self.prim(Prim::Void);
                let span = self.span(expr);
                self.unify(span, ret, void);
                None
            }
        };
        let never = self.prim(Prim::Never);
        self.node_at(expr, TExprKind::Return(value), never)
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
            args: List::EMPTY,
            assoc: self
                .db
                .types
                .intern_list(&[(output, output_ty), (residual, residual_ty)]),
        };
        let span = self.span(at);
        self.require(bound, ty, span);
        (output_ty, residual_ty)
    }

    /// `try e`: the value `e` carries on with, while its residual leaves the
    /// function, which must be able to return it.
    pub(super) fn try_expr(&mut self, expr: ExprId, operand: ExprId) -> TExprId {
        let value = self.expr(operand, None);
        if self.in_defer {
            return self.fail(expr, SemaErrorKind::LeavesDefer { what: "try" });
        }
        let ty = self.ty_of(value);
        if let TyKind::Var(_, VarKind::Any) = self.kind(ty) {
            return self.fail(operand, SemaErrorKind::TypeAnnotationsNeeded);
        }
        let (output, residual) = self.try_parts(operand, ty);
        let from_residual = self.core("FromResidual");
        let bound = TraitRef {
            def: from_residual,
            args: self.db.types.intern_list(&[Arg::Ty(residual)]),
            assoc: List::EMPTY,
        };
        let span = self.span(expr);
        let ret = self.ret;
        self.require(bound, ret, span);
        self.node_at(expr, TExprKind::Try(value), output)
    }

    /// `lhs catch |r| handler`: `lhs`'s value, or the handler's when `lhs`
    /// leaves with residual `r`.
    pub(super) fn catch(&mut self, expr: ExprId, lhs: ExprId, binding: Option<PatId>, handler: ExprId) -> TExprId {
        let lhs_node = self.expr(lhs, None);
        let ty = self.ty_of(lhs_node);
        if let TyKind::Var(_, VarKind::Any) = self.kind(ty) {
            self.expr(handler, None);
            return self.fail(lhs, SemaErrorKind::TypeAnnotationsNeeded);
        }
        let (output, residual) = self.try_parts(lhs, ty);
        let binding = binding.map(|binding| {
            let pat = self.pattern(binding, residual);
            self.decisions.push(Decision::Irrefutable(pat));
            pat
        });
        let handler = self.check_expr(handler, output);
        self.node_at(expr, TExprKind::Catch { lhs: lhs_node, binding, handler }, output)
    }
}
