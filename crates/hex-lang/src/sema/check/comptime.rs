//! Code that runs at compile time inside a body: `comptime e` and
//! `comptime { ... }`, `comptime if`, `comptime for`, `T is type(...)`,
//! and the comptime arguments of calls.
//!
//! An expression computed at compile time is checked on its own
//! (`typed_comptime`), with a key that names it, the type it must have, and
//! its environment: the items of the `comptime for` loops around it, and
//! the types of the locals named inside `@typeof` in it. It is computed
//! with the arguments of the body's instance (`Checker::args`).
//!
//! When such an expression depends on the body's generic parameters, a
//! body checked once for every instance cannot compute it:
//!
//! - a value (`comptime e`, a comptime argument) is computed for each
//!   instance, from the same check;
//! - a `comptime if` or `comptime for` is deferred: nothing inside it is
//!   checked, and each instance checks the body again with its arguments
//!   (`typed_instance`), deciding the branch or unrolling the loop.
//!
//! Otherwise a `comptime if` checks only the branch it takes, and gives
//! only its code; a `comptime for` checks its body once per item, each
//! with locals of its own, and gives the copies one after another (see
//! `comptime_for`).

use std::rc::Rc;

use super::{Checker, Jump, LoopTarget};
use crate::{
    comptime::{ConstError, errors::ComptimeErrorKind, statics::StaticId},
    diagnostics::Diagnostic,
    mir::instance::{ComptimeExpr, EnvValue, Instance as MirInstance, Item},
    resolve::{PatRes, Res},
    sema::{
        errors::SemaErrorKind,
        infer::VarKind,
        poly::{ComptimeTerm, Poly},
        subst::params_of,
        thir::{TExprId, TExprKind, TStmt, Thir},
        ty::{Arg, Fold, List, Prim, TyId, TyKind},
    },
    syntax::{
        ast::*,
        visit::{Child, for_each_child},
    },
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Expressions computed on their own

    /// The key for computing `expr` on its own here, as a `ty` when given.
    /// `None` after reporting a local named inside `@typeof` whose type is
    /// not known yet.
    pub(super) fn comptime_key(&mut self, expr: ExprId, ty: Option<TyId>) -> Option<ComptimeExpr> {
        let mut names = Vec::new();
        self.env_names(expr, false, &mut names);
        let mut env = Vec::new();
        for (name, local, in_typeof) in names {
            if let Some(item) = self.item_of(local) {
                env.push((local, EnvValue::Item(item)));
            } else if in_typeof {
                let ty = self.local_ty(local);
                let ty = self.default_literal(name, ty);
                match self.known(ty) {
                    Some(ty) => env.push((local, EnvValue::Type(ty))),
                    None => {
                        self.fail(name, SemaErrorKind::TypeAnnotationsNeeded);
                        return None;
                    }
                }
            }
        }
        let env = self.db.envs.intern(env);
        Some(ComptimeExpr { owner: self.owner, expr, ty, env })
    }

    /// Every name under `expr` that names a local, with that local and
    /// whether it is inside a `@typeof` operand.
    fn env_names(&self, expr: ExprId, in_typeof: bool, out: &mut Vec<(ExprId, crate::resolve::LocalId, bool)>) {
        let ast = &self.parsed.ast;
        if let ExprKind::Name(_) = ast[expr].kind
            && let Some(Res::Local(local)) = self.res.names.get(&expr)
        {
            out.push((expr, *local, in_typeof));
        }
        let in_typeof = in_typeof || self.is_typeof(expr);
        for_each_child(ast, expr, |child| match child {
            Child::Expr(child) => self.env_names(child, in_typeof, out),
            Child::Block(block) => {
                for &stmt in ast.list(block.stmts) {
                    match ast[stmt].kind {
                        StmtKind::Let { ty, value, .. } => {
                            for part in ty.into_iter().chain(value) {
                                self.env_names(part, in_typeof, out);
                            }
                        }
                        StmtKind::Expr { expr, .. } | StmtKind::Defer(expr) => self.env_names(expr, in_typeof, out),
                        StmtKind::Item(_) => {}
                    }
                }
                if let Some(tail) = block.tail {
                    self.env_names(tail, in_typeof, out);
                }
            }
        });
    }

    /// Whether `expr` is a call of `@typeof`.
    pub(super) fn is_typeof(&self, expr: ExprId) -> bool {
        match &self.parsed.ast[expr].kind {
            ExprKind::Builtin { name, .. } => self.db.name(name.name) == "typeof",
            _ => false,
        }
    }

    /// `ty`, the type of the name `at`, with an integer or float literal's
    /// type not decided yet given its default, `int` or `float`, now: an
    /// expression computed on its own needs the type at once.
    fn default_literal(&mut self, at: ExprId, ty: TyId) -> TyId {
        let default = match self.kind(ty) {
            TyKind::Var(_, VarKind::Int) => self.prim(Prim::I64),
            TyKind::Var(_, VarKind::Float) => self.prim(Prim::F64),
            _ => return ty,
        };
        let span = self.span(at);
        self.unify(span, ty, default);
        default
    }

    /// `ty` resolved, when inference knows all of it.
    pub(super) fn known(&mut self, ty: TyId) -> Option<TyId> {
        let ty = self.resolved(ty);
        let mut search = super::finish::Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            found: false,
        };
        let ty = search.fold_ty(ty);
        (!search.found).then_some(ty)
    }

    /// The check of `key` on its own, with its errors reported here as
    /// well; `None` when it has errors.
    pub(super) fn comptime_typed(&mut self, key: ComptimeExpr) -> Option<Rc<Thir>> {
        let typed = self.db.typed_comptime(key);
        for diagnostic in typed.diagnostics.iter() {
            self.report(diagnostic.clone());
        }
        typed.diagnostics.is_empty().then_some(typed)
    }

    /// Whether `typed`, an expression checked on its own, depends on
    /// generic parameters that have no values in this check.
    pub(super) fn depends(&self, typed: &Thir) -> bool {
        self.inst.is_none() && (typed.mentions_params(&self.db.types) || self.db.types.mentions_params(typed.value_ty))
    }

    /// The value of `key`, computed with this check's arguments; `None`
    /// after reporting why it could not be computed.
    pub(super) fn compute(&mut self, key: ComptimeExpr) -> Option<StaticId> {
        let id = self
            .db
            .instances
            .intern(MirInstance { item: Item::Comptime(key), args: self.args });
        match self.db.const_eval(id).as_ref().clone() {
            Ok(value) => Some(self.db.statics.intern(value)),
            Err(ConstError::Error(diagnostic)) => {
                self.report(diagnostic);
                None
            }
            Err(ConstError::Cycle) => {
                let span = self.span(key.expr);
                let kind = ComptimeErrorKind::ConstCycle;
                self.report(Diagnostic::comptime(self.file, span, kind));
                None
            }
            Err(ConstError::Reported) => None,
        }
    }

    /// Reports `diagnostic` unless it is already reported.
    pub(super) fn report(&mut self, diagnostic: Diagnostic) {
        if !self.out.diagnostics.contains(&diagnostic) {
            self.out.diagnostics.push(diagnostic);
        }
    }

    /// A comptime argument written as `written`, for a parameter of type
    /// `ty`: its value, a term computed for each instance when it depends
    /// on generic parameters, or `None` after an error.
    pub(super) fn comptime_arg(&mut self, written: ExprId, ty: TyId) -> Option<Poly> {
        let declared = (!self.db.types.mentions_params(ty)).then_some(ty);
        let key = self.comptime_key(written, declared)?;
        let typed = self.comptime_typed(key)?;
        if self.depends(&typed) {
            let params = params_of(self.db, self.db.types.list(self.args));
            let term = ComptimeTerm { key, args: self.args, params: params.into() };
            return Some(Poly::comptime(term));
        }
        let value = self.compute(key)?;
        let value = self.db.statics.get(value).clone();
        Some(self.db.as_argument(value))
    }

    // ---------------------------------------------------------------------
    // `comptime`

    /// `comptime operand`. Before `if` or `for` it makes them comptime;
    /// before anything else it computes the value at compile time. Inside
    /// code that already runs at compile time, a value needs no marking.
    pub(super) fn comptime(&mut self, expr: ExprId, operand: ExprId, hint: Option<TyId>) -> TExprId {
        let ast = self.ast();
        match &ast.ast[operand].kind {
            ExprKind::If { cond, then, otherwise } => self.comptime_if(operand, *cond, then, *otherwise, hint),
            ExprKind::For { pat, iter, body, .. } => self.comptime_for(operand, *pat, *iter, body),
            _ if self.comptime => self.expr(operand, hint),
            _ => self.comptime_value(expr, operand, hint),
        }
    }

    /// `comptime e` in code that runs at run time: `e` computed on its own,
    /// read like a constant.
    fn comptime_value(&mut self, expr: ExprId, operand: ExprId, hint: Option<TyId>) -> TExprId {
        let span = self.span(expr);
        let declared = hint.and_then(|hint| self.known(hint));
        let Some(key) = self.comptime_key(operand, declared) else { return self.error_node(span) };
        let Some(typed) = self.comptime_typed(key) else { return self.error_node(span) };
        // A value that depends on generic parameters is computed for each
        // instance; anything else is computed now, so its errors show here.
        if !self.depends(&typed) && self.compute(key).is_none() {
            return self.error_node(span);
        }
        let ty = self.sub(typed.value_ty);
        if self.is_type(ty) {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        self.node(TExprKind::Comptime(key), ty, span)
    }

    /// A `comptime if` or `comptime for` at `expr` that depends on generic
    /// parameters: checked again for each instance, with type `ty`.
    fn deferred(&mut self, expr: ExprId, ty: TyId) -> TExprId {
        self.out.per_instance = true;
        self.node_at(expr, TExprKind::Deferred, ty)
    }

    /// `comptime if cond { ... } else ...`. Only the branch the condition
    /// picks is checked, and it is the whole node; an `else if` is comptime
    /// too.
    fn comptime_if(
        &mut self,
        expr: ExprId,
        cond: Cond,
        then: &Block,
        otherwise: Option<ExprId>,
        hint: Option<TyId>,
    ) -> TExprId {
        let span = self.span(expr);
        let Cond::Expr(cond) = cond else {
            return self.fail(expr, SemaErrorKind::ComptimeIfLet);
        };
        let bool_ty = self.prim(Prim::Bool);
        let Some(key) = self.comptime_key(cond, Some(bool_ty)) else { return self.error_node(span) };
        let Some(typed) = self.comptime_typed(key) else { return self.error_node(span) };
        if self.depends(&typed) {
            let ty = match (hint, otherwise) {
                (Some(hint), _) => hint,
                (None, None) => self.prim(Prim::Void),
                (None, Some(_)) => return self.fail(expr, SemaErrorKind::ComptimeIfNeedsType),
            };
            return self.deferred(expr, ty);
        }
        let Some(value) = self.compute(key) else { return self.error_node(span) };
        let taken = self.db.statics.get(value).objects[0].bytes[0] != 0;
        let void = self.prim(Prim::Void);
        match (taken, otherwise, hint) {
            (true, None, _) => self.block(then, Some(void)),
            (true, Some(_), hint) => self.block(then, hint),
            (false, None, _) => self.void_node(span),
            (false, Some(otherwise), hint) => {
                let ast = self.ast();
                match &ast.ast[otherwise].kind {
                    ExprKind::If { cond, then, otherwise: next } => {
                        self.comptime_if(otherwise, *cond, then, *next, hint)
                    }
                    _ => match hint {
                        Some(hint) => self.check_expr(otherwise, hint),
                        None => self.expr(otherwise, None),
                    },
                }
            }
        }
    }

    /// `comptime for pat in iter { body }`: the body once per item, each
    /// copy with locals of its own, where `pat` names the item as static
    /// data. The copies run in order inside one loop that `break` leaves:
    ///
    /// ```text
    /// loop 'all { loop 'one { body_1; break 'one }; ...; break 'all }
    /// ```
    ///
    /// Each copy is a loop of its own, which `continue` leaves to go on
    /// with the next copy.
    fn comptime_for(&mut self, expr: ExprId, pat: PatId, iter: ExprId, body: &Block) -> TExprId {
        let void = self.prim(Prim::Void);
        let span = self.span(expr);
        let ast = self.ast();
        let bound = match ast.ast[pat].kind {
            PatKind::Wild => None,
            PatKind::Bind { .. } => match self.res.pats.get(&pat) {
                Some(PatRes::Binding(local)) if !self.res.locals[local.index()].mutable => Some(*local),
                _ => {
                    self.error(ast.ast[pat].span, SemaErrorKind::ComptimeForPattern);
                    return self.error_node(span);
                }
            },
            _ => {
                self.error(ast.ast[pat].span, SemaErrorKind::ComptimeForPattern);
                return self.error_node(span);
            }
        };
        let Some(key) = self.comptime_key(iter, None) else { return self.error_node(span) };
        let Some(typed) = self.comptime_typed(key) else { return self.error_node(span) };
        if self.depends(&typed) {
            return self.deferred(expr, void);
        }
        let iter_ty = self.sub(typed.value_ty);
        if !self.unrollable(iter_ty) {
            let ty = self.show(iter_ty);
            return self.fail(iter, SemaErrorKind::ComptimeNotIterable { ty });
        }
        let Some(value) = self.compute(key) else { return self.error_node(span) };
        let value = self.db.statics.get(value).clone();
        let items = self.db.static_items(&value).expect("checked to be unrollable");
        let all = self.new_loop();
        let mut copies = Vec::with_capacity(items.len());
        for item in items {
            let item = self.db.statics.intern(item);
            let one = self.new_loop();
            self.loops
                .insert(expr, LoopTarget { exit: all, next: Jump::Break(one), value: None });
            let (outer_scope, outer_item) = (self.scope.clone(), bound.map(|local| self.items.insert(local, item)));
            self.unrolled += 1;
            let copy = self.block(body, Some(void));
            self.unrolled -= 1;
            self.scope = outer_scope;
            if let Some(local) = bound {
                match outer_item.flatten() {
                    Some(outer) => self.items.insert(local, outer),
                    None => self.items.remove(&local),
                };
            }
            let leave = self.jump_out(one, span);
            let copy = self.block_node(&[TStmt::Expr(copy)], leave);
            copies.push(TStmt::Expr(self.node(
                TExprKind::Loop { id: one, body: copy, next: None },
                void,
                span,
            )));
        }
        let leave = self.jump_out(all, span);
        let copies = self.block_node(&copies, leave);
        self.node(TExprKind::Loop { id: all, body: copies, next: None }, void, span)
    }

    /// `break` out of the loop `id`, made by the checker.
    fn jump_out(&mut self, id: crate::sema::thir::LoopId, span: crate::syntax::span::Span) -> TExprId {
        let never = self.prim(Prim::Never);
        self.node(TExprKind::Break { id, value: None }, never, span)
    }

    /// Whether a `comptime for` can visit the items of a `ty`: an array, a
    /// reference to an array or a slice, or a range of an integer type.
    fn unrollable(&mut self, ty: TyId) -> bool {
        let ranges = ["Range", "RangeInclusive"].map(|name| self.core(name));
        match self.kind(ty) {
            TyKind::Array(..) => true,
            TyKind::Ref { to, .. } => matches!(self.kind(to), TyKind::Array(..) | TyKind::Slice(_)),
            TyKind::Named { def, args } if ranges.contains(&def) => {
                matches!(self.db.types.list(args), &[Arg::Ty(elem)] if matches!(self.kind(elem), TyKind::Prim(prim) if prim.is_int()))
            }
            _ => false,
        }
    }

    // ---------------------------------------------------------------------
    // `is`

    /// `ty is type(...)`: whether a type implements every listed trait,
    /// decided once the type is concrete. Only code that runs at compile
    /// time may ask.
    pub(super) fn is_test(&mut self, expr: ExprId, lhs: ExprId, rhs: ExprId) -> TExprId {
        let bool_ty = self.prim(Prim::Bool);
        if !self.comptime {
            return self.fail(expr, SemaErrorKind::IsAtRunTime);
        }
        let ty = self.lower_ty(lhs);
        let constraint = self.lower_ty(rhs);
        let (ty, bounds) = match self.kind(constraint) {
            TyKind::Type(bounds) => (ty, bounds),
            // Reported where the constraint is declared; the test fails.
            TyKind::Error => (TyId::ERROR, List::EMPTY),
            _ => {
                let what = self.text(rhs);
                return self.fail(rhs, SemaErrorKind::NotAConstraint { what });
            }
        };
        self.node_at(expr, TExprKind::Is { ty, bounds }, bool_ty)
    }
}
