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
//! `comptime_for`). A body makes at most `UNROLL_LIMIT` such copies in
//! all, a loop's copies counted once for each copy of the loops around it
//! (spec 12.8.10); a loop that would go past the limit is an error, found
//! before any of its items is made.

use std::rc::Rc;

use super::{Checker, Decision, Jump, LoopTarget};
use crate::{
    comptime::{ConstError, NoItems, errors::ComptimeErrorKind, statics::StaticId},
    diagnostics::{Diagnostic, Reported},
    mir::instance::{ComptimeExpr, EnvValue, Item, Part},
    resolve::{PatRes, Res},
    sema::{
        errors::SemaErrorKind,
        infer::VarKind,
        poly::Poly,
        tables::traps::Trap,
        thir::{TArm, TExprId, TExprKind, TLocal, TStmt, Thir},
        ty::{Arg, Fold, List, Prim, TyId, TyKind},
    },
    syntax::{
        ast::*,
        visit::{Child, for_each_child},
    },
};

/// How many copies of `comptime for` bodies one body may make (spec
/// 12.8.10).
pub const UNROLL_LIMIT: u64 = 65_536;

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Expressions computed on their own

    /// The key for computing `expr` on its own here, as a `ty` when given.
    /// The error is the proof for a local named inside `@typeof` whose type
    /// is not known yet.
    pub(super) fn comptime_key(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<ComptimeExpr, Reported> {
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
                    None => return Err(self.reject(name, SemaErrorKind::TypeAnnotationsNeeded)),
                }
            }
        }
        let env = self.db.envs.intern(env);
        Ok(ComptimeExpr {
            owner: self.owner,
            expr,
            ty,
            env,
            part: Part::Whole,
        })
    }

    /// Every name under `expr` that names a local, with that local and
    /// whether it is inside a `@typeof` operand.
    fn env_names(&self, expr: ExprId, in_typeof: bool, out: &mut Vec<(ExprId, crate::resolve::LocalId, bool)>) {
        crate::stack::deep(|| self.env_names_at(expr, in_typeof, out))
    }

    /// `env_names`, one level of the expression at a time.
    fn env_names_at(&self, expr: ExprId, in_typeof: bool, out: &mut Vec<(ExprId, crate::resolve::LocalId, bool)>) {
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
                        StmtKind::Let { ty, value, otherwise, .. } => {
                            for part in ty.into_iter().chain(value).chain(otherwise) {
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
        self.typeof_args(expr).is_some()
    }

    /// The arguments of `expr` when it is a call of `@typeof`.
    pub(super) fn typeof_args(&self, expr: ExprId) -> Option<crate::syntax::ast::List<ExprId>> {
        match &self.parsed.ast[expr].kind {
            ExprKind::Builtin { name, args, .. } if self.db.name(name.name) == "typeof" => Some(*args),
            _ => None,
        }
    }

    /// `ty`, the type of the name `at`, with every integer or float
    /// literal's type in it not decided yet given its default, `int` or
    /// `float`, now: an expression computed on its own needs the type at
    /// once. A literal's type may sit inside another, as a closure's
    /// result does in `let n = 1; let c = || n;`.
    fn default_literal(&mut self, at: ExprId, ty: TyId) -> TyId {
        let ty = self.resolved(ty);
        let mut search = LiteralVars { types: &mut self.db.types, found: Vec::new() };
        search.fold_ty(ty);
        let found = search.found;
        let span = self.span(at);
        for (var, kind) in found {
            let default = match kind {
                VarKind::Float => self.prim(Prim::F64),
                _ => self.prim(Prim::I64),
            };
            self.unify(span, var, default);
        }
        self.resolved(ty)
    }

    /// `ty` resolved, when inference knows all of it.
    pub(super) fn known(&mut self, ty: TyId) -> Option<TyId> {
        let ty = self.resolved(ty);
        let mut search = super::finish::Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            stand_in: None,
            found: false,
            failed: None,
        };
        let ty = search.fold_ty(ty);
        (!search.found).then_some(ty)
    }

    /// The check of `key` on its own, with its errors reported here as
    /// well; the error is the proof of one.
    pub(super) fn comptime_typed(&mut self, key: ComptimeExpr) -> Result<Rc<Thir>, Reported> {
        let typed = self.db.typed_comptime(key);
        let mut failed = None;
        for diagnostic in typed.diagnostics.iter() {
            failed = Some(self.report(diagnostic.clone()));
        }
        match failed.or_else(|| typed.error_node()) {
            Some(reported) => Err(reported),
            None => Ok(typed),
        }
    }

    /// Whether `key`, an expression checked on its own, depends on generic
    /// parameters that have no values in this check (see
    /// `instance::is_closed`).
    pub(super) fn depends(&mut self, key: ComptimeExpr) -> bool {
        self.inst.is_none() && !crate::mir::instance::is_closed(self.db, key)
    }

    /// The value of `key`, computed with this check's arguments; the error
    /// is the proof that why it could not be computed is reported.
    pub(super) fn compute(&mut self, key: ComptimeExpr) -> Result<StaticId, Reported> {
        match crate::comptime::evaluate(self.db, Item::Comptime(key), self.args)
            .as_ref()
            .clone()
        {
            Ok(value) => Ok(self.db.statics.intern(value)),
            Err(ConstError::Error(diagnostic)) => Err(self.report(diagnostic)),
            Err(ConstError::Cycle) => {
                let span = self.span(key.expr);
                let kind = ComptimeErrorKind::ConstCycle;
                Err(self.report(Diagnostic::comptime(self.file, span, kind)))
            }
            Err(ConstError::Reported(reported)) => Err(reported),
        }
    }

    /// The type of `typed`, an expression checked on its own, which always
    /// has a value: anything else is an internal error at `span`.
    pub(super) fn computed_ty(&mut self, typed: &Thir, span: crate::syntax::span::Span) -> TyId {
        match typed.value_ty {
            Some(ty) => ty,
            None => {
                let reported = self.internal(span, "an expression computed on its own has no type");
                self.error_ty(reported)
            }
        }
    }

    /// Reports `diagnostic`, found here or by a query this check used.
    pub(super) fn report(&mut self, diagnostic: Diagnostic) -> Reported {
        self.db.report(&mut self.out.diagnostics, diagnostic)
    }

    /// A comptime argument written as `written`, for a parameter of type
    /// `ty`: its value, a term computed for each instance when it depends
    /// on generic parameters, or the proof of an error.
    pub(super) fn comptime_arg(&mut self, written: ExprId, ty: TyId) -> Result<Poly, Reported> {
        let declared = (!self.db.types.mentions_params(ty)).then_some(ty);
        let key = self.comptime_key(written, declared)?;
        let _typed = self.comptime_typed(key)?;
        if self.depends(key) {
            let term = crate::sema::comptime_form::term(self.db, key, self.args);
            return Ok(Poly::comptime(term));
        }
        let value = self.compute(key)?;
        let value = self.db.statics.get(value).clone();
        Ok(self.db.as_argument(value))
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
            ExprKind::Match { arms, .. } => {
                let arms = ast.ast.list(*arms).to_vec();
                self.comptime_match(operand, &arms, hint)
            }
            _ if self.comptime => self.expr(operand, hint),
            _ => self.comptime_value(expr, operand, hint),
        }
    }

    /// `comptime e` in code that runs at run time: `e` computed on its own,
    /// read like a constant.
    pub(super) fn comptime_value(&mut self, expr: ExprId, operand: ExprId, hint: Option<TyId>) -> TExprId {
        let span = self.span(expr);
        let declared = hint.and_then(|hint| self.known(hint));
        let key = match self.comptime_key(operand, declared) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let typed = match self.comptime_typed(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        // A value that depends on generic parameters is computed for each
        // instance; anything else is computed now, so its errors show here.
        if !self.depends(key)
            && let Err(reported) = self.compute(key)
        {
            return self.error_node(span, reported);
        }
        let ty = self.computed_ty(&typed, span);
        let ty = self.sub(ty);
        if self.is_type(ty) {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        self.node(TExprKind::Comptime(key), ty, span)
    }

    /// A `comptime if` or `comptime for` at `expr` that depends on generic
    /// parameters: checked again for each instance, with type `ty`. The
    /// node keeps the locals in scope that the region names, each once,
    /// for the move check of the generic body.
    pub(super) fn deferred(&mut self, expr: ExprId, ty: TyId) -> TExprId {
        self.out.per_instance = true;
        let mut names = Vec::new();
        self.env_names(expr, false, &mut names);
        let mut named: Vec<TLocal> = Vec::new();
        for (_, local, _) in names {
            if let Some(&found) = self.scope.get(&local)
                && !named.contains(&found)
            {
                named.push(found);
            }
        }
        let named = self.list(&named);
        self.node_at(expr, TExprKind::Deferred(named), ty)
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
        crate::stack::deep(|| {
            let span = self.span(expr);
            let Cond::Expr(cond) = cond else {
                return self.fail(expr, SemaErrorKind::ComptimeIfLet);
            };
            let bool_ty = self.prim(Prim::Bool);
            let key = match self.comptime_key(cond, Some(bool_ty)) {
                Ok(value) => value,
                Err(reported) => return self.error_node(span, reported),
            };
            let _typed = match self.comptime_typed(key) {
                Ok(value) => value,
                Err(reported) => return self.error_node(span, reported),
            };
            if self.depends(key) {
                let ty = match (hint, otherwise) {
                    (Some(hint), _) => hint,
                    (None, None) => self.prim(Prim::Void),
                    (None, Some(_)) => return self.fail(expr, SemaErrorKind::ComptimeIfNeedsType),
                };
                return self.deferred(expr, ty);
            }
            let value = match self.compute(key) {
                Ok(value) => value,
                Err(reported) => return self.error_node(span, reported),
            };
            let Some(taken) = self.db.statics.get(value).as_bool(&self.db.types) else {
                let reported = self.internal(
                    span,
                    "a `comptime if` condition computes to something other than a `bool`",
                );
                return self.error_node(span, reported);
            };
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
        })
    }

    /// `comptime match scrutinee { arms }`: the first arm whose pattern and
    /// guard match the value computed at compile time is the whole node,
    /// and only it is checked, with its bindings holding what they match
    /// as static data, as a `comptime for` item does. The arm and each
    /// binding are computed by the match itself with other bodies
    /// (`select`), so its patterns mean what they mean at run time.
    fn comptime_match(&mut self, expr: ExprId, arms: &[MatchArm], hint: Option<TyId>) -> TExprId {
        let span = self.span(expr);
        let int = self.prim(Prim::I64);
        let key = match self.comptime_key(expr, Some(int)) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let key = ComptimeExpr { part: Part::Arm, ..key };
        let _typed = match self.comptime_typed(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if self.depends(key) {
            let ty = hint.unwrap_or_else(|| self.prim(Prim::Void));
            return self.deferred(expr, ty);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        // The match computed as `Part::Arm` gives the position of the arm
        // taken, an `int`.
        let taken = self.db.statics.get(value).value().bytes.get(..8);
        let taken = taken
            .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
            .map(i64::from_le_bytes);
        let Some((taken, &arm)) = taken.and_then(|taken| {
            let taken = usize::try_from(taken).ok()?;
            Some((taken, arms.get(taken)?))
        }) else {
            let reported = self.internal(span, "a `comptime match` computes no arm it has");
            return self.error_node(span, reported);
        };
        // Each binding holds static data while the arm is checked.
        let mut outer = Vec::new();
        for local in self.arm_bindings(arm.pat) {
            if self.res.locals[local.index()].mutable {
                let at = self.parsed.ast[self.res.locals[local.index()].pat].span;
                let reported = self.error(at, SemaErrorKind::ComptimeMatchVar);
                return self.error_node(span, reported);
            }
            let binding = ComptimeExpr {
                part: Part::Binding { arm: taken as u32, local },
                ty: None,
                ..key
            };
            let value = match self.compute(binding) {
                Ok(value) => value,
                Err(reported) => return self.error_node(span, reported),
            };
            outer.push((local, self.items.insert(local, value)));
        }
        let body = match hint {
            Some(hint) => self.check_expr(arm.body, hint),
            None => self.expr(arm.body, None),
        };
        for (local, before) in outer {
            match before {
                Some(before) => self.items.insert(local, before),
                None => self.items.remove(&local),
            };
        }
        body
    }

    /// The locals the pattern `pat` binds, in source order.
    fn arm_bindings(&self, pat: PatId) -> Vec<crate::resolve::LocalId> {
        let within = self.parsed.ast[pat].span;
        (0..self.res.locals.len())
            .map(crate::resolve::LocalId::new)
            .filter(|local| {
                let at = self.parsed.ast[self.res.locals[local.index()].pat].span;
                (within.start <= at.start) && (at.end <= within.end)
            })
            .collect()
    }

    /// A `comptime match`'s `part` as a body computed at compile time: the
    /// match with each arm's body replaced by its position (`Part::Arm`),
    /// or by the binding asked for in the arm asked for (`Part::Binding`),
    /// where an arm before it, which did not match, traps.
    pub(super) fn select(&mut self, expr: ExprId, part: Part) -> TExprId {
        let ast = self.ast();
        let span = self.span(expr);
        let ExprKind::Match { scrutinee, arms } = &ast.ast[expr].kind else {
            let reported = self.internal(span, "something other than a `comptime match` is computed in parts");
            return self.error_node(span, reported);
        };
        let scrutinee = self.expr(*scrutinee, None);
        let ty = self.ty_of(scrutinee);
        let bool_ty = self.prim(Prim::Bool);
        let int = self.prim(Prim::I64);
        let mut checked = Vec::new();
        let mut result = int;
        for (index, arm) in ast.ast.list(*arms).iter().enumerate() {
            let pat = self.pattern(arm.pat, ty);
            let guard = arm.guard.map(|guard| self.check_expr(guard, bool_ty));
            let body = match part {
                Part::Arm => self.int_node(index as u64, int, arm.span),
                Part::Binding { arm: taken, local } if index as u32 == taken => {
                    let id = self.declare(local);
                    result = self.out[id].ty;
                    self.node(TExprKind::Local(id), result, arm.span)
                }
                _ => {
                    let never = self.prim(Prim::Never);
                    self.node(TExprKind::Trap(Trap::NullUnwrap), never, arm.span)
                }
            };
            checked.push(TArm { pat, guard, body, span: arm.span });
            if let Part::Binding { arm: taken, .. } = part
                && index as u32 == taken
            {
                break;
            }
        }
        let list = self.list(&checked);
        let node = self.node(TExprKind::Match { scrutinee, arms: list }, result, span);
        if part == Part::Arm {
            let arms = checked.iter().map(|arm| (arm.pat, arm.guard.is_some())).collect();
            self.decisions.push(Decision::Match { node, scrutinee: ty, arms });
        }
        node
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
                    let reported = self.error(ast.ast[pat].span, SemaErrorKind::ComptimeForPattern);
                    return self.error_node(span, reported);
                }
            },
            _ => {
                let reported = self.error(ast.ast[pat].span, SemaErrorKind::ComptimeForPattern);
                return self.error_node(span, reported);
            }
        };
        let key = match self.comptime_key(iter, None) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let typed = match self.comptime_typed(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if self.depends(key) {
            return self.deferred(expr, void);
        }
        let iter_ty = self.computed_ty(&typed, span);
        let iter_ty = self.sub(iter_ty);
        if !self.unrollable(iter_ty) {
            let ty = self.show(iter_ty);
            return self.fail(iter, SemaErrorKind::ComptimeNotIterable { ty });
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let value = self.db.statics.get(value).clone();
        let left = match self.unroll_left {
            Ok(left) => left,
            Err(reported) => return self.error_node(span, reported),
        };
        let items = match self.db.static_items(&value, left) {
            Ok(items) => items,
            Err(NoItems::TooMany { count }) => {
                let limit = UNROLL_LIMIT;
                let reported = self.error(span, SemaErrorKind::UnrollLimit { count, limit });
                self.unroll_left = Err(reported);
                return self.error_node(span, reported);
            }
            // `unrollable` let only values with items through.
            Err(NoItems::NotIterable) => {
                let reported = self.internal(span, "a `comptime for` visits a value with no items");
                return self.error_node(span, reported);
            }
            Err(NoItems::Broken(reported)) => return self.error_node(span, reported),
        };
        // At most `left`, as `static_items` checked.
        self.unroll_left = Ok(left - (items.len() as u64));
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
        let ranges = [self.db.lang.ranges.range, self.db.lang.ranges.inclusive];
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
            TyKind::Error(reported) => (self.error_ty(reported), List::EMPTY),
            _ => {
                let what = self.text(rhs);
                return self.fail(rhs, SemaErrorKind::NotAConstraint { what });
            }
        };
        self.node_at(expr, TExprKind::Is { ty, bounds }, bool_ty)
    }
}

/// The types of integer and float literals not decided yet inside a
/// resolved type, for `Checker::default_literal`.
struct LiteralVars<'a> {
    types: &'a mut crate::sema::ty::Types,
    found: Vec<(TyId, VarKind)>,
}

impl Fold for LiteralVars<'_> {
    fn types(&mut self) -> &mut crate::sema::ty::Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.has_vars(ty) {
            return ty;
        }
        match self.types.kind(ty) {
            TyKind::Var(_, kind @ (VarKind::Int | VarKind::Float)) => {
                if !self.found.iter().any(|&(seen, _)| seen == ty) {
                    self.found.push((ty, kind));
                }
                ty
            }
            TyKind::Var(..) => ty,
            kind => {
                let folded = crate::sema::ty::fold_kind(kind, self);
                self.types.intern(folded)
            }
        }
    }
}
