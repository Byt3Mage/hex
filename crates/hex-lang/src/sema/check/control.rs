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
//! - `for` over a range counts with a local of the checker's own: the
//!   range's start, then one more each time, until its end. A `char` range
//!   counts code points as `u32` and skips the surrogates.
//! - `for` over an array or the elements behind a reference indexes with
//!   a counter from `0` up to the length, without bounds checks. The
//!   elements behind a reference are viewed as a slice, taken once with
//!   its length before the first step, so a `vec` that changes inside the
//!   loop is not revisited.
//!
//! `continue` goes on with a loop's `next` part, the step of a `for`.

use super::{Checker, Decision, Jump, LoopTarget};
use crate::{
    resolve::DefKind,
    sema::{
        coerce::{Coercion, Pointee},
        errors::SemaErrorKind,
        items,
        tables::{casts::Cast, intrinsics::Intrinsic, traps::Trap},
        thir::{Callee, LoopId, TArm, TExprId, TExprKind, TLocal, TPatId, TStmt},
        ty::{Arg, Field, List, Prim, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span},
};

/// What `for` iterates over.
#[derive(Clone, Copy, Debug)]
enum Iteration {
    /// A `Range`, `RangeInclusive` or `RangeFrom` of integers or `char`s.
    Range { def: crate::resolve::DefId, elem: TyId },
    /// An array, by value: its elements are moved or copied out.
    Array { elem: TyId },
    /// The elements behind a reference to an array, a slice or a `vec`,
    /// each borrowed as the reference is.
    Elements { elem: TyId, mutable: bool },
}

impl Iteration {
    /// The type of each element the loop binds.
    fn item(self, checker: &mut Checker) -> TyId {
        match self {
            Iteration::Range { elem, .. } | Iteration::Array { elem } => elem,
            Iteration::Elements { elem, mutable } => checker.intern(TyKind::Ref { mutable, to: elem }),
        }
    }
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

    /// `if cond { then } else { break }`: runs `then` while `cond` holds,
    /// and leaves loop `id` otherwise.
    fn guarded(&mut self, cond: TExprId, then: TExprId, id: LoopId) -> TExprId {
        let span = self.out[cond].span;
        let then = self.as_void(then);
        let otherwise = Some(self.break_node(id, span));
        let void = self.prim(Prim::Void);
        self.node(TExprKind::If { cond, then, otherwise }, void, span)
    }

    /// `nodes` run in order, the last one's value being the block's.
    fn sequence(&mut self, nodes: &[TExprId]) -> TExprId {
        let (&last, rest) = nodes.split_last().expect("a sequence runs something");
        if rest.is_empty() {
            return last;
        }
        let stmts: Vec<TStmt> = rest.iter().map(|&node| TStmt::Expr(node)).collect();
        self.block_node(&stmts, last)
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
        let iter_node = self.expr(iter, None);
        let iter_ty = self.ty_of(iter_node);
        let iteration = self.iteration(iter, iter_ty);
        let item_ty = match iteration {
            Some(iteration) => iteration.item(self),
            None => TyId::ERROR,
        };
        let pat = self.pattern(pat, item_ty);
        self.decisions.push(Decision::Irrefutable(pat));
        let void = self.prim(Prim::Void);
        let body = self.block(body, Some(void));
        let Some(iteration) = iteration else {
            return self.error_node(span);
        };
        // The iterated value is read once, into a local of the checker's own.
        let (bind_iter, iterated) = self.bind_temp(iter_node);
        let mut stmts = vec![bind_iter];
        let looped = match iteration {
            Iteration::Range { def, elem } => self.range_loop(id, iterated, def, elem, pat, body, &mut stmts, span),
            Iteration::Array { .. } => {
                let base = self.local_node(iterated, span);
                self.index_loop(id, base, None, pat, body, &mut stmts, span)
            }
            Iteration::Elements { elem, mutable } => {
                // The elements as a slice, taken once.
                let reference = self.local_node(iterated, span);
                let view = self.slice_view(reference, elem, mutable);
                let (bind_view, view) = self.bind_temp(view);
                stmts.push(bind_view);
                let reference = self.local_node(view, span);
                let base = self.derefs(reference, 1);
                self.index_loop(id, base, Some(mutable), pat, body, &mut stmts, span)
            }
        };
        let stmts = self.list(&stmts);
        self.node(TExprKind::Block { stmts, tail: Some(looped) }, void, span)
    }

    /// The loop over the elements of `base`, an array place by value, or a
    /// slice place, each borrowed with the given mutability. Pushes the
    /// declarations of the length and the counter to `stmts`.
    #[allow(clippy::too_many_arguments)]
    fn index_loop(
        &mut self,
        id: LoopId,
        base: TExprId,
        borrow: Option<bool>,
        pat: TPatId,
        body: TExprId,
        stmts: &mut Vec<TStmt>,
        span: Span,
    ) -> TExprId {
        let (int, bool_ty) = (self.prim(Prim::I64), self.prim(Prim::Bool));
        let length = self.node(TExprKind::Len(base), int, span);
        let (declare, length) = self.bind_temp(length);
        stmts.push(declare);
        let zero = self.int_node(0, int, span);
        let (declare, counter) = self.counter(zero);
        stmts.push(declare);
        // `if i < len { let pat = base[i]; body } else { break }`, or
        // `&base[i]`, which fits by the test.
        let i = self.local_node(counter, span);
        let len = self.local_node(length, span);
        let more = self.node(TExprKind::Compare { op: BinOp::Lt, lhs: i, rhs: len }, bool_ty, span);
        let i = self.local_node(counter, span);
        let elem = self.out[pat].ty;
        let elem_ty = match borrow {
            Some(_) => match self.kind(elem) {
                TyKind::Ref { to, .. } => to,
                _ => TyId::ERROR,
            },
            None => elem,
        };
        let element = self.node(TExprKind::Index { base, index: i, checked: false }, elem_ty, span);
        let element = match borrow {
            Some(mutable) => self.node(TExprKind::Borrow { place: element, mutable }, elem, span),
            None => element,
        };
        let bind = TStmt::Let { pat, value: Some(element) };
        let looped = self.block_node(&[bind], body);
        let looped = self.guarded(more, looped, id);
        // `i = wrappingadd(i, 1)`: below the length, it cannot overflow.
        let step = self.step(counter, int, true, span);
        self.loop_node(id, looped, Some(step), span)
    }

    /// `reference`, a reference to an array, a slice or a `vec` of `elem`s,
    /// as a reference to a slice of them, as mutable as it was.
    fn slice_view(&mut self, reference: TExprId, elem: TyId, mutable: bool) -> TExprId {
        let ty = self.ty_of(reference);
        let pointee = match self.kind(ty) {
            TyKind::Ref { to, .. } => match self.kind(to) {
                TyKind::Array(..) => Pointee::ArrayToSlice,
                TyKind::Slice(_) => return reference,
                _ => Pointee::VecToSlice,
            },
            _ => return reference,
        };
        let span = self.out[reference].span;
        let slice = self.intern(TyKind::Slice(elem));
        let view = self.intern(TyKind::Ref { mutable, to: slice });
        let coercion = Coercion::Ref { to_shared: false, pointee };
        self.node(TExprKind::Coerce { value: reference, coercion }, view, span)
    }

    /// The loop over a range of integers or `char`s in the local `range`,
    /// of the core range type `def`. Pushes the counter's declaration, and
    /// the end's, to `stmts`.
    #[allow(clippy::too_many_arguments)]
    fn range_loop(
        &mut self,
        id: LoopId,
        range: TLocal,
        def: crate::resolve::DefId,
        elem: TyId,
        pat: TPatId,
        body: TExprId,
        stmts: &mut Vec<TStmt>,
        span: Span,
    ) -> TExprId {
        let is_char = self.kind(elem) == TyKind::Prim(Prim::Char);
        let counter_ty = match is_char {
            true => self.prim(Prim::U32),
            false => elem,
        };
        let inclusive = def == self.core("RangeInclusive");
        // `var c = range.start`, and `let e = range.end` when it has one.
        let start = self
            .range_bound(range, "start", elem, span)
            .expect("every range a `for` takes has a start");
        let (declare, counter) = self.counter(start);
        stmts.push(declare);
        let end = self.range_bound(range, "end", elem, span).map(|end| {
            let (declare, end) = self.bind_temp(end);
            stmts.push(declare);
            end
        });
        // `let pat = c`, or for a `char`, the character with that code
        // point, which the counter never makes a surrogate.
        let mut item = self.local_node(counter, span);
        if is_char {
            let optional = self.intern(TyKind::Optional(elem));
            let callee = Callee::Intrinsic { which: Intrinsic::CharFromU32, args: List::EMPTY };
            let args = self.list(&[item]);
            let character = self.node(TExprKind::Call { callee, args }, optional, span);
            item = self.node(TExprKind::Unwrap(character), elem, span);
        }
        let looped = self.block_node(&[TStmt::Let { pat, value: Some(item) }], body);
        // An exclusive range leaves before each element past its end.
        let looped = match (end, inclusive) {
            (Some(end), false) => {
                let more = self.compare_locals(BinOp::Lt, counter, end, span);
                self.guarded(more, looped, id)
            }
            _ => self.as_void(looped),
        };
        // The step. Without an end, it traps on overflow, as `+` does; with
        // one, it cannot overflow: an inclusive range leaves after its end,
        // before the step could go past it.
        let mut next = vec![self.step(counter, counter_ty, end.is_some() || is_char, span)];
        if is_char {
            self.skip_surrogates(counter, end.is_none(), &mut next, span);
        }
        let mut next = self.sequence(&next);
        if let (Some(end), true) = (end, inclusive) {
            let last = self.compare_locals(BinOp::Ne, counter, end, span);
            next = self.guarded(last, next, id);
        }
        let looped = self.loop_node(id, looped, Some(next), span);
        // `a..=b` is empty when `a > b`; otherwise it runs at least once.
        match (end, inclusive) {
            (Some(end), true) => {
                let fits = self.compare_locals(BinOp::Le, counter, end, span);
                let void = self.prim(Prim::Void);
                self.node(TExprKind::If { cond: fits, then: looped, otherwise: None }, void, span)
            }
            _ => looped,
        }
    }

    /// The `start` or `end` field of the range in `range`, as the loop
    /// counts it: itself, or a `char`'s code point as `u32`. `None` when
    /// the range has no such field.
    fn range_bound(&mut self, range: TLocal, name: &str, elem: TyId, span: Span) -> Option<TExprId> {
        let range_ty = self.out[range].ty;
        let TyKind::Named { def, .. } = self.kind(range_ty) else { return None };
        let name = self.db.interner.intern(name);
        let fields = match &self.db.adt(def).kind {
            items::AdtKind::Struct(fields) => fields.clone(),
            _ => return None,
        };
        let index = fields.iter().position(|(field, _)| *field == Field::Named(name))? as u32;
        let base = self.local_node(range, span);
        let bound = self.node(TExprKind::Field { base, index }, elem, span);
        if self.kind(elem) != TyKind::Prim(Prim::Char) {
            return Some(bound);
        }
        let u32_ty = self.prim(Prim::U32);
        Some(self.node(TExprKind::Cast { value: bound, cast: Cast::CharToInt }, u32_ty, span))
    }

    /// A counter of the checker's own, starting at `value`: a local that
    /// each step assigns.
    fn counter(&mut self, value: TExprId) -> (TStmt, TLocal) {
        let (declare, counter) = self.bind_temp(value);
        self.out[counter].mutable = true;
        (declare, counter)
    }

    /// `a op b` on the locals `a` and `b`, as a `bool`.
    fn compare_locals(&mut self, op: BinOp, a: TLocal, b: TLocal, span: Span) -> TExprId {
        let (lhs, rhs) = (self.local_node(a, span), self.local_node(b, span));
        let bool_ty = self.prim(Prim::Bool);
        self.node(TExprKind::Compare { op, lhs, rhs }, bool_ty, span)
    }

    /// `c = c + 1` on the counter `c` of type `ty`: wrapping when it is
    /// known not to overflow, and trapping on overflow otherwise.
    fn step(&mut self, counter: TLocal, ty: TyId, bounded: bool, span: Span) -> TExprId {
        let (current, one) = (self.local_node(counter, span), self.int_node(1, ty, span));
        let args = self.list(&[current, one]);
        let sum = match bounded {
            true => {
                let generic = self.db.types.intern_list(&[Arg::Ty(ty)]);
                let callee = Callee::Intrinsic { which: Intrinsic::WrappingAdd, args: generic };
                self.node(TExprKind::Call { callee, args }, ty, span)
            }
            false => {
                let kind = TExprKind::Binary {
                    op: BinOp::Add,
                    callee: Callee::Primitive,
                    lhs: current,
                    rhs: one,
                };
                self.node(kind, ty, span)
            }
        };
        self.assign_local(counter, sum, span)
    }

    /// `local = value`, as a `void`.
    fn assign_local(&mut self, local: TLocal, value: TExprId, span: Span) -> TExprId {
        let place = self.local_node(local, span);
        let void = self.prim(Prim::Void);
        self.node(TExprKind::Assign { place, value }, void, span)
    }

    /// After a `char` counter's step: `if c == 0xD800 { c = 0xE000 }`, and
    /// without an end, `if c < 0x110000 {} else { trap }`, past the last
    /// character.
    fn skip_surrogates(&mut self, counter: TLocal, unbounded: bool, next: &mut Vec<TExprId>, span: Span) {
        let (u32_ty, bool_ty, void) = (self.prim(Prim::U32), self.prim(Prim::Bool), self.prim(Prim::Void));
        let (c, surrogate) = (self.local_node(counter, span), self.int_node(0xD800, u32_ty, span));
        let at_surrogate = self.node(
            TExprKind::Compare { op: BinOp::Eq, lhs: c, rhs: surrogate },
            bool_ty,
            span,
        );
        let past = self.int_node(0xE000, u32_ty, span);
        let skip = self.assign_local(counter, past, span);
        let kind = TExprKind::If { cond: at_surrogate, then: skip, otherwise: None };
        next.push(self.node(kind, void, span));
        if unbounded {
            let (c, limit) = (self.local_node(counter, span), self.int_node(0x11_0000, u32_ty, span));
            let fits = self.node(TExprKind::Compare { op: BinOp::Lt, lhs: c, rhs: limit }, bool_ty, span);
            let then = self.void_node(span);
            let never = self.prim(Prim::Never);
            let trap = self.node(TExprKind::Trap(Trap::Overflow), never, span);
            let kind = TExprKind::If { cond: fits, then, otherwise: Some(trap) };
            next.push(self.node(kind, void, span));
        }
    }

    /// `node` as a `void` value: a block that runs it as a statement, when
    /// its type is something else.
    fn as_void(&mut self, node: TExprId) -> TExprId {
        let ty = self.ty_of(node);
        if self.kind(ty) == TyKind::Prim(Prim::Void) {
            return node;
        }
        let span = self.out[node].span;
        let void = self.void_node(span);
        self.block_node(&[TStmt::Expr(node)], void)
    }

    /// What `for` iterates over in a value of type `ty`. Only built-in
    /// iterables are allowed: ranges of integers or `char`, arrays by
    /// value, and references to arrays, slices and `vec(T)`.
    fn iteration(&mut self, iter: ExprId, ty: TyId) -> Option<Iteration> {
        let ranges = ["Range", "RangeInclusive", "RangeFrom"].map(|name| self.core(name));
        match self.kind(ty) {
            TyKind::Named { def, args } if ranges.contains(&def) => {
                let &[Arg::Ty(elem)] = self.db.types.list(args) else { return None };
                let steps = match self.kind(elem) {
                    TyKind::Prim(prim) => prim.is_int() || (prim == Prim::Char),
                    TyKind::Var(_, VarKind::Int) => true,
                    _ => false,
                };
                if steps {
                    return Some(Iteration::Range { def, elem });
                }
            }
            TyKind::Array(elem, _) => return Some(Iteration::Array { elem }),
            TyKind::Ref { mutable, to } => {
                let elem = match self.kind(to) {
                    TyKind::Array(elem, _) | TyKind::Slice(elem) => Some(elem),
                    TyKind::Named { def, args } if self.db.adt(def).attrs.intrinsic == Some(Intrinsic::Vec) => {
                        match self.db.types.list(args) {
                            &[Arg::Ty(elem)] => Some(elem),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(elem) = elem {
                    return Some(Iteration::Elements { elem, mutable });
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
            // A `break` outside a loop was reported by name resolution.
            if let Some(value) = value {
                self.expr(value, None);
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
            // A `continue` outside a loop was reported by name resolution.
            None => TExprKind::Error,
        };
        self.node_at(expr, kind, never)
    }

    pub(super) fn return_expr(&mut self, expr: ExprId, value: Option<ExprId>) -> TExprId {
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
