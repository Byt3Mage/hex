//! Control flow: `if`, `match`, `while`, `loop`, `for`, `break`,
//! `continue`, `return`, `try` and `catch`.
//!
//! Branches write their value to the same destination and meet in a join
//! block. A jump that leaves (`break`, `continue`, `return`) finishes the
//! current block; anything after it lands in a block nothing reaches.
//!
//! `for` iterates the built-in iterables the checker allows:
//!
//! - an integer or `char` range, counting up. `a..b` stops before `b`,
//!   `a..=b` stops after `b` without stepping past it, and `a..` traps on
//!   overflow like any other integer arithmetic. A `char` range counts in
//!   `u32` and skips the surrogates, which are not characters;
//! - an array by value, moving each element out in order;
//! - a reference to an array, a slice or a `Vec`, giving a reference to
//!   each element. The slice and its length are taken once, before the
//!   first step, so a `Vec` that grows inside the loop is not revisited.
//!
//! `try e` asks `Try::branch(e)` for a `ControlFlow`: its `proceed` payload
//! is the value, and its `exit` payload is returned through
//! `FromResidual::from_residual`. `e catch handler` runs the handler with
//! the `exit` payload instead of returning it.

use super::{LoopScope, Lowerer};
use crate::{
    mir::{
        body::{BlockId, Local},
        builder::Builder,
        instance,
        operand::{Const, Operand},
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{BinOp, Callee, Rvalue, Terminator},
        tables::traps::Trap,
        types,
    },
    sema::{
        coerce::{Coercion, Pointee},
        tables::{casts::Cast, intrinsics::Intrinsic},
        thir::Iteration,
        ty::{Arg, Field, Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    // ---------------------------------------------------------------------
    // Branches

    /// Tests an `if` or `while` condition, continuing where it holds and
    /// jumping to `fail` where it does not. `let pattern = value` binds the
    /// pattern's names on the way.
    fn condition(&mut self, cond: Cond, fail: BlockId) {
        match cond {
            Cond::Expr(expr) => {
                let value = self.operand(expr);
                self.branch_or_fail(value, fail);
            }
            Cond::Let { pat, value, .. } => {
                let place = self.matched_place(value);
                let ty = self.final_ty(value);
                self.test(pat, place.clone(), ty, fail);
                self.bind(pat, place, ty);
            }
        }
    }

    pub(super) fn if_into(&mut self, dest: &Place, cond: Cond, then: &Block, otherwise: Option<ExprId>) {
        let (fail, join) = (self.b.body.add_block(), self.b.body.add_block());
        self.condition(cond, fail);
        self.block_into(dest, then);
        self.b.goto(join);
        self.b.switch_to(fail);
        match otherwise {
            Some(otherwise) => self.expr_into(dest, otherwise),
            None => self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void))),
        }
        self.b.goto(join);
    }

    pub(super) fn match_into(&mut self, dest: &Place, scrutinee: ExprId, arms: &[MatchArm]) {
        let place = self.matched_place(scrutinee);
        let ty = self.final_ty(scrutinee);
        let join = self.b.body.add_block();
        for arm in arms {
            let next = self.b.body.add_block();
            self.b.span = arm.span;
            self.test(arm.pat, place.clone(), ty, next);
            self.bind(arm.pat, place.clone(), ty);
            if let Some(guard) = arm.guard {
                let holds = self.operand(guard);
                self.branch_or_fail(holds, next);
            }
            self.expr_into(dest, arm.body);
            self.b.goto(join);
            self.b.switch_to(next);
        }
        // The checker proved the arms exhaustive.
        self.b.terminate(Terminator::Unreachable);
        self.b.switch_to(join);
    }

    // ---------------------------------------------------------------------
    // Loops

    pub(super) fn while_into(&mut self, dest: &Place, expr: ExprId, cond: Cond, body: &Block) {
        let (head, exit) = (self.b.body.add_block(), self.b.body.add_block());
        self.b.goto(head);
        self.condition(cond, exit);
        self.loop_body(expr, body, exit, head, None);
        self.b.goto(head);
        self.b.switch_to(exit);
        self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
    }

    pub(super) fn loop_into(&mut self, dest: &Place, expr: ExprId, body: &Block) {
        let (head, exit) = (self.b.body.add_block(), self.b.body.add_block());
        self.b.goto(head);
        self.loop_body(expr, body, exit, head, Some(dest.clone()));
        self.b.goto(head);
        self.b.switch_to(exit);
    }

    /// Runs a loop's body with `break` going to `exit` and `continue` to
    /// `next`.
    fn loop_body(&mut self, expr: ExprId, body: &Block, exit: BlockId, next: BlockId, value: Option<Place>) {
        self.loops
            .push(LoopScope { expr, break_to: exit, continue_to: next, value });
        let void = self.prim(Prim::Void);
        let ignored = self.b.temp(void);
        self.block_into(&ignored, body);
        self.loops.pop();
    }

    pub(super) fn for_into(&mut self, dest: &Place, expr: ExprId, pat: PatId, iter: ExprId, body: &Block) {
        match self.t().loops[&expr] {
            Iteration::Range => self.for_range(expr, pat, iter, body),
            Iteration::Array => {
                let ty = self.final_ty(iter);
                let array = self.b.temp(ty);
                self.expr_into(&array, iter);
                let TyKind::Array(elem, _) = *self.db.types.kind(ty) else { unreachable!("iterates an array") };
                self.for_elements(expr, pat, body, array, elem, None);
            }
            Iteration::Elements { mutable } => {
                let reference = self.operand(iter);
                let ref_ty = self.final_ty(iter);
                let TyKind::Ref { to, .. } = *self.db.types.kind(ref_ty) else {
                    unreachable!("iterates a reference")
                };
                let elem = types::element(self.db, to).expect("iterates an array, a slice or a `Vec`");
                let slice_ty = self.db.types.intern(TyKind::Slice(elem));
                let slice_ref = self.db.types.intern(TyKind::Ref { mutable, to: slice_ty });
                let pointee = match self.db.types.kind(to) {
                    TyKind::Slice(_) => Pointee::Same,
                    TyKind::Array(..) => Pointee::ArrayToSlice,
                    _ => Pointee::VecToSlice,
                };
                let slice = match pointee {
                    Pointee::Same => self.b.temp_of(slice_ref, Rvalue::Use(reference)),
                    _ => {
                        let coercion = Coercion::Ref { to_shared: false, pointee };
                        self.b
                            .temp_of(slice_ref, Rvalue::Coerce(coercion, reference, slice_ref))
                    }
                };
                self.for_elements(expr, pat, body, slice.project(Proj::Deref), elem, Some(mutable));
            }
        }
        self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
    }

    /// Visits each element of the array or slice at `items`: moved out, or
    /// by reference when `borrow` says whether `&mut`.
    fn for_elements(&mut self, expr: ExprId, pat: PatId, body: &Block, items: Place, elem: TyId, borrow: Option<bool>) {
        let (int, bool_ty) = (self.prim(Prim::I64), self.prim(Prim::Bool));
        let len = Operand::Copy(self.b.temp_of(int, Rvalue::Len(items.clone())));
        let zero = Builder::int(self.db, 0);
        let index = self.b.temp_of(int, Rvalue::Use(zero));
        let at = index.as_local().expect("a temporary is a bare local");
        let (head, step, exit) = (
            self.b.body.add_block(),
            self.b.body.add_block(),
            self.b.body.add_block(),
        );
        self.b.goto(head);
        let more = Operand::Copy(
            self.b
                .temp_of(bool_ty, Rvalue::Binary(BinOp::Lt, Operand::Copy(index.clone()), len)),
        );
        self.branch_or_fail(more, exit);
        let element = items.project(Proj::Index(at));
        let (value, value_ty) = match borrow {
            None => (Rvalue::Use(self.read(element, elem)), elem),
            Some(mutable) => {
                let ty = self.db.types.intern(TyKind::Ref { mutable, to: elem });
                (Rvalue::Ref { mutable, place: element }, ty)
            }
        };
        let item = self.b.temp_of(value_ty, value);
        self.bind(pat, item, value_ty);
        self.loop_body(expr, body, exit, step, None);
        self.b.goto(step);
        let one = Builder::int(self.db, 1);
        self.b
            .assign(index.clone(), Rvalue::Binary(BinOp::Add, Operand::Copy(index), one));
        self.b.goto(head);
        self.b.switch_to(exit);
    }

    /// `for x in a..b`, `a..=b` or `a..` over integers or `char`.
    fn for_range(&mut self, expr: ExprId, pat: PatId, iter: ExprId, body: &Block) {
        let bool_ty = self.prim(Prim::Bool);
        let range = self.matched_place(iter);
        let range_ty = self.final_ty(iter);
        let TyKind::Named { def, args } = self.db.types.kind(range_ty).clone() else {
            unreachable!("a range struct")
        };
        let [Arg::Ty(elem)] = args[..] else { unreachable!("a range has one element type") };
        let is_char = *self.db.types.kind(elem) == TyKind::Prim(Prim::Char);
        let counter_ty = if is_char { self.prim(Prim::U32) } else { elem };
        let names = self.field_names(range_ty);
        let field = |lowerer: &mut Self, name: &str| {
            let name = lowerer.db.interner.intern(name);
            names.iter().position(|n| *n == Field::Named(name)).map(|i| i as u32)
        };
        let (start, end) = (field(self, "start"), field(self, "end"));
        let inclusive = Some(def) == self.db.core_item("RangeInclusive");
        let start = self.counter(
            range.project(Proj::Field(start.expect("ranges a `for` takes have a start"))),
            elem,
        );
        let counter = self.b.temp_of(counter_ty, Rvalue::Use(start));
        let end = end.map(|end| self.counter(range.project(Proj::Field(end)), elem));
        let (head, step, exit) = (
            self.b.body.add_block(),
            self.b.body.add_block(),
            self.b.body.add_block(),
        );
        // `a..=b` is empty when `a > b`; otherwise it runs at least once.
        if let (Some(end), true) = (&end, inclusive) {
            let fits = Rvalue::Binary(BinOp::Le, Operand::Copy(counter.clone()), end.clone());
            let fits = Operand::Copy(self.b.temp_of(bool_ty, fits));
            self.branch_or_fail(fits, exit);
        }
        self.b.goto(head);
        if let (Some(end), false) = (&end, inclusive) {
            let more = Rvalue::Binary(BinOp::Lt, Operand::Copy(counter.clone()), end.clone());
            let more = Operand::Copy(self.b.temp_of(bool_ty, more));
            self.branch_or_fail(more, exit);
        }
        let item = self.element_of(counter.clone(), elem, is_char);
        self.bind(pat, item, elem);
        self.loop_body(expr, body, exit, step, None);
        self.b.goto(step);
        if let (Some(end), true) = (&end, inclusive) {
            let last = Rvalue::Binary(BinOp::Ne, Operand::Copy(counter.clone()), end.clone());
            let last = Operand::Copy(self.b.temp_of(bool_ty, last));
            self.branch_or_fail(last, exit);
        }
        self.step(&counter, counter_ty, is_char, end.is_none());
        self.b.goto(head);
        self.b.switch_to(exit);
    }

    /// A range bound as the loop counts it: itself, or a `char`'s code
    /// point as `u32`.
    fn counter(&mut self, bound: Place, elem: TyId) -> Operand {
        if *self.db.types.kind(elem) != TyKind::Prim(Prim::Char) {
            return Operand::Copy(bound);
        }
        let u32_ty = self.prim(Prim::U32);
        let value = Rvalue::Cast(Cast::CharToInt, Operand::Copy(bound), u32_ty);
        Operand::Copy(self.b.temp_of(u32_ty, value))
    }

    /// The loop's current element from the counter.
    fn element_of(&mut self, counter: Place, elem: TyId, is_char: bool) -> Place {
        if !is_char {
            return self.b.temp_of(elem, Rvalue::Use(Operand::Copy(counter)));
        }
        let (bool_ty, optional) = (self.prim(Prim::Bool), self.db.types.intern(TyKind::Optional(elem)));
        let value = Rvalue::Intrinsic(Intrinsic::CharFromU32, Box::new([Operand::Copy(counter)]));
        let character = self.b.temp_of(optional, value);
        // Never `null`: the counter skips every value that is not a character.
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(character.clone())));
        self.b.check(present, true, Trap::NullUnwrap);
        self.b
            .temp_of(elem, Rvalue::Use(Operand::Copy(character.project(Proj::Present))))
    }

    /// Adds one to the counter. Without an end the step is checked, as
    /// integer arithmetic is; a `char` counter also skips the surrogates
    /// and stops past the last character.
    fn step(&mut self, counter: &Place, counter_ty: TyId, is_char: bool, unbounded: bool) {
        let bool_ty = self.prim(Prim::Bool);
        let one = Operand::Const(Const::Scalar { ty: counter_ty, bits: 1 });
        let current = Operand::Copy(counter.clone());
        if unbounded && !is_char {
            let overflows = Rvalue::Overflows(BinOp::Add, current.clone(), one.clone());
            let overflows = Operand::Copy(self.b.temp_of(bool_ty, overflows));
            self.b.check(overflows, false, Trap::Overflow);
        }
        self.b.assign(counter.clone(), Rvalue::Binary(BinOp::Add, current, one));
        if !is_char {
            return;
        }
        let surrogate = Builder::scalar(self.db, Prim::U32, 0xD800);
        let at_surrogate = Rvalue::Binary(BinOp::Eq, Operand::Copy(counter.clone()), surrogate);
        let at_surrogate = Operand::Copy(self.b.temp_of(bool_ty, at_surrogate));
        let after = self.b.body.add_block();
        let (_, not_surrogate) = self.b.branch(at_surrogate);
        let past = Builder::scalar(self.db, Prim::U32, 0xE000);
        self.b.assign(counter.clone(), Rvalue::Use(past));
        self.b.goto(after);
        self.b.switch_to(not_surrogate);
        self.b.goto(after);
        if unbounded {
            let limit = Builder::scalar(self.db, Prim::U32, 0x11_0000);
            let fits = Rvalue::Binary(BinOp::Lt, Operand::Copy(counter.clone()), limit);
            let fits = Operand::Copy(self.b.temp_of(bool_ty, fits));
            self.b.check(fits, true, Trap::Overflow);
        }
    }

    // ---------------------------------------------------------------------
    // Jumps

    fn scope(&self, expr: ExprId) -> &LoopScope {
        let target = self.res.labels[&expr];
        self.loops
            .iter()
            .rev()
            .find(|scope| scope.expr == target)
            .expect("a jump targets an enclosing loop")
    }

    pub(super) fn break_expr(&mut self, expr: ExprId, value: Option<ExprId>) {
        let (exit, slot) = {
            let scope = self.scope(expr);
            (scope.break_to, scope.value.clone())
        };
        match (value, slot) {
            (Some(value), Some(slot)) => self.expr_into(&slot, value),
            (None, Some(slot)) => self.b.assign(slot, Rvalue::Use(Operand::Const(Const::Void))),
            (Some(_), None) => unreachable!("only `loop` breaks with a value"),
            (None, None) => {}
        }
        self.b.terminate(Terminator::Goto(exit));
    }

    pub(super) fn continue_expr(&mut self, expr: ExprId) {
        let next = self.scope(expr).continue_to;
        self.b.terminate(Terminator::Goto(next));
    }

    pub(super) fn return_expr(&mut self, value: Option<ExprId>) {
        let ret = Place::local(Local::RETURN);
        match value {
            Some(value) => self.expr_into(&ret, value),
            None => self.b.assign(ret, Rvalue::Use(Operand::Const(Const::Void))),
        }
        self.b.terminate(Terminator::Return);
    }

    // ---------------------------------------------------------------------
    // `try` and `catch`

    /// Calls `Try::branch` on the value of `expr` and tests the result:
    /// continues where it proceeds, and gives the place of the
    /// `ControlFlow`, the positions of its `proceed` and `exit` variants,
    /// and the block taken where it exits.
    fn branch(&mut self, expr: ExprId) -> (Place, u32, u32, BlockId) {
        let (u32_ty, bool_ty) = (self.prim(Prim::U32), self.prim(Prim::Bool));
        let ty = self.final_ty(expr);
        let value = self.operand(expr);
        let method = resolve::core_method(self.db, "Try", "branch");
        let Resolved::Fn(branch) = resolve::trait_method(self.db, method, ty, &[], &[]) else {
            unreachable!("`Try` is implemented in Hexlang")
        };
        let flow_ty = instance::signature(self.db, branch).1;
        let flow = self
            .b
            .temp_of(flow_ty, Rvalue::Call(Callee::Fn(branch), Box::new([value])));
        let names = self.field_names(flow_ty);
        let proceed = self.db.interner.intern("proceed");
        let proceed = names
            .iter()
            .position(|n| *n == Field::Named(proceed))
            .expect("ControlFlow has `proceed`") as u32;
        let exit = 1 - proceed;
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(flow.clone())));
        let wanted = Builder::scalar(self.db, Prim::U32, u64::from(proceed));
        let proceeds = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)));
        let (_, exits) = self.b.branch(proceeds);
        (flow, proceed, exit, exits)
    }

    /// Reads payload `index` of the `ControlFlow` at `flow`.
    fn payload(&mut self, flow: &Place, index: u32) -> (Operand, TyId) {
        let place = flow.project(Proj::Payload(index));
        let ty = self.place_ty(&place);
        (self.read(place, ty), ty)
    }

    /// `try e`.
    pub(super) fn try_into(&mut self, dest: &Place, expr: ExprId) {
        let (flow, proceed, exit, exits) = self.branch(expr);
        let proceeds = self.b.block;
        self.b.switch_to(exits);
        let (residual, residual_ty) = self.payload(&flow, exit);
        let ret_ty = self.b.body.local(Local::RETURN).ty;
        let method = resolve::core_method(self.db, "FromResidual", "from_residual");
        let resolved = resolve::trait_method(self.db, method, ret_ty, &[Arg::Ty(residual_ty)], &[]);
        let Resolved::Fn(from_residual) = resolved else {
            unreachable!("`FromResidual` is implemented in Hexlang")
        };
        let call = Rvalue::Call(Callee::Fn(from_residual), Box::new([residual]));
        self.b.assign(Place::local(Local::RETURN), call);
        self.b.terminate(Terminator::Return);
        self.b.switch_to(proceeds);
        let (value, _) = self.payload(&flow, proceed);
        self.b.assign(dest.clone(), Rvalue::Use(value));
    }

    /// `lhs catch |binding| handler`.
    pub(super) fn catch_into(&mut self, dest: &Place, lhs: ExprId, binding: Option<PatId>, handler: ExprId) {
        let (flow, proceed, exit, exits) = self.branch(lhs);
        let join = self.b.body.add_block();
        let (value, _) = self.payload(&flow, proceed);
        self.b.assign(dest.clone(), Rvalue::Use(value));
        self.b.goto(join);
        self.b.switch_to(exits);
        if let Some(binding) = binding {
            let place = flow.project(Proj::Payload(exit));
            let ty = self.place_ty(&place);
            self.bind(binding, place, ty);
        }
        self.expr_into(dest, handler);
        self.b.goto(join);
    }
}
