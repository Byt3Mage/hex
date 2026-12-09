//! Control flow: `if`, `match`, loops, `break`, `continue`, `return`,
//! `try` and `catch`.
//!
//! Branches write their value to the same destination and meet in a join
//! block. A jump that leaves (`break`, `continue`, `return`) finishes the
//! current block; anything after it lands in a block nothing reaches.
//!
//! Every loop is a `Loop` node: its body, then its `next` part, and again,
//! until a `break`. The checker desugared `while`, `for` and `comptime for`
//! into such loops.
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
        operand::Operand,
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{BinOp, Callee, Rvalue, Terminator},
    },
    sema::{
        thir::{LoopId, TArm, TExprId, TExprKind, TPatId},
        ty::{Arg, Field, List, Prim, TyId},
    },
};

impl Lowerer<'_> {
    // ---------------------------------------------------------------------
    // Branches

    /// Tests an `if` condition, continuing where it holds and jumping to
    /// `fail` where it does not. `let pattern = value` binds the pattern's
    /// names on the way.
    pub(super) fn condition(&mut self, cond: TExprId, fail: BlockId) {
        match self.thir[cond].kind {
            TExprKind::LetCond { pat, value } => {
                let place = self.matched_place(value);
                self.test(pat, place, fail);
                self.bind(pat, place);
            }
            _ => {
                let value = self.operand(cond);
                self.branch_or_fail(value, fail);
            }
        }
    }

    pub(super) fn if_into(&mut self, dest: &Place, cond: TExprId, then: TExprId, otherwise: Option<TExprId>) {
        let (fail, join) = (self.b.body.add_block(), self.b.body.add_block());
        self.condition(cond, fail);
        self.expr_into(dest, then);
        self.b.goto(join);
        self.b.switch_to(fail);
        match otherwise {
            Some(otherwise) => self.expr_into(dest, otherwise),
            None => self.assign_void(dest),
        }
        self.b.goto(join);
    }

    pub(super) fn match_into(&mut self, dest: &Place, scrutinee: TExprId, arms: &[TArm]) {
        let place = self.matched_place(scrutinee);
        let join = self.b.body.add_block();
        for arm in arms {
            let next = self.b.body.add_block();
            self.b.span = arm.span;
            self.test(arm.pat, place, next);
            self.bind(arm.pat, place);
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

    /// Loop `id`: `body`, then `next`, and again, until a `break`, which
    /// writes the loop's value to `dest`. `continue` goes to `next`.
    pub(super) fn loop_into(&mut self, dest: &Place, id: LoopId, body: TExprId, next: Option<TExprId>) {
        let (head, exit) = (self.b.body.add_block(), self.b.body.add_block());
        let step = match next {
            Some(_) => self.b.body.add_block(),
            None => head,
        };
        let defers = self.defers.len();
        self.loops.insert(
            id,
            LoopScope {
                break_to: exit,
                continue_to: step,
                value: *dest,
                defers,
            },
        );
        self.b.goto(head);
        self.effect(body);
        if let Some(next) = next {
            self.b.goto(step);
            self.effect(next);
        }
        self.b.goto(head);
        self.loops.remove(&id);
        self.b.switch_to(exit);
    }

    // ---------------------------------------------------------------------
    // Jumps

    pub(super) fn break_into(&mut self, id: LoopId, value: Option<TExprId>) {
        let scope = self.loops[&id];
        match value {
            Some(value) => self.expr_into(&scope.value, value),
            // A plain `break` gives `void`, when that is the loop's value.
            None => {
                let void = self.prim(Prim::Void);
                if self.place_ty(&scope.value) == void {
                    self.assign_void(&scope.value);
                }
            }
        }
        self.run_defers(scope.defers);
        self.b.terminate(Terminator::Goto(scope.break_to));
    }

    pub(super) fn continue_into(&mut self, id: LoopId) {
        let scope = self.loops[&id];
        self.run_defers(scope.defers);
        self.b.terminate(Terminator::Goto(scope.continue_to));
    }

    pub(super) fn return_into(&mut self, value: Option<TExprId>) {
        let ret = Place::local(Local::RETURN);
        match value {
            Some(value) => self.expr_into(&ret, value),
            None => self.assign_void(&ret),
        }
        self.run_defers(0);
        self.b.terminate(Terminator::Return);
    }

    /// Lowers the pending `defer`s after the first `keep`, last first, for
    /// an exit that leaves their blocks. They stay pending for the other
    /// exits; each block drops its own when it ends.
    pub(super) fn run_defers(&mut self, keep: usize) {
        for index in (keep..self.defers.len()).rev() {
            let deferred = self.defers[index];
            // While a deferred expression runs, its own `defer` and those
            // after it are no longer pending.
            let rest = self.defers.split_off(index);
            self.b.span = self.thir[deferred].span;
            self.effect(deferred);
            self.defers.extend(rest);
        }
    }

    // ---------------------------------------------------------------------
    // `try` and `catch`

    /// Calls `Try::branch` on the value of `node` and tests the result:
    /// continues where it proceeds, and gives where it exits. Only an
    /// instance knows which `Try` implementation runs; without it, whether
    /// the value proceeds is a value only an instance knows too, so both
    /// ways stay in the graph.
    fn branch(&mut self, node: TExprId) -> Branch {
        let (u32_ty, bool_ty) = (self.prim(Prim::U32), self.prim(Prim::Bool));
        let ty = self.ty(node);
        let value = self.operand(node);
        let method = self.db.lang.try_.branch;
        let resolved = resolve::trait_method(self.db, method, ty, List::EMPTY, List::EMPTY);
        let branch = match self.known(resolved) {
            Some(Resolved::Fn(branch)) => branch,
            Some(_) => {
                self.unknown("`Try::branch` is not written in Hexlang");
                return self.unknown_branch(vec![value]);
            }
            None => return self.unknown_branch(vec![value]),
        };
        let flow_ty = instance::signature(self.db, branch).1;
        let flow = self
            .b
            .temp_of(flow_ty, Rvalue::Call(Callee::Fn(branch), Box::new([value])));
        let names = self.field_names(flow_ty);
        let proceed = self.db.interner.intern("proceed");
        let Some(proceed) = names.iter().position(|n| *n == Field::Named(proceed)) else {
            self.unknown("`ControlFlow` has no `proceed` variant");
            return self.unknown_branch(vec![Operand::Copy(flow)]);
        };
        // `ControlFlow` has two variants, `proceed` and `exit`.
        let proceed = proceed as u32;
        let exit = 1 - proceed;
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(flow)));
        let wanted = Builder::scalar(self.db, Prim::U32, u64::from(proceed));
        let proceeds = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)));
        let (_, exits) = self.b.branch(proceeds);
        Branch::Known { flow, proceed, exit, exits }
    }

    /// A branch whose `Try` implementation only an instance knows: whether
    /// it proceeds is a value only an instance knows, made from `operands`.
    fn unknown_branch(&mut self, operands: Vec<Operand>) -> Branch {
        let bool_ty = self.prim(Prim::Bool);
        let proceeds = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Abstract(operands.into())));
        let (_, exits) = self.b.branch(proceeds);
        Branch::Unknown { exits }
    }

    /// Reads payload `index` of the `ControlFlow` at `flow`.
    fn payload(&mut self, flow: &Place, index: u32) -> (Operand, TyId) {
        let place = self.project(*flow, Proj::Payload(index));
        let ty = self.place_ty(&place);
        (self.read(place, ty), ty)
    }

    /// `try e`.
    pub(super) fn try_into(&mut self, dest: &Place, value: TExprId) {
        let branch = self.branch(value);
        let proceeds = self.b.block;
        self.b.switch_to(branch.exits());
        let ret = Place::local(Local::RETURN);
        match branch {
            Branch::Known { flow, exit, .. } => {
                let (residual, residual_ty) = self.payload(&flow, exit);
                let ret_ty = self.b.body.local(Local::RETURN).ty;
                let method = self.db.lang.from_residual.method;
                let trait_args = self.db.types.intern_list(&[Arg::Ty(residual_ty)]);
                let resolved = resolve::trait_method(self.db, method, ret_ty, trait_args, List::EMPTY);
                match self.known(resolved) {
                    Some(Resolved::Fn(from_residual)) => {
                        let call = Rvalue::Call(Callee::Fn(from_residual), Box::new([residual]));
                        self.b.assign(ret, call);
                    }
                    Some(_) => {
                        self.unknown("`FromResidual::from_residual` is not written in Hexlang");
                        self.abstract_into(&ret, vec![residual]);
                    }
                    None => self.abstract_into(&ret, vec![residual]),
                }
            }
            Branch::Unknown { .. } => self.abstract_into(&ret, Vec::new()),
        }
        self.run_defers(0);
        self.b.terminate(Terminator::Return);
        self.b.switch_to(proceeds);
        match branch {
            Branch::Known { flow, proceed, .. } => {
                let (value, _) = self.payload(&flow, proceed);
                self.b.assign(*dest, Rvalue::Use(value));
            }
            Branch::Unknown { .. } => self.abstract_into(dest, Vec::new()),
        }
    }

    /// `lhs catch |binding| handler`.
    pub(super) fn catch_into(&mut self, dest: &Place, lhs: TExprId, binding: Option<TPatId>, handler: TExprId) {
        let branch = self.branch(lhs);
        let join = self.b.body.add_block();
        match branch {
            Branch::Known { flow, proceed, .. } => {
                let (value, _) = self.payload(&flow, proceed);
                self.b.assign(*dest, Rvalue::Use(value));
            }
            Branch::Unknown { .. } => self.abstract_into(dest, Vec::new()),
        }
        self.b.goto(join);
        self.b.switch_to(branch.exits());
        if let Some(binding) = binding {
            let place = match branch {
                Branch::Known { flow, exit, .. } => self.project(flow, Proj::Payload(exit)),
                Branch::Unknown { .. } => {
                    let ty = self.pat_ty(binding);
                    self.b.temp_of(ty, Rvalue::Abstract(Box::new([])))
                }
            };
            self.bind(binding, place);
        }
        self.expr_into(dest, handler);
        self.b.goto(join);
    }
}

/// How `try` and `catch` test a value (see `Lowerer::branch`). The code
/// continues in the block where the value proceeds.
#[derive(Clone, Copy)]
enum Branch {
    /// `Try::branch` gave the `ControlFlow` at `flow`, whose variants
    /// `proceed` and `exit` hold the value and the residual; `exits` is
    /// the block taken where it exits.
    Known {
        flow: Place,
        proceed: u32,
        exit: u32,
        exits: BlockId,
    },
    /// Only an instance knows the `Try` implementation; `exits` is the
    /// block taken where the value does not proceed.
    Unknown { exits: BlockId },
}

impl Branch {
    /// The block taken where the value exits.
    fn exits(self) -> BlockId {
        match self {
            Branch::Known { exits, .. } | Branch::Unknown { exits } => exits,
        }
    }
}
