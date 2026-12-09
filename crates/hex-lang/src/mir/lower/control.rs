//! Control flow: `if`, `match`, loops, `break`, `continue`, `return`,
//! `try` and `catch`.
//!
//! Branches write their value to the same destination and meet after the
//! branch (`Structured`). A jump that leaves (`break`, `continue`,
//! `return`) ends the open block; nothing after it runs, and nothing after
//! it is written.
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
        body::Local,
        builder::{Builder, LeavingTerm, Structured, Target},
        instance,
        operand::Operand,
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{BinOp, Callee, Rvalue},
    },
    sema::{
        thir::{LoopId, TArm, TExprId, TExprKind, TPatId},
        ty::{Arg, List, Prim, TyId},
    },
};

impl Lowerer<'_> {
    // ---------------------------------------------------------------------
    // Branches

    /// Tests an `if` condition, continuing where it holds and jumping to
    /// `fail` where it does not. `let pattern = value` binds the pattern's
    /// names on the way.
    pub(super) fn condition(&mut self, cond: TExprId, fail: Target) {
        match self.thir[cond].kind {
            TExprKind::LetCond { pat, value } => {
                let place = self.matched_place(value);
                self.test(pat, place, fail);
                self.bind(pat, place);
            }
            _ => {
                let value = self.operand(cond);
                self.require(value, true, fail);
            }
        }
    }

    pub(super) fn if_into(&mut self, dest: &Place, cond: TExprId, then: TExprId, otherwise: Option<TExprId>) {
        self.either(
            |this, fail| {
                this.condition(cond, fail);
                this.expr_into(dest, then);
            },
            |this| match otherwise {
                Some(otherwise) => this.expr_into(dest, otherwise),
                None => this.assign_void(dest),
            },
        );
    }

    pub(super) fn match_into(&mut self, dest: &Place, scrutinee: TExprId, arms: &[TArm]) {
        let place = self.matched_place(scrutinee);
        self.alternatives(
            arms,
            |this, arm, next| {
                this.b.span = arm.span;
                this.test(arm.pat, place, next);
                this.bind(arm.pat, place);
                if let Some(guard) = arm.guard {
                    let holds = this.operand(guard);
                    this.require(holds, true, next);
                }
                this.expr_into(dest, arm.body);
            },
            // The checker proved the arms exhaustive.
            |this| this.b.end(LeavingTerm::Unreachable),
        );
    }

    // ---------------------------------------------------------------------
    // Loops

    /// Loop `id`: `body`, then `next`, and again, until a `break`, which
    /// writes the loop's value to `dest`. `continue` goes to `next`.
    pub(super) fn loop_into(&mut self, dest: &Place, id: LoopId, body: TExprId, next: Option<TExprId>) {
        let defers = self.defers.len();
        self.forward(|this, exit| {
            this.repeat(|this, head| match next {
                Some(next) => {
                    this.forward(|this, step| {
                        let scope = LoopScope {
                            break_to: exit,
                            continue_to: step,
                            value: *dest,
                            defers,
                        };
                        this.loops.insert(id, scope);
                        this.effect(body);
                    });
                    this.effect(next);
                }
                None => {
                    let scope = LoopScope {
                        break_to: exit,
                        continue_to: head,
                        value: *dest,
                        defers,
                    };
                    this.loops.insert(id, scope);
                    this.effect(body);
                }
            });
        });
        self.loops.remove(&id);
    }

    // ---------------------------------------------------------------------
    // Jumps

    /// The scope of loop `id`, which the checker lets `break` and
    /// `continue` name only from inside it, in the same body.
    fn loop_scope(&mut self, id: LoopId) -> Option<LoopScope> {
        let scope = self.loops.get(&id).copied();
        if scope.is_none() {
            self.malformed("a jump names a loop it is not inside");
        }
        scope
    }

    pub(super) fn break_into(&mut self, id: LoopId, value: Option<TExprId>) {
        let Some(scope) = self.loop_scope(id) else { return };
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
        self.b.jump(scope.break_to);
    }

    pub(super) fn continue_into(&mut self, id: LoopId) {
        let Some(scope) = self.loop_scope(id) else { return };
        self.run_defers(scope.defers);
        self.b.jump(scope.continue_to);
    }

    pub(super) fn return_into(&mut self, value: Option<TExprId>) {
        let ret = Place::local(Local::RETURN);
        match value {
            Some(value) => self.expr_into(&ret, value),
            None => self.assign_void(&ret),
        }
        self.run_defers(0);
        self.b.end(LeavingTerm::Return);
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

    /// Calls `Try::branch` on the value of `node`, giving the `ControlFlow`
    /// and whether it proceeds. Only an instance knows which `Try`
    /// implementation runs; without it, whether the value proceeds is a
    /// value only an instance knows too, so both ways stay in the graph.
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
        // `ControlFlow` has the two variants `proceed` and `exit`, checked
        // when the database is made (`lang`).
        let (proceed, exit) = (self.db.lang.control_flow.proceed, self.db.lang.control_flow.exit);
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(flow)));
        let wanted = Builder::scalar(self.db, Prim::U32, u64::from(proceed));
        let proceeds = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)));
        Branch {
            proceeds,
            flow: Some(Flow { place: flow, proceed, exit }),
        }
    }

    /// A branch whose `Try` implementation only an instance knows: whether
    /// it proceeds is a value only an instance knows, made from `operands`.
    fn unknown_branch(&mut self, operands: Vec<Operand>) -> Branch {
        let bool_ty = self.prim(Prim::Bool);
        let proceeds = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Abstract(operands.into())));
        Branch { proceeds, flow: None }
    }

    /// Reads payload `index` of the `ControlFlow` at `flow`.
    fn payload(&mut self, flow: &Place, index: u32) -> (Operand, TyId) {
        let place = self.project(*flow, Proj::Payload(index));
        let ty = self.place_ty(&place);
        (self.read(place, ty), ty)
    }

    /// Writes the value a `ControlFlow` that proceeds holds to `dest`.
    fn proceed_into(&mut self, dest: &Place, flow: Option<Flow>) {
        match flow {
            Some(flow) => {
                let (value, _) = self.payload(&flow.place, flow.proceed);
                self.b.assign(*dest, Rvalue::Use(value));
            }
            None => self.abstract_into(dest, Vec::new()),
        }
    }

    /// `try e`.
    pub(super) fn try_into(&mut self, dest: &Place, value: TExprId) {
        let Branch { proceeds, flow } = self.branch(value);
        self.either(
            |this, exits| {
                this.require(proceeds, true, exits);
                this.proceed_into(dest, flow);
            },
            |this| {
                let ret = Place::local(Local::RETURN);
                match flow {
                    Some(flow) => {
                        let (residual, residual_ty) = this.payload(&flow.place, flow.exit);
                        let ret_ty = this.b.body.local(Local::RETURN).ty;
                        let method = this.db.lang.from_residual.method;
                        let trait_args = this.db.types.intern_list(&[Arg::Ty(residual_ty)]);
                        let resolved = resolve::trait_method(this.db, method, ret_ty, trait_args, List::EMPTY);
                        match this.known(resolved) {
                            Some(Resolved::Fn(from_residual)) => {
                                let call = Rvalue::Call(Callee::Fn(from_residual), Box::new([residual]));
                                this.b.assign(ret, call);
                            }
                            Some(_) => {
                                this.unknown("`FromResidual::from_residual` is not written in Hexlang");
                                this.abstract_into(&ret, vec![residual]);
                            }
                            None => this.abstract_into(&ret, vec![residual]),
                        }
                    }
                    None => this.abstract_into(&ret, Vec::new()),
                }
                this.run_defers(0);
                this.b.end(LeavingTerm::Return);
            },
        );
    }

    /// `lhs catch |binding| handler`.
    pub(super) fn catch_into(&mut self, dest: &Place, lhs: TExprId, binding: Option<TPatId>, handler: TExprId) {
        let Branch { proceeds, flow } = self.branch(lhs);
        self.either(
            |this, exits| {
                this.require(proceeds, true, exits);
                this.proceed_into(dest, flow);
            },
            |this| {
                if let Some(binding) = binding {
                    let place = match flow {
                        Some(flow) => this.project(flow.place, Proj::Payload(flow.exit)),
                        None => {
                            let ty = this.pat_ty(binding);
                            this.b.temp_of(ty, Rvalue::Abstract(Box::new([])))
                        }
                    };
                    this.bind(binding, place);
                }
                this.expr_into(dest, handler);
            },
        );
    }
}

/// How `try` and `catch` test a value (see `Lowerer::branch`): whether it
/// proceeds, and the `ControlFlow` `Try::branch` gave, when this body knows
/// which `Try` implementation runs.
struct Branch {
    proceeds: Operand,
    flow: Option<Flow>,
}

/// The `ControlFlow` at `place`, whose variants `proceed` and `exit` hold
/// the value and the residual.
#[derive(Clone, Copy)]
struct Flow {
    place: Place,
    proceed: u32,
    exit: u32,
}
