//! Code that runs at compile time inside a body, as the checker decided
//! it for this instance: a `comptime` value becomes its static data, a
//! `comptime if` becomes the branch it took, a `comptime for` becomes one
//! copy of its body per item, each lowered from its own frame (see
//! `thir`), and `T is type(...)` becomes a `bool` constant.
//!
//! Every value here was computed when the instance was checked
//! (`mir::instance::check`), so computing it again only reads the result.

use super::{LoopScope, Lowerer};
use crate::{
    comptime::statics::StaticId,
    mir::{
        builder::Builder,
        instance::{ComptimeExpr, Instance, Item},
        operand::{Const, Operand},
        place::Place,
        stmt::Rvalue,
    },
    sema::{
        thir::{Comptime, FrameId},
        traits,
        ty::{Prim, TyId},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// `comptime operand`.
    pub(super) fn comptime_into(&mut self, dest: &Place, operand: ExprId) {
        match self.t().comptime.get(&operand).cloned() {
            Some(Comptime::Value(key)) => {
                let value = self.computed(key);
                self.b
                    .assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Static(value))));
            }
            Some(Comptime::If(_)) => self.comptime_if_into(dest, operand),
            Some(Comptime::For(frames)) => self.comptime_for_into(dest, operand, &frames),
            Some(Comptime::Deferred) => unreachable!("an instance lowers from the body checked for it"),
            // In code that runs at compile time, `comptime` marks nothing.
            None => self.expr_into(dest, operand),
        }
    }

    /// The value of `key` for this instance.
    pub(super) fn computed(&mut self, key: ComptimeExpr) -> StaticId {
        let id = self
            .db
            .instances
            .intern(Instance { item: Item::Comptime(key), args: self.args.clone() });
        match self.db.const_eval(id).as_ref().clone() {
            Ok(value) => self.db.statics.intern(value),
            Err(error) => unreachable!("values are computed when the instance is checked: {error:?}"),
        }
    }

    /// The branch of the `comptime if` at `expr` that the checker took.
    fn comptime_if_into(&mut self, dest: &Place, expr: ExprId) {
        let parsed = self.parsed.clone();
        let ExprKind::If { then, otherwise, .. } = &parsed.ast[expr].kind else {
            unreachable!("a `comptime if` is an `if`")
        };
        let Some(Comptime::If(taken)) = self.t().comptime.get(&expr).cloned() else {
            unreachable!("the checker decided the branch")
        };
        match (taken, *otherwise) {
            (true, _) => self.block_into(dest, then),
            // An `else if` is comptime too.
            (false, Some(next)) if self.t().comptime.contains_key(&next) => self.comptime_if_into(dest, next),
            (false, Some(next)) => self.expr_into(dest, next),
            (false, None) => self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void))),
        }
    }

    /// The body of the `comptime for` at `expr` once per frame, in order.
    /// `break` leaves after the last copy and `continue` goes on to the
    /// next one.
    fn comptime_for_into(&mut self, dest: &Place, expr: ExprId, frames: &[FrameId]) {
        let parsed = self.parsed.clone();
        let ExprKind::For { body, .. } = &parsed.ast[expr].kind else {
            unreachable!("a `comptime for` is a `for`")
        };
        let void = self.prim(Prim::Void);
        let exit = self.b.body.add_block();
        for &frame in frames {
            let next = self.b.body.add_block();
            self.loops.push(LoopScope {
                expr,
                break_to: exit,
                continue_to: next,
                value: None,
            });
            let outer = std::mem::replace(&mut self.frame, frame);
            let ignored = self.b.temp(void);
            self.block_into(&ignored, body);
            self.frame = outer;
            self.loops.pop();
            self.b.goto(next);
        }
        self.b.goto(exit);
        self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
    }

    /// `ty is type(...)`: whether the instance's type implements every
    /// listed trait.
    pub(super) fn is_into(&mut self, dest: &Place, expr: ExprId) {
        let test = self.t().tests[&expr].clone();
        let ty = self.mono(test.ty);
        // A constraint with errors of its own holds for nothing.
        let mut holds = ty != TyId::ERROR;
        for bound in test.bounds.iter() {
            let bound = self.subst.trait_ref(self.db, bound);
            holds &= traits::satisfies(self.db, &bound, ty) == Some(true);
        }
        let value = Builder::bool(self.db, holds);
        self.b.assign(dest.clone(), Rvalue::Use(value));
    }
}
