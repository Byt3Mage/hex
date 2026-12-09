//! Patterns, in two passes over the same pattern:
//!
//! 1. `test` checks whether the value at a place matches, jumping to a
//!    given block as soon as a part does not. It binds nothing.
//! 2. `bind` then binds the pattern's names from the matched value.
//!
//! Binding only after the whole pattern matched means a failed match
//! never moved anything out of the value, so the next `match` arm still
//! sees all of it. An or-pattern binds from the alternative that matched,
//! which `bind` finds by testing the alternatives again in order.
//!
//! Each pattern node knows the type of the value it matches, and looking
//! through a reference is a `Deref` pattern of its own.

use super::Lowerer;
use crate::{
    mir::{
        body::BlockId,
        compare,
        operand::Operand,
        place::{Place, Proj},
        stmt::{BinOp, Rvalue, Terminator, UnOp},
    },
    sema::{
        thir::{BindMode, TExprId, TPatId, TPatKind},
        ty::{Prim, TyId},
    },
};

impl Lowerer<'_> {
    /// Tests the value at `place` against `pat`, jumping to `fail` when it
    /// does not match and continuing otherwise.
    pub(super) fn test(&mut self, pat: TPatId, place: Place, fail: BlockId) {
        crate::stack::deep(|| {
            let thir = self.thir.clone();
            let ty = self.pat_ty(pat);
            match thir[pat].kind {
                TPatKind::Wild | TPatKind::Bind { .. } => {}
                TPatKind::Deref(inner) => {
                    let target = self.project(place, Proj::Deref);
                    self.test(inner, target, fail);
                }
                TPatKind::Value(value) => self.test_value(place, value, ty, fail),
                // `null` matches an optional without a value.
                TPatKind::Null => {
                    let bool_ty = self.prim(Prim::Bool);
                    let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(place)));
                    let absent = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Unary(UnOp::Not, present)));
                    self.branch_or_fail(absent, fail);
                }
                TPatKind::Range { lo, hi, inclusive } => {
                    let bool_ty = self.prim(Prim::Bool);
                    let (lo, hi) = (self.operand(lo), self.operand(hi));
                    let value = Operand::Copy(place);
                    let low = Rvalue::Binary(BinOp::Le, lo, value.clone());
                    let low = Operand::Copy(self.b.temp_of(bool_ty, low));
                    self.branch_or_fail(low, fail);
                    let op = if inclusive { BinOp::Le } else { BinOp::Lt };
                    let high = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, value, hi)));
                    self.branch_or_fail(high, fail);
                }
                TPatKind::Struct { fields } => {
                    for field in thir.list(fields) {
                        let part = self.project(place, Proj::Field(field.index));
                        self.test(field.pat, part, fail);
                    }
                }
                TPatKind::UnionVariant { index, payload } => {
                    self.test_variant(place, index, fail);
                    if let Some(payload) = payload {
                        let part = self.project(place, Proj::Payload(index));
                        self.test(payload, part, fail);
                    }
                }
                TPatKind::EnumVariant(index) => {
                    let constant = Operand::Const(self.variant_constant(ty, index));
                    self.test_scalar(place, constant, fail);
                }
                TPatKind::Or(alternatives) => {
                    let matched = self.b.body.add_block();
                    let (&last, rest) = thir
                        .list(alternatives)
                        .split_last()
                        .expect("an or-pattern has alternatives");
                    for &alternative in rest {
                        let next = self.b.body.add_block();
                        self.test(alternative, place, next);
                        self.b.goto(matched);
                        self.b.switch_to(next);
                    }
                    self.test(last, place, fail);
                    self.b.goto(matched);
                }
                TPatKind::Present(inner) => {
                    let bool_ty = self.prim(Prim::Bool);
                    let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(place)));
                    self.branch_or_fail(present, fail);
                    let value = self.project(place, Proj::Present);
                    self.test(inner, value, fail);
                }
                TPatKind::Error(reported) => self.reached_error(reported),
            }
        })
    }

    /// Binds the names of `pat`, which is known to match the value at
    /// `place`.
    pub(super) fn bind(&mut self, pat: TPatId, place: Place) {
        crate::stack::deep(|| {
            let thir = self.thir.clone();
            match thir[pat].kind {
                TPatKind::Bind { local, mode } => {
                    let target = self.local(local);
                    let value = match mode {
                        BindMode::Value => {
                            let ty = self.pat_ty(pat);
                            Rvalue::Use(self.read(place, ty))
                        }
                        BindMode::Ref => Rvalue::Ref { mutable: false, place },
                        BindMode::RefMut => Rvalue::Ref { mutable: true, place },
                    };
                    self.b.assign(target, value);
                }
                TPatKind::Deref(inner) => {
                    let target = self.project(place, Proj::Deref);
                    self.bind(inner, target);
                }
                TPatKind::Struct { fields } => {
                    for field in thir.list(fields) {
                        let part = self.project(place, Proj::Field(field.index));
                        self.bind(field.pat, part);
                    }
                }
                TPatKind::UnionVariant { index, payload: Some(payload) } => {
                    let part = self.project(place, Proj::Payload(index));
                    self.bind(payload, part);
                }
                TPatKind::Present(inner) => {
                    let value = self.project(place, Proj::Present);
                    self.bind(inner, value);
                }
                TPatKind::Or(alternatives) => {
                    let bound = self.b.body.add_block();
                    let (&last, rest) = thir
                        .list(alternatives)
                        .split_last()
                        .expect("an or-pattern has alternatives");
                    for &alternative in rest {
                        let next = self.b.body.add_block();
                        self.test(alternative, place, next);
                        self.bind(alternative, place);
                        self.b.goto(bound);
                        self.b.switch_to(next);
                    }
                    self.bind(last, place);
                    self.b.goto(bound);
                }
                TPatKind::Wild
                | TPatKind::Value(_)
                | TPatKind::Null
                | TPatKind::Range { .. }
                | TPatKind::EnumVariant(_)
                | TPatKind::UnionVariant { payload: None, .. } => {}
                TPatKind::Error(reported) => self.reached_error(reported),
            }
        })
    }

    /// Continues when `cond` is true, and jumps to `fail` otherwise.
    pub(super) fn branch_or_fail(&mut self, cond: Operand, fail: BlockId) {
        let then = self.b.body.add_block();
        self.b.body.finish(
            self.b.block,
            Terminator::If { cond, then, otherwise: fail },
            self.b.span,
        );
        self.b.switch_to(then);
    }

    /// Fails unless the union at `place` holds variant `index`.
    fn test_variant(&mut self, place: Place, index: u32, fail: BlockId) {
        let same = self.is_variant(place, index);
        self.branch_or_fail(same, fail);
    }

    /// Fails unless the scalar at `place` equals `value`.
    fn test_scalar(&mut self, place: Place, value: Operand, fail: BlockId) {
        let bool_ty = self.prim(Prim::Bool);
        let same = Rvalue::Binary(BinOp::Eq, Operand::Copy(place), value);
        let same = Operand::Copy(self.b.temp_of(bool_ty, same));
        self.branch_or_fail(same, fail);
    }

    /// Fails unless the value at `place` equals the value of `node`, a
    /// literal or a constant.
    fn test_value(&mut self, place: Place, node: TExprId, ty: TyId, fail: BlockId) {
        if compare::is_scalar(self.db, ty) {
            let value = self.operand(node);
            return self.test_scalar(place, value, fail);
        }
        let other = self.matched_place(node);
        self.test_equal(place, other, ty, fail);
    }

    /// Fails unless the values of type `ty` at `place` and `other` are
    /// equal by `Eq`, which only an instance knows how to test.
    fn test_equal(&mut self, place: Place, other: Place, ty: TyId, fail: BlockId) {
        let a = compare::borrow(&mut self.b, self.db, place, ty);
        let b = compare::borrow(&mut self.b, self.db, other, ty);
        let same = compare::equal(&mut self.b, self.db, ty, a.clone(), b.clone());
        let same = match self.known(same) {
            Some(same) => same,
            None => {
                let bool_ty = self.prim(Prim::Bool);
                Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Abstract(Box::new([a, b]))))
            }
        };
        self.branch_or_fail(same, fail);
    }
}
