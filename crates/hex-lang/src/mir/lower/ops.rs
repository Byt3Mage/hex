//! Operators, assignment and casts.
//!
//! An operator on primitives is one MIR operation, with the overflow check
//! the language requires in front of integer `+`, `-`, `*`, `/`, `<<`,
//! `>>` and negation. Any other operand type calls the operator's trait
//! method, chosen now that every type is known (`resolve`).
//!
//! Comparisons pass both operands by reference: `==` and `!=` go through
//! `compare::equal`, and `<`, `<=`, `>` and `>=` through `compare::order`
//! unless the operands are primitives, which compare directly, or `?T`,
//! arrays, slices and tuples, which go through `compare::partial` so floats
//! inside them compare by IEEE (spec 6.5.3). A negative literal is a
//! literal node of its own, never an operation here.

use super::Lowerer;
use crate::mir::builder::Structured;
use crate::{
    lang::Order,
    mir::{
        Trap,
        builder::Builder,
        compare,
        operand::{Const, Operand},
        place::{Place, Proj},
        resolve::{self, Resolved, Unresolved},
        stmt::{self, Callee, Rvalue},
    },
    sema::{
        thir::{Callee as ThirCallee, TExprId},
        ty::{Prim, TyId, TyKind},
    },
    syntax::ast::{BinOp, UnOp},
};

impl Lowerer<'_> {
    // ---------------------------------------------------------------------
    // Operators

    /// `-x` or `~x`, as the checker decided: one operation or a call.
    pub(super) fn unary_into(&mut self, dest: &Place, op: UnOp, callee: &ThirCallee, operand: TExprId) {
        let ty = self.ty(operand);
        let value = self.operand(operand);
        self.operator_call_into(dest, callee, ty, vec![value], op_unary(op));
    }

    /// `a op b` for the operators that call their trait, as the checker
    /// decided: one operation or a call.
    pub(super) fn binary_into(&mut self, dest: &Place, op: BinOp, callee: &ThirCallee, lhs: TExprId, rhs: TExprId) {
        let ty = self.ty(lhs);
        let (a, b) = (self.operand(lhs), self.operand(rhs));
        self.operator_call_into(dest, callee, ty, vec![a, b], op_binary(op));
    }

    /// `a and b` or `a or b` on `bool`, evaluating `b` only when needed.
    pub(super) fn logic_into(&mut self, dest: &Place, lhs: TExprId, rhs: TExprId, and: bool) {
        self.expr_into(dest, lhs);
        // `and` needs `b` when `a` is true; `or` when it is false.
        self.forward(|this, settled| {
            this.require(Operand::Copy(*dest), and, settled);
            this.expr_into(dest, rhs);
        });
    }

    /// `a ++ b`: one array of `a`'s elements followed by `b`'s. Only an
    /// instance knows the lengths as numbers; without them the two arrays
    /// are taken whole into a value only an instance knows.
    pub(super) fn concat_into(&mut self, dest: &Place, lhs: TExprId, rhs: TExprId) {
        let mut arrays = Vec::new();
        for side in [lhs, rhs] {
            // Each array is taken whole first, so moving its elements out
            // one by one consumes a temporary, never the source.
            let array_ty = self.ty(side);
            let array = self.b.temp(array_ty);
            self.expr_into(&array, side);
            arrays.push((array, array_ty));
        }
        // Each array's element type and length.
        let mut parts = Vec::with_capacity(arrays.len());
        for &(array, array_ty) in &arrays {
            // The checker allows `++` only on arrays.
            let TyKind::Array(elem, len) = self.db.types.kind(array_ty) else {
                self.malformed("`++` joins something other than arrays");
                let whole = arrays.iter().map(|&(array, ty)| self.read(array, ty)).collect();
                return self.abstract_into(dest, whole);
            };
            match self.length(len) {
                Some(len) => parts.push((array, elem, len)),
                None => {
                    let whole = arrays.iter().map(|&(array, ty)| self.read(array, ty)).collect();
                    return self.abstract_into(dest, whole);
                }
            }
        }
        let mut elems = Vec::new();
        for (array, elem, len) in parts {
            for index in 0..len {
                let constant = Builder::int(self.db, index as i64);
                let at = self.b.index_local(self.db, constant);
                let element = self.project(array, Proj::Index(at));
                let value = self.read(element, elem);
                elems.push(value);
            }
        }
        let ty = self.place_ty(dest);
        self.b.assign(*dest, Rvalue::Aggregate(ty, elems.into()));
    }

    /// `==`, `!=`, `<`, `<=`, `>` or `>=`, as a `bool` operand.
    pub(super) fn comparison(&mut self, op: BinOp, lhs: TExprId, rhs: TExprId) -> Operand {
        let bool_ty = self.prim(Prim::Bool);
        let ty = self.ty(lhs);
        if compare::is_scalar(self.db, ty) {
            // A comparison node's operator is a comparison.
            let Some(Op::Binary(op)) = op_binary(op) else {
                let bool_ty = self.malformed("a comparison is no comparison");
                return self.b.abstract_value(bool_ty);
            };
            // Comparing never moves an operand, even one whose type is
            // a move-only generic parameter: a place is read as a
            // copy of its bytes.
            let a = self.compared(lhs);
            let b = self.compared(rhs);
            return Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, a, b)));
        }
        let (a, b) = (self.matched_place(lhs), self.matched_place(rhs));
        let a = compare::borrow(&mut self.b, self.db, a, ty);
        let b = compare::borrow(&mut self.b, self.db, b, ty);
        let compared = self.compare_refs(op, ty, a.clone(), b.clone());
        match self.known(compared) {
            Some(value) => value,
            // Only an instance knows how values of `ty` compare.
            None => Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Abstract(Box::new([a, b])))),
        }
    }

    /// `a op b` for the references `a` and `b` to values of the non-scalar
    /// type `ty`, as a `bool` operand.
    fn compare_refs(&mut self, op: BinOp, ty: TyId, a: Operand, b: Operand) -> Result<Operand, Unresolved> {
        let bool_ty = self.prim(Prim::Bool);
        Ok(match op {
            BinOp::Eq => compare::equal(&mut self.b, self.db, ty, a, b)?,
            BinOp::Ne => {
                let equal = compare::equal(&mut self.b, self.db, ty, a, b)?;
                Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Unary(stmt::UnOp::Not, equal)))
            }
            _ if compare::uses_glue(self.db, ty) => {
                // `partial` gives `Less` 0, `Equal` 1, `Greater` 2, or
                // unordered 3: `a < b` is 0, `a <= b` is 0 or 1, `a > b`
                // is 2, and `a >= b` is 1 or 2.
                let order = compare::partial(&mut self.b, self.db, ty, a, b)?;
                let (low, high) = match op {
                    BinOp::Lt => (0, 0),
                    BinOp::Le => (0, 1),
                    BinOp::Gt => (2, 2),
                    _ => (1, 2),
                };
                let low = Builder::scalar(self.db, Prim::U8, low);
                let high = Builder::scalar(self.db, Prim::U8, high);
                let above = Rvalue::Binary(stmt::BinOp::Ge, order.clone(), low);
                let above = Operand::Copy(self.b.temp_of(bool_ty, above));
                let below = Rvalue::Binary(stmt::BinOp::Le, order, high);
                let below = Operand::Copy(self.b.temp_of(bool_ty, below));
                Operand::Copy(
                    self.b
                        .temp_of(bool_ty, Rvalue::Binary(stmt::BinOp::BitAnd, above, below)),
                )
            }
            _ => {
                // `a < b` is `cmp == Less`, `a <= b` is `cmp != Greater`,
                // `a > b` is `cmp == Greater`, and `a >= b` is `cmp != Less`.
                let (name, is) = match op {
                    BinOp::Lt => (Order::Less, true),
                    BinOp::Le => (Order::Greater, false),
                    BinOp::Gt => (Order::Greater, true),
                    _ => (Order::Less, false),
                };
                let order = compare::order(&mut self.b, self.db, ty, a, b)?;
                let wanted = compare::ordering(self.db, name);
                let test = if is { stmt::BinOp::Eq } else { stmt::BinOp::Ne };
                Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(test, order, wanted)))
            }
        })
    }

    /// A scalar operand of a comparison: a place copied, never moved, or
    /// any other expression's value.
    fn compared(&mut self, node: TExprId) -> Operand {
        match self.is_place(node) {
            true => Operand::Copy(self.place(node)),
            false => self.operand(node),
        }
    }

    // ---------------------------------------------------------------------
    // Operator calls

    /// Writes the result of an operator to `dest`: the primitive operation
    /// or the trait method the checker recorded, with the operands given.
    pub(super) fn operator_call_into(
        &mut self,
        dest: &Place,
        callee: &ThirCallee,
        ty: TyId,
        operands: Vec<Operand>,
        op: Option<Op>,
    ) {
        let resolved = match callee {
            ThirCallee::Primitive => Ok(Resolved::Builtin),
            ThirCallee::Trait { method, self_ty, trait_args, args } => {
                let self_ty = self.mono(*self_ty);
                let (trait_args, args) = (self.mono_args(*trait_args), self.mono_args(*args));
                resolve::trait_method(self.db, *method, self_ty, trait_args, args)
            }
            _ => Err(Unresolved::Unknown(
                "an operator calls neither a primitive nor a trait method",
            )),
        };
        let Some(resolved) = self.known(resolved) else {
            return self.abstract_into(dest, operands);
        };
        match resolved {
            Resolved::Builtin => self.primitive_into(dest, op, ty, operands),
            Resolved::Fn(id) => self.b.assign(*dest, Rvalue::Call(Callee::Fn(id), operands.into())),
            Resolved::Intrinsic(which, id) => {
                let args = self.db.instances.get(id).args;
                self.intrinsic_into(dest, which, args, operands)
            }
        }
    }

    /// A primitive operation on operands of type `ty`, with the overflow
    /// check integer arithmetic needs. The check copies the operands, so
    /// an operand that is moved, in generic code, is moved once.
    /// `op` is `None`, and the operands are not what it takes, only for a
    /// tree the checker never makes: an operator node is one of the
    /// operators with a primitive operation, given one operand for `-` and
    /// `~` and two for the others, and so is a core operator trait's method
    /// (`mir::builtins`). Such a body is kept from running.
    pub(super) fn primitive_into(&mut self, dest: &Place, op: Option<Op>, ty: TyId, operands: Vec<Operand>) {
        let is_int = matches!(self.db.types.kind(ty), TyKind::Prim(prim) if prim.is_int());
        let bool_ty = self.prim(Prim::Bool);
        match (op, operands.as_slice()) {
            (Some(Op::Unary(op)), [a]) => {
                if is_int && op == stmt::UnOp::Neg {
                    let zero = Operand::Const(Const::Scalar { ty, bits: 0 });
                    let overflows = Rvalue::Overflows(stmt::BinOp::Sub, zero, a.copied());
                    let overflows = Operand::Copy(self.b.temp_of(bool_ty, overflows));
                    self.b.check(overflows, false, Trap::Overflow);
                }
                self.b.assign(*dest, Rvalue::Unary(op, a.clone()));
            }
            (Some(Op::Binary(op)), [a, b]) => {
                if is_int && op.can_overflow() {
                    let overflows = Rvalue::Overflows(op, a.copied(), b.copied());
                    let overflows = Operand::Copy(self.b.temp_of(bool_ty, overflows));
                    self.b.check(overflows, false, Trap::Overflow);
                }
                self.b.assign(*dest, Rvalue::Binary(op, a.clone(), b.clone()));
            }
            _ => {
                self.malformed("an operator has no primitive operation for its operands");
                self.abstract_into(dest, operands);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Assignment

    /// `a op= b`: `a = a op b`, with `a`'s place found once.
    pub(super) fn compound_assign_into(
        &mut self,
        dest: &Place,
        op: BinOp,
        callee: &ThirCallee,
        place: TExprId,
        value: TExprId,
    ) {
        let place = self.place(place);
        let ty = self.place_ty(&place);
        let current = self.read(place, ty);
        let value = self.operand(value);
        self.operator_call_into(&place, callee, ty, vec![current, value], op_binary(op));
        self.assign_void(dest);
    }
}

/// A primitive operation, unary or binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Op {
    Unary(stmt::UnOp),
    Binary(stmt::BinOp),
}

/// The MIR operation of a source unary operator on primitives: `-` and
/// `~`, the operators a trait overloads.
fn op_unary(op: UnOp) -> Option<Op> {
    match op {
        UnOp::Neg => Some(Op::Unary(stmt::UnOp::Neg)),
        UnOp::BitNot => Some(Op::Unary(stmt::UnOp::BitNot)),
        _ => None,
    }
}

/// The MIR operation of a source binary operator on primitives; `None` for
/// `++`, `and` and `or`, which are nodes of their own.
pub(super) fn op_binary(op: BinOp) -> Option<Op> {
    Some(Op::Binary(match op {
        BinOp::Add => stmt::BinOp::Add,
        BinOp::Sub => stmt::BinOp::Sub,
        BinOp::Mul => stmt::BinOp::Mul,
        BinOp::Div => stmt::BinOp::Div,
        BinOp::Rem => stmt::BinOp::Rem,
        BinOp::BitAnd => stmt::BinOp::BitAnd,
        BinOp::BitOr => stmt::BinOp::BitOr,
        BinOp::BitXor => stmt::BinOp::BitXor,
        BinOp::Shl => stmt::BinOp::Shl,
        BinOp::Shr => stmt::BinOp::Shr,
        BinOp::Eq => stmt::BinOp::Eq,
        BinOp::Ne => stmt::BinOp::Ne,
        BinOp::Lt => stmt::BinOp::Lt,
        BinOp::Le => stmt::BinOp::Le,
        BinOp::Gt => stmt::BinOp::Gt,
        BinOp::Ge => stmt::BinOp::Ge,
        BinOp::Concat | BinOp::And | BinOp::Or => return None,
    }))
}
