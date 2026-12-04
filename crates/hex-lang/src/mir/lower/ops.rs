//! Operators, assignment and casts.
//!
//! An operator on primitives is one MIR operation, with the overflow check
//! the language requires in front of integer `+`, `-`, `*`, `/`, `<<`,
//! `>>` and negation. Any other operand type calls the operator's trait
//! method, chosen now that every type is known (`resolve`).
//!
//! Comparisons pass both operands by reference: `==` and `!=` go through
//! `compare::equal`, and `<`, `<=`, `>` and `>=` through `compare::order`
//! unless the operands are primitives, which compare directly.

use super::Lowerer;
use crate::{
    mir::{
        builder::Builder,
        compare,
        operand::{Const, Operand},
        place::{Place, Proj},
        resolve::{self, Resolved},
        stmt::{self, Callee, Rvalue},
        tables::traps::Trap,
    },
    sema::{
        thir::Callee as ThirCallee,
        ty::{Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    // ---------------------------------------------------------------------
    // Unary operators

    pub(super) fn unary_into(&mut self, dest: &Place, expr: ExprId, op: UnOp, operand: ExprId) {
        match op {
            UnOp::Neg | UnOp::BitNot => {
                if op == UnOp::Neg
                    && let Some(constant) = self.negative_literal(expr, operand)
                {
                    self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(constant)));
                    return;
                }
                let ty = self.final_ty(operand);
                let value = self.operand(operand);
                let callee = self.t().calls[&expr].clone();
                self.operator_call_into(dest, &callee, ty, vec![value], op_unary(op));
            }
            UnOp::Not => {
                let value = self.operand(operand);
                self.b.assign(dest.clone(), Rvalue::Unary(stmt::UnOp::Not, value));
            }
            UnOp::Deref => {
                let ty = self.ty(expr);
                let place = self.place(expr);
                let value = self.read(place, ty);
                self.b.assign(dest.clone(), Rvalue::Use(value));
            }
            UnOp::Ref | UnOp::RefMut => self.borrow_into(dest, operand, op == UnOp::RefMut),
            UnOp::Try => self.try_into(dest, operand),
            UnOp::Comptime => self.comptime_into(dest, operand),
            UnOp::RawPtr | UnOp::Optional => unreachable!("the checker rejects types used as values"),
        }
    }

    /// `-literal`, which the checker treats as a value, not an operation.
    fn negative_literal(&mut self, expr: ExprId, operand: ExprId) -> Option<Const> {
        if self.t().calls.get(&expr) != Some(&ThirCallee::Primitive) {
            return None;
        }
        let ty = self.ty(expr);
        match self.literal_of(operand)? {
            Lit::Int(value) => Some(self.int_constant(value, true, ty)),
            Lit::Float(bits) => Some(super::expr::float_constant(self, bits, true, ty)),
            _ => None,
        }
    }

    /// The literal `expr` is, looking through parentheses.
    fn literal_of(&self, expr: ExprId) -> Option<Lit> {
        match self.parsed.ast[expr].kind {
            ExprKind::Lit(lit) => Some(lit),
            ExprKind::Paren(inner) => self.literal_of(inner),
            _ => None,
        }
    }

    /// `&operand` or `&mut operand`. `&base[a..b]` takes a slice.
    fn borrow_into(&mut self, dest: &Place, operand: ExprId, mutable: bool) {
        if let ExprKind::Index { base, index } = self.parsed.ast[operand].kind
            && let ExprKind::Range { start, end, .. } = self.parsed.ast[index].kind
        {
            return self.subslice_into(dest, base, start, end, mutable);
        }
        let place = self.place(operand);
        self.b.assign(dest.clone(), Rvalue::Ref { mutable, place });
    }

    /// `&base[start..end]`, with missing bounds meaning the start and the
    /// end. Traps unless `start <= end <= len`.
    fn subslice_into(&mut self, dest: &Place, base: ExprId, start: Option<ExprId>, end: Option<ExprId>, mutable: bool) {
        let base_ty = self.ty(base);
        let (_, refs) = self.strip_refs(base_ty);
        let base = super::place::derefs(self.place(base), refs);
        let int = self.prim(Prim::I64);
        let start = match start {
            Some(start) => self.operand(start),
            None => Builder::int(self.db, 0),
        };
        let end = match end {
            Some(end) => self.operand(end),
            None => Operand::Copy(self.b.temp_of(int, Rvalue::Len(base.clone()))),
        };
        self.check_below(start.clone(), end.clone(), true);
        self.check_index(&base, end.clone(), true);
        self.b
            .assign(dest.clone(), Rvalue::SubSlice { mutable, place: base, start, end });
    }

    // ---------------------------------------------------------------------
    // Binary operators

    pub(super) fn binary_into(&mut self, dest: &Place, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) {
        match op {
            BinOp::And => self.logic_into(dest, lhs, rhs, true),
            BinOp::Or if matches!(self.kind_of(lhs), TyKind::Optional(_)) => self.default_into(dest, lhs, rhs),
            BinOp::Or => self.logic_into(dest, lhs, rhs, false),
            BinOp::Concat => self.concat_into(dest, lhs, rhs),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let value = self.comparison(op, lhs, rhs);
                self.b.assign(dest.clone(), Rvalue::Use(value));
            }
            _ => {
                let ty = self.final_ty(lhs);
                let (a, b) = (self.operand(lhs), self.operand(rhs));
                let callee = self.t().calls[&expr].clone();
                self.operator_call_into(dest, &callee, ty, vec![a, b], op_binary(op));
            }
        }
    }

    /// The kind of `expr`'s type after its coercion.
    fn kind_of(&mut self, expr: ExprId) -> TyKind {
        let ty = self.final_ty(expr);
        self.db.types.kind(ty).clone()
    }

    /// `a and b` or `a or b` on `bool`, evaluating `b` only when needed.
    fn logic_into(&mut self, dest: &Place, lhs: ExprId, rhs: ExprId, and: bool) {
        self.expr_into(dest, lhs);
        let join = self.b.body.add_block();
        let (then, otherwise) = self.b.branch(Operand::Copy(dest.clone()));
        // `and` needs `b` when `a` is true; `or` when it is false.
        let (needs_rhs, settled) = if and { (then, otherwise) } else { (otherwise, then) };
        self.b.switch_to(settled);
        self.b.goto(join);
        self.b.switch_to(needs_rhs);
        self.expr_into(dest, rhs);
        self.b.goto(join);
    }

    /// `opt or value`: the optional's value, or `value` when it is `null`.
    fn default_into(&mut self, dest: &Place, lhs: ExprId, rhs: ExprId) {
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(lhs);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional.clone())));
        let join = self.b.body.add_block();
        let (_, absent) = self.b.branch(present);
        let inner = optional.project(Proj::Present);
        let ty = self.place_ty(&inner);
        let value = self.read(inner, ty);
        self.b.assign(dest.clone(), Rvalue::Use(value));
        self.b.goto(join);
        self.b.switch_to(absent);
        self.expr_into(dest, rhs);
        self.b.goto(join);
    }

    /// `a ++ b`: one array of `a`'s elements followed by `b`'s.
    fn concat_into(&mut self, dest: &Place, lhs: ExprId, rhs: ExprId) {
        let mut elems = Vec::new();
        for side in [lhs, rhs] {
            // Each array is taken whole first, so moving its elements out
            // one by one consumes a temporary, never the source.
            let array_ty = self.final_ty(side);
            let array = self.b.temp(array_ty);
            self.expr_into(&array, side);
            let TyKind::Array(elem, len) = self.db.types.kind(array_ty).clone() else {
                unreachable!("`++` joins arrays")
            };
            let len = len.as_constant().expect("array lengths are concrete in MIR");
            for index in 0..len {
                let constant = Builder::int(self.db, index);
                let at = self.b.index_local(self.db, constant);
                let value = self.read(array.project(Proj::Index(at)), elem);
                elems.push(value);
            }
        }
        let ty = self.place_ty(dest);
        self.b.assign(dest.clone(), Rvalue::Aggregate(ty, elems.into()));
    }

    /// `==`, `!=`, `<`, `<=`, `>` or `>=`, as a `bool` operand.
    fn comparison(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId) -> Operand {
        let bool_ty = self.prim(Prim::Bool);
        let ty = self.final_ty(lhs);
        if compare::is_scalar(self.db, ty) {
            let Op::Binary(op) = op_binary(op) else { unreachable!("comparisons are binary") };
            let (a, b) = (self.operand(lhs), self.operand(rhs));
            return Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, a, b)));
        }
        let (a, b) = (self.matched_place(lhs), self.matched_place(rhs));
        let a = compare::borrow(&mut self.b, self.db, a, ty);
        let b = compare::borrow(&mut self.b, self.db, b, ty);
        match op {
            BinOp::Eq => compare::equal(&mut self.b, self.db, ty, a, b),
            BinOp::Ne => {
                let equal = compare::equal(&mut self.b, self.db, ty, a, b);
                Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Unary(stmt::UnOp::Not, equal)))
            }
            _ => {
                // `a < b` is `cmp == Less`, `a <= b` is `cmp != Greater`,
                // `a > b` is `cmp == Greater`, and `a >= b` is `cmp != Less`.
                let (name, is) = match op {
                    BinOp::Lt => ("Less", true),
                    BinOp::Le => ("Greater", false),
                    BinOp::Gt => ("Greater", true),
                    _ => ("Less", false),
                };
                let order = compare::order(&mut self.b, self.db, ty, a, b);
                let wanted = compare::ordering(self.db, name);
                let test = if is { stmt::BinOp::Eq } else { stmt::BinOp::Ne };
                Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(test, order, wanted)))
            }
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
        op: Op,
    ) {
        let resolved = match callee {
            ThirCallee::Primitive => Resolved::Builtin,
            ThirCallee::Trait { method, self_ty, trait_args, args } => {
                let self_ty = self.mono(*self_ty);
                let (trait_args, args) = (self.mono_args(trait_args), self.mono_args(args));
                resolve::trait_method(self.db, *method, self_ty, &trait_args, &args)
            }
            other => unreachable!("an operator calls a primitive or a trait method, not {other:?}"),
        };
        match resolved {
            Resolved::Builtin => self.primitive_into(dest, op, ty, operands),
            Resolved::Fn(id) => self
                .b
                .assign(dest.clone(), Rvalue::Call(Callee::Fn(id), operands.into())),
            Resolved::Intrinsic(which, id) => {
                let args = self.db.instances.get(id).args.clone();
                self.intrinsic_into(dest, which, &args, operands)
            }
        }
    }

    /// A primitive operation on operands of type `ty`, with the overflow
    /// check integer arithmetic needs.
    pub(super) fn primitive_into(&mut self, dest: &Place, op: Op, ty: TyId, operands: Vec<Operand>) {
        let is_int = matches!(self.db.types.kind(ty), TyKind::Prim(prim) if prim.is_int());
        let bool_ty = self.prim(Prim::Bool);
        match (op, operands.as_slice()) {
            (Op::Unary(op), [a]) => {
                if is_int && op == stmt::UnOp::Neg {
                    let zero = Operand::Const(Const::Scalar { ty, bits: 0 });
                    let overflows = Rvalue::Overflows(stmt::BinOp::Sub, zero, a.clone());
                    let overflows = Operand::Copy(self.b.temp_of(bool_ty, overflows));
                    self.b.check(overflows, false, Trap::Overflow);
                }
                self.b.assign(dest.clone(), Rvalue::Unary(op, a.clone()));
            }
            (Op::Binary(op), [a, b]) => {
                if is_int && op.can_overflow() {
                    let overflows = Rvalue::Overflows(op, a.clone(), b.clone());
                    let overflows = Operand::Copy(self.b.temp_of(bool_ty, overflows));
                    self.b.check(overflows, false, Trap::Overflow);
                }
                self.b.assign(dest.clone(), Rvalue::Binary(op, a.clone(), b.clone()));
            }
            _ => unreachable!("an operator has one or two operands"),
        }
    }

    // ---------------------------------------------------------------------
    // Assignment and casts

    pub(super) fn assign_into(&mut self, dest: &Place, lhs: ExprId, rhs: ExprId) {
        let place = self.place(lhs);
        self.expr_into(&place, rhs);
        self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
    }

    /// `a op= b`: `a = a op b`, with `a`'s place found once.
    pub(super) fn compound_assign_into(&mut self, dest: &Place, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) {
        let place = self.place(lhs);
        let ty = self.place_ty(&place);
        let current = self.read(place.clone(), ty);
        let value = self.operand(rhs);
        let callee = self.t().calls[&expr].clone();
        self.operator_call_into(&place, &callee, ty, vec![current, value], op_binary(op));
        self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
    }

    pub(super) fn cast_into(&mut self, dest: &Place, expr: ExprId, value: ExprId) {
        let cast = self.t().casts[&expr];
        let to = self.ty(expr);
        let value = self.operand(value);
        self.b.assign(dest.clone(), Rvalue::Cast(cast, value, to));
    }
}

/// A primitive operation, unary or binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Op {
    Unary(stmt::UnOp),
    Binary(stmt::BinOp),
}

fn op_unary(op: UnOp) -> Op {
    match op {
        UnOp::Neg => Op::Unary(stmt::UnOp::Neg),
        UnOp::BitNot => Op::Unary(stmt::UnOp::BitNot),
        _ => unreachable!("only `-` and `~` are overloadable unary operators"),
    }
}

/// The MIR operation of a source binary operator on primitives.
pub(super) fn op_binary(op: BinOp) -> Op {
    Op::Binary(match op {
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
        BinOp::Concat | BinOp::And | BinOp::Or => unreachable!("these operators have no MIR operation"),
    })
}
