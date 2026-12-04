//! Operators, assignment, and casts.
//!
//! An overloadable operator requires its trait of the left operand's type,
//! with the right operand's type as the trait's argument, and has the
//! trait's `Output` as its type (see `tables/operators.rs`). What it calls,
//! one instruction or a trait method, is decided at the end of the body,
//! once the operand types are known. When the left operand is an integer
//! or float literal, the operator can only be the primitive one, so the
//! right operand simply takes the same type, as in `1 + x`.

use super::{Checker, OperatorUse};
use crate::{
    resolve::DefKind,
    sema::{
        errors::SemaErrorKind,
        items,
        tables::{
            casts,
            operators::{self, Form},
        },
        ty::{Arg, Prim, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Unary operators

    pub(super) fn unary(&mut self, expr: ExprId, op: UnOp, operand: ExprId, hint: Option<TyId>) -> TyId {
        match op {
            UnOp::Neg | UnOp::BitNot => {
                let ty = self.expr(operand, hint);
                if op == UnOp::Neg && self.is_number_literal(operand) {
                    // A negative literal is a value, not an operation: it
                    // fits its type or it does not, which the literal's
                    // range check reports.
                    if let Some(literal) = self.int_literal(operand) {
                        self.negate_literal(literal);
                    }
                    self.t().calls.insert(expr, crate::sema::thir::Callee::Primitive);
                    return ty;
                }
                self.overloaded_unary(expr, op, ty)
            }
            UnOp::Not => {
                let bool_ty = self.prim(Prim::Bool);
                self.check_expr(operand, bool_ty);
                bool_ty
            }
            UnOp::Deref => self.deref(expr, operand),
            UnOp::Ref | UnOp::RefMut => {
                let mutable = op == UnOp::RefMut;
                let inner_hint = match hint.map(|h| self.kind(h)) {
                    Some(TyKind::Ref { to, .. }) => Some(to),
                    _ => None,
                };
                self.borrowed = Some(operand);
                let ty = self.expr(operand, inner_hint);
                // Borrowing a temporary is fine; borrowing an immutable
                // place mutably is not, and a union payload cannot be
                // borrowed at all.
                match self.place(operand) {
                    super::place::Place::Payload => {
                        self.fail(operand, SemaErrorKind::PayloadNotAPlace);
                    }
                    super::place::Place::Immutable if mutable => {
                        self.fail(operand, SemaErrorKind::Immutable { what: "borrow `&mut`" });
                    }
                    _ => {}
                }
                self.intern(TyKind::Ref { mutable, to: ty })
            }
            UnOp::Try => self.try_expr(expr, operand),
            UnOp::Comptime => self.comptime(expr, operand, hint),
            UnOp::RawPtr | UnOp::Optional => self.type_as_value(expr),
        }
    }

    /// Whether `expr` is an integer or float literal, looking through
    /// parentheses.
    fn is_number_literal(&self, expr: ExprId) -> bool {
        match self.parsed.ast[expr].kind {
            ExprKind::Lit(Lit::Int(_) | Lit::Float(_)) => true,
            ExprKind::Paren(inner) => self.is_number_literal(inner),
            _ => false,
        }
    }

    /// The integer literal `expr` is, looking through parentheses.
    fn int_literal(&self, expr: ExprId) -> Option<ExprId> {
        match self.parsed.ast[expr].kind {
            ExprKind::Lit(Lit::Int(_)) => Some(expr),
            ExprKind::Paren(inner) => self.int_literal(inner),
            _ => None,
        }
    }

    fn deref(&mut self, expr: ExprId, operand: ExprId) -> TyId {
        let ty = self.expr(operand, None);
        match self.kind(ty) {
            TyKind::Ref { to, .. } => to,
            TyKind::Raw(to) => {
                if self.unsafe_depth == 0 {
                    self.fail(expr, SemaErrorKind::NeedsUnsafe { what: "dereferencing a raw pointer" });
                }
                to
            }
            TyKind::Error => TyId::ERROR,
            TyKind::Var(_, VarKind::Any) => self.fail(operand, SemaErrorKind::TypeAnnotationsNeeded),
            _ => {
                let ty = self.show(ty);
                self.fail(expr, SemaErrorKind::NoUnaryOperator { op: "*".to_string(), ty })
            }
        }
    }

    /// `-x` or `~x` through its trait.
    fn overloaded_unary(&mut self, expr: ExprId, op: UnOp, ty: TyId) -> TyId {
        let operator = operators::unary(op).expect("`-` and `~` have rows");
        let trait_def = self.core(operator.trait_name);
        if self.unknown_operand(expr, ty) {
            return TyId::ERROR;
        }
        let result = self.operator_result(ty);
        self.require_operator(expr, trait_def, operator.method, ty, Box::new([]), result);
        result
    }

    // ---------------------------------------------------------------------
    // Binary operators

    pub(super) fn binary(&mut self, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) -> TyId {
        match op {
            BinOp::And => {
                let bool_ty = self.prim(Prim::Bool);
                self.check_expr(lhs, bool_ty);
                self.check_expr(rhs, bool_ty);
                bool_ty
            }
            BinOp::Or => self.or_expr(lhs, rhs),
            BinOp::Concat => self.concat(expr, lhs, rhs),
            _ => {
                let operator = operators::binary(op).expect("every other binary operator has a row");
                let trait_def = self.core(operator.trait_name);
                let left = self.expr(lhs, None);
                match operator.form {
                    Form::Compare => {
                        self.check_expr(rhs, left);
                        let result = self.prim(Prim::Bool);
                        if !self.unknown_operand(lhs, left) {
                            self.require_operator(expr, trait_def, operator.method, left, Box::new([]), result);
                        }
                        result
                    }
                    Form::Value => self.overloaded_binary(expr, op, trait_def, operator.method, left, rhs),
                }
            }
        }
    }

    /// `a + b` and the other operators that call their trait with the
    /// right operand as its argument.
    fn overloaded_binary(
        &mut self,
        expr: ExprId,
        op: BinOp,
        trait_def: crate::resolve::DefId,
        method: &'static str,
        left: TyId,
        rhs: ExprId,
    ) -> TyId {
        let literal = self.literal_kind(left);
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let right = match literal && !shift {
            // A literal on the left makes this the primitive operator, so
            // both sides have one type.
            true => {
                self.check_expr(rhs, left);
                left
            }
            false => self.expr(rhs, None),
        };
        if self.unknown_operand(expr, left) {
            return TyId::ERROR;
        }
        let result = match literal {
            true => left,
            false => self.fresh(),
        };
        self.require_operator(expr, trait_def, method, left, Box::new([Arg::Ty(right)]), result);
        result
    }

    /// `lhs or rhs`: the optional default on `?T`, logical or on `bool`.
    fn or_expr(&mut self, lhs: ExprId, rhs: ExprId) -> TyId {
        let left = self.expr(lhs, None);
        match self.kind(left) {
            TyKind::Optional(inner) => {
                self.check_expr(rhs, inner);
                inner
            }
            TyKind::Prim(Prim::Bool) => {
                self.check_expr(rhs, left);
                left
            }
            TyKind::Error => {
                self.expr(rhs, None);
                TyId::ERROR
            }
            TyKind::Var(_, VarKind::Any) => {
                self.expr(rhs, None);
                self.fail(lhs, SemaErrorKind::TypeAnnotationsNeeded)
            }
            _ => {
                self.expr(rhs, None);
                let span = self.span(lhs);
                self.mismatch_text(span, left, "`bool` or an optional");
                TyId::ERROR
            }
        }
    }

    /// `a ++ b`: two arrays of one element type, joined.
    fn concat(&mut self, expr: ExprId, lhs: ExprId, rhs: ExprId) -> TyId {
        let left = self.expr(lhs, None);
        let right = self.expr(rhs, None);
        match (self.kind(left), self.kind(right)) {
            (TyKind::Array(a, n), TyKind::Array(b, m)) => {
                let span = self.span(rhs);
                self.unify(span, a, b);
                let n = self.infer.resolve_value(&n);
                let m = self.infer.resolve_value(&m);
                match n.add(&m) {
                    Some(len) => self.intern(TyKind::Array(a, len)),
                    None => self.fail(expr, SemaErrorKind::ValueOverflow),
                }
            }
            (TyKind::Error, _) | (_, TyKind::Error) => TyId::ERROR,
            _ => {
                let (lhs, rhs) = (self.show(left), self.show(right));
                self.fail(expr, SemaErrorKind::NoBinaryOperator { op: "++".to_string(), lhs, rhs })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Assignment

    pub(super) fn assign(&mut self, lhs: ExprId, rhs: ExprId) -> TyId {
        let target = self.expr(lhs, None);
        self.check_expr(rhs, target);
        self.require_mutable(lhs, "assign to");
        self.prim(Prim::Void)
    }

    /// `a op= b`: the operator's trait, whose `Output` must be `a`'s type.
    pub(super) fn compound_assign(&mut self, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) -> TyId {
        let operator = operators::binary(op).expect("compound operators have rows");
        let trait_def = self.core(operator.trait_name);
        let target = self.expr(lhs, None);
        let right = match self.literal_kind(target) && !matches!(op, BinOp::Shl | BinOp::Shr) {
            true => {
                self.check_expr(rhs, target);
                target
            }
            false => self.expr(rhs, None),
        };
        self.require_mutable(lhs, "assign to");
        if !self.unknown_operand(lhs, target) {
            self.require_operator(
                expr,
                trait_def,
                operator.method,
                target,
                Box::new([Arg::Ty(right)]),
                target,
            );
        }
        self.prim(Prim::Void)
    }

    // ---------------------------------------------------------------------
    // Casts

    pub(super) fn cast(&mut self, expr: ExprId, value: ExprId, ty: ExprId) -> TyId {
        let to = self.lower_ty(ty);
        let from = self.expr(value, None);
        let from = self.resolved(from);
        if self.is_error(from) || self.is_error(to) {
            return to;
        }
        if let TyKind::Var(_, VarKind::Any) = self.kind(from) {
            return self.fail(value, SemaErrorKind::TypeAnnotationsNeeded);
        }
        match casts::cast(self.db, from, to) {
            Some(rule) => {
                if rule.needs_unsafe && (self.unsafe_depth == 0) {
                    self.fail(
                        expr,
                        SemaErrorKind::NeedsUnsafe { what: "a cast involving a raw pointer" },
                    );
                }
                self.t().casts.insert(expr, rule.cast);
            }
            None => {
                let (from, to) = (self.show(from), self.show(to));
                self.fail(expr, SemaErrorKind::BadCast { from, to });
            }
        }
        to
    }

    // ---------------------------------------------------------------------
    // Shared

    /// Whether `ty` is an integer or float literal not yet given a type.
    fn literal_kind(&self, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Var(_, VarKind::Int | VarKind::Float))
    }

    /// Reports an operand whose type is unknown or an error; such an
    /// operand cannot choose an operator.
    fn unknown_operand(&mut self, at: ExprId, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Error => true,
            TyKind::Var(_, VarKind::Any) => {
                self.fail(at, SemaErrorKind::TypeAnnotationsNeeded);
                true
            }
            _ => false,
        }
    }

    /// The result of a unary operator on `ty`: the operand's own type for a
    /// literal, whose operator can only be the primitive one, and a fresh
    /// type that the trait's `Output` decides otherwise.
    fn operator_result(&mut self, ty: TyId) -> TyId {
        match self.literal_kind(ty) {
            true => ty,
            false => self.fresh(),
        }
    }

    /// Requires the operator trait `trait_def(args)` of `lhs`, with its
    /// `Output` equal to `result`, and records the operator to decide its
    /// callee at the end. Comparisons give `bool` and fix no `Output`.
    fn require_operator(
        &mut self,
        expr: ExprId,
        trait_def: crate::resolve::DefId,
        method: &'static str,
        lhs: TyId,
        args: Box<[Arg]>,
        result: TyId,
    ) {
        let output_name = self.db.interner.intern("Output");
        let assoc: Box<[(crate::resolve::DefId, TyId)]> =
            match items::child_named(self.db, trait_def, output_name, DefKind::Const) {
                Some(output) => Box::new([(output, result)]),
                None => Box::new([]),
            };
        let bound = TraitRef { def: trait_def, args: args.clone(), assoc };
        let span = self.span(expr);
        self.require(bound, lhs, span);
        self.operators.push(OperatorUse {
            frame: self.frame,
            expr,
            trait_def,
            method,
            lhs,
            args,
        });
    }
}
