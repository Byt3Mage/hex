//! Operators, assignment, and casts.
//!
//! An overloadable operator requires its trait of the left operand's type,
//! with the right operand's type as the trait's argument, and has the
//! trait's `Output` as its type (see `tables/operators.rs`). What it calls,
//! one instruction or a trait method, is decided at the end of the body,
//! once the operand types are known, and set on its node then. When the
//! left operand is an integer or float literal, the operator can only be
//! the primitive one, so the right operand simply takes the same type, as
//! in `1 + x`.

use super::{Checker, Decision};
use crate::{
    resolve::DefKind,
    sema::{
        errors::SemaErrorKind,
        items,
        tables::{
            casts,
            operators::{self, Form},
        },
        thir::{Callee, TExprId, TExprKind},
        ty::{Arg, List, Prim, TraitRef, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span},
};

impl Checker<'_> {
    // ---------------------------------------------------------------------
    // Unary operators

    pub(super) fn unary(&mut self, expr: ExprId, op: UnOp, operand: ExprId, hint: Option<TyId>) -> TExprId {
        match op {
            UnOp::Neg | UnOp::BitNot => {
                // An operator never gives an optional: where one is
                // expected, the result is wrapped after, so the operand is
                // checked for the type inside.
                let hint = hint.map(|hint| match self.kind(hint) {
                    TyKind::Optional(inner) => inner,
                    _ => hint,
                });
                let node = self.expr(operand, hint);
                // A negative literal is a value, not an operation: it fits
                // its type or it does not, which the literal's range check
                // reports.
                if op == UnOp::Neg
                    && let TExprKind::Lit { lit: lit @ (Lit::Int(_) | Lit::Float(_)), .. } = self.out[node].kind
                {
                    self.out[node].kind = TExprKind::Lit { lit, negative: true };
                    self.out[node].span = self.span(expr);
                    return node;
                }
                self.overloaded_unary(expr, op, node)
            }
            UnOp::Not => {
                let bool_ty = self.prim(Prim::Bool);
                let operand = self.check_expr(operand, bool_ty);
                let kind = TExprKind::Unary { op, callee: Callee::Primitive, operand };
                self.node_at(expr, kind, bool_ty)
            }
            UnOp::Deref => self.deref(expr, operand),
            UnOp::Ref | UnOp::RefMut => self.borrow(expr, op == UnOp::RefMut, operand, hint),
            UnOp::Try => self.try_expr(expr, operand),
            UnOp::Comptime => self.comptime(expr, operand, hint),
            UnOp::RawPtr | UnOp::Optional => self.type_as_value(expr),
        }
    }

    /// `&operand` or `&mut operand`. Borrowing a temporary is fine;
    /// borrowing an immutable place mutably is not, and a union payload
    /// cannot be borrowed at all. `&base[range]` is a slice, which is
    /// already the reference.
    fn borrow(&mut self, expr: ExprId, mutable: bool, operand: ExprId, hint: Option<TyId>) -> TExprId {
        let inner_hint = match hint.map(|h| self.kind(h)) {
            Some(TyKind::Ref { to, .. }) => Some(to),
            _ => None,
        };
        let outer = self.borrowed.replace((operand, mutable));
        let node = self.expr(operand, inner_hint);
        self.borrowed = outer;
        if self.sliced.take() == Some(node) {
            if let TExprKind::Slice { base, .. } = self.out[self.slice_of(node)].kind {
                self.check_borrow(base, mutable);
            }
            self.out[node].span = self.span(expr);
            return node;
        }
        self.check_borrow(node, mutable);
        let ty = self.ty_of(node);
        let ty = self.intern(TyKind::Ref { mutable, to: ty });
        self.node_at(expr, TExprKind::Borrow { place: node, mutable }, ty)
    }

    /// The `Slice` node of what `index` gave for a borrowed range: itself,
    /// or the tail of the block that reads a counted range's start once.
    fn slice_of(&self, node: TExprId) -> TExprId {
        match self.out[node].kind {
            TExprKind::Block { tail: Some(tail), .. } => tail,
            _ => node,
        }
    }

    /// Reports borrowing `place` in a way it cannot be borrowed.
    fn check_borrow(&mut self, place: TExprId, mutable: bool) {
        if mutable {
            self.make_mutable(place);
        }
        let kind = match self.place(place) {
            super::place::Place::Payload => SemaErrorKind::PayloadNotAPlace,
            super::place::Place::Immutable if mutable => SemaErrorKind::Immutable { what: "borrow `&mut`" },
            _ => return,
        };
        let span = self.out[place].span;
        self.error(span, kind);
    }

    fn deref(&mut self, expr: ExprId, operand: ExprId) -> TExprId {
        let node = self.expr(operand, None);
        let ty = self.ty_of(node);
        let to = match self.known_kind(ty) {
            TyKind::Ref { to, .. } => to,
            TyKind::Raw(to) => {
                if self.unsafe_depth == 0 {
                    self.fail(expr, SemaErrorKind::NeedsUnsafe { what: "dereferencing a raw pointer" });
                }
                to
            }
            TyKind::Error => {
                let span = self.span(expr);
                return self.error_node(span);
            }
            TyKind::Var(_, VarKind::Any) => return self.fail(operand, SemaErrorKind::TypeAnnotationsNeeded),
            _ => {
                let ty = self.show(ty);
                return self.fail(expr, SemaErrorKind::NoUnaryOperator { op: "*".to_string(), ty });
            }
        };
        self.node_at(expr, TExprKind::Deref(node), to)
    }

    /// `-x` or `~x` through its trait.
    fn overloaded_unary(&mut self, expr: ExprId, op: UnOp, operand: TExprId) -> TExprId {
        let operator = operators::unary(op).expect("`-` and `~` have rows");
        let trait_def = self.core(operator.trait_name);
        let ty = self.ty_of(operand);
        if self.unknown_operand(expr, ty) {
            let span = self.span(expr);
            return self.error_node(span);
        }
        let result = self.operator_result(ty);
        let span = self.span(expr);
        self.require_operator(span, trait_def, ty, List::EMPTY, Some(result));
        let kind = TExprKind::Unary { op, callee: Callee::Primitive, operand };
        let node = self.node(kind, result, span);
        self.decisions.push(Decision::Operator {
            node,
            trait_def,
            method: operator.method,
            lhs: ty,
            args: List::EMPTY,
        });
        node
    }

    // ---------------------------------------------------------------------
    // Binary operators

    pub(super) fn binary(&mut self, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) -> TExprId {
        let bool_ty = self.prim(Prim::Bool);
        match op {
            BinOp::And => {
                let lhs = self.check_expr(lhs, bool_ty);
                let rhs = self.check_expr(rhs, bool_ty);
                self.node_at(expr, TExprKind::Logic { and: true, lhs, rhs }, bool_ty)
            }
            BinOp::Or => self.or_expr(expr, lhs, rhs),
            BinOp::Concat => self.concat(expr, lhs, rhs),
            _ => {
                let operator = operators::binary(op).expect("every other binary operator has a row");
                let trait_def = self.core(operator.trait_name);
                let equality = matches!(op, BinOp::Eq | BinOp::Ne);
                // `List(T) == U` at compile time reads the left side as a type.
                let hint = (equality && self.comptime && self.reads_as_type(lhs))
                    .then(|| self.intern(TyKind::Type(List::EMPTY)));
                let left = self.expr(lhs, hint);
                let left_ty = self.ty_of(left);
                if equality && matches!(self.kind(left_ty), TyKind::Type(_)) {
                    return self.type_equality(expr, op, left, rhs);
                }
                match operator.form {
                    Form::Compare => {
                        let right = self.check_expr(rhs, left_ty);
                        if !self.unknown_operand(lhs, left_ty) {
                            let span = self.span(expr);
                            self.require_operator(span, trait_def, left_ty, List::EMPTY, None);
                        }
                        self.node_at(expr, TExprKind::Compare { op, lhs: left, rhs: right }, bool_ty)
                    }
                    Form::Value => self.overloaded_binary(expr, op, trait_def, operator.method, left, rhs),
                }
            }
        }
    }

    /// `A == B` or `A != B` on two types, which only compile-time code can
    /// hold as values: true when both are the same type. Bounds play no
    /// part, so a `type(Copy)` compares with a plain `type`. `left` is the
    /// node of `A`, whose type reads `B` as a type where it could be a
    /// value.
    fn type_equality(&mut self, expr: ExprId, op: BinOp, left: TExprId, rhs: ExprId) -> TExprId {
        let left_ty = self.ty_of(left);
        let right = self.expr(rhs, Some(left_ty));
        let right_ty = self.ty_of(right);
        if !matches!(self.kind(right_ty), TyKind::Type(_)) {
            let span = self.span(rhs);
            let expected = self.intern(TyKind::Type(List::EMPTY));
            self.mismatch(span, expected, right_ty);
        }
        let bool_ty = self.prim(Prim::Bool);
        self.node_at(expr, TExprKind::Compare { op, lhs: left, rhs: right }, bool_ty)
    }

    /// `left + rhs` and the other operators that call their trait with the
    /// right operand as its argument. `left` is already checked; the node
    /// is written as `expr`.
    pub(super) fn overloaded_binary(
        &mut self,
        expr: ExprId,
        op: BinOp,
        trait_def: crate::resolve::DefId,
        method: &'static str,
        left: TExprId,
        rhs: ExprId,
    ) -> TExprId {
        let left_ty = self.ty_of(left);
        let literal = self.literal_kind(left_ty);
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let right = match literal && !shift {
            // A literal on the left makes this the primitive operator, so
            // both sides have one type.
            true => self.check_expr(rhs, left_ty),
            false => self.expr(rhs, None),
        };
        let span = self.span(expr);
        if self.unknown_operand(expr, left_ty) {
            return self.error_node(span);
        }
        let result = match literal {
            true => left_ty,
            false => self.fresh(),
        };
        // A literal on the left fixes the right operand's type to its own,
        // reported there if the right operand does not have it.
        let right_ty = match literal && !shift {
            true => left_ty,
            false => self.ty_of(right),
        };
        let args = self.db.types.intern_list(&[Arg::Ty(right_ty)]);
        self.require_operator(span, trait_def, left_ty, args, Some(result));
        let kind = TExprKind::Binary {
            op,
            callee: Callee::Primitive,
            lhs: left,
            rhs: right,
        };
        let node = self.node(kind, result, span);
        self.decisions
            .push(Decision::Operator { node, trait_def, method, lhs: left_ty, args });
        node
    }

    /// `lhs or rhs`: the optional default on `?T`, logical or on `bool`.
    fn or_expr(&mut self, expr: ExprId, lhs: ExprId, rhs: ExprId) -> TExprId {
        let left = self.expr(lhs, None);
        let left_ty = self.ty_of(left);
        match self.known_kind(left_ty) {
            TyKind::Optional(inner) => {
                let rhs = self.check_expr(rhs, inner);
                self.node_at(expr, TExprKind::OrElse { lhs: left, rhs }, inner)
            }
            TyKind::Prim(Prim::Bool) => {
                let rhs = self.check_expr(rhs, left_ty);
                self.node_at(expr, TExprKind::Logic { and: false, lhs: left, rhs }, left_ty)
            }
            TyKind::Error => {
                self.expr(rhs, None);
                let span = self.span(expr);
                self.error_node(span)
            }
            TyKind::Var(_, VarKind::Any) => {
                self.expr(rhs, None);
                self.fail(lhs, SemaErrorKind::TypeAnnotationsNeeded)
            }
            _ => {
                self.expr(rhs, None);
                let span = self.span(lhs);
                self.mismatch_text(span, left_ty, "`bool` or an optional");
                self.error_node(span)
            }
        }
    }

    /// `a ++ b`: two arrays of one element type, joined.
    fn concat(&mut self, expr: ExprId, lhs: ExprId, rhs: ExprId) -> TExprId {
        let left = self.expr(lhs, None);
        let right = self.expr(rhs, None);
        let (left_ty, right_ty) = (self.ty_of(left), self.ty_of(right));
        match (self.kind(left_ty), self.kind(right_ty)) {
            (TyKind::Array(a, n), TyKind::Array(b, m)) => {
                let span = self.span(rhs);
                self.unify(span, a, b);
                let n = self.infer.resolve_value(&mut self.db.types, n);
                let m = self.infer.resolve_value(&mut self.db.types, m);
                match self.db.types.poly(n).add(self.db.types.poly(m)) {
                    Some(len) => {
                        let len = self.db.types.intern_poly(len);
                        let ty = self.intern(TyKind::Array(a, len));
                        self.node_at(expr, TExprKind::Concat { lhs: left, rhs: right }, ty)
                    }
                    None => self.fail(expr, SemaErrorKind::ValueOverflow),
                }
            }
            (TyKind::Error, _) | (_, TyKind::Error) => {
                let span = self.span(expr);
                self.error_node(span)
            }
            _ => {
                let (lhs, rhs) = (self.show(left_ty), self.show(right_ty));
                self.fail(expr, SemaErrorKind::NoBinaryOperator { op: "++".to_string(), lhs, rhs })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Assignment

    pub(super) fn assign(&mut self, expr: ExprId, lhs: ExprId, rhs: ExprId) -> TExprId {
        let place = self.expr(lhs, None);
        let target = self.ty_of(place);
        let value = self.check_expr(rhs, target);
        self.require_mutable(place, "assign to");
        let void = self.prim(Prim::Void);
        self.node_at(expr, TExprKind::Assign { place, value }, void)
    }

    /// `a op= b`: the operator's trait, whose `Output` must be `a`'s type.
    pub(super) fn compound_assign(&mut self, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId) -> TExprId {
        let operator = operators::binary(op).expect("compound operators have rows");
        let trait_def = self.core(operator.trait_name);
        let place = self.expr(lhs, None);
        let target = self.ty_of(place);
        let value = match self.literal_kind(target) && !matches!(op, BinOp::Shl | BinOp::Shr) {
            true => self.check_expr(rhs, target),
            false => self.expr(rhs, None),
        };
        self.require_mutable(place, "assign to");
        let void = self.prim(Prim::Void);
        let kind = TExprKind::CompoundAssign { op, callee: Callee::Primitive, place, value };
        let node = self.node_at(expr, kind, void);
        if !self.unknown_operand(lhs, target) {
            let right = match self.literal_kind(target) && !matches!(op, BinOp::Shl | BinOp::Shr) {
                true => target,
                false => self.ty_of(value),
            };
            let args = self.db.types.intern_list(&[Arg::Ty(right)]);
            let span = self.span(expr);
            self.require_operator(span, trait_def, target, args, Some(target));
            self.decisions.push(Decision::Operator {
                node,
                trait_def,
                method: operator.method,
                lhs: target,
                args,
            });
        }
        node
    }

    // ---------------------------------------------------------------------
    // Casts

    pub(super) fn cast(&mut self, expr: ExprId, value: ExprId, ty: ExprId) -> TExprId {
        let to = self.lower_ty(ty);
        let node = self.expr(value, None);
        let from = self.ty_of(node);
        let from = self.resolved(from);
        let span = self.span(expr);
        if self.is_error(from) || self.is_error(to) {
            return self.node(TExprKind::Error, to, span);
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
                self.node(TExprKind::Cast { value: node, cast: rule.cast }, to, span)
            }
            None => {
                let (from, to) = (self.show(from), self.show(to));
                self.fail(expr, SemaErrorKind::BadCast { from, to })
            }
        }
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
        match self.known_kind(ty) {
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
    /// `Output` equal to `result` when given. Comparisons give `bool` and
    /// fix no `Output`.
    fn require_operator(
        &mut self,
        span: Span,
        trait_def: crate::resolve::DefId,
        lhs: TyId,
        args: List<Arg>,
        result: Option<TyId>,
    ) {
        let output_name = self.db.interner.intern("Output");
        let assoc = match (
            result,
            items::child_named(self.db, trait_def, output_name, DefKind::Const),
        ) {
            (Some(result), Some(output)) => self.db.types.intern_list(&[(output, result)]),
            _ => List::EMPTY,
        };
        let bound = TraitRef { def: trait_def, args, assoc };
        self.require(bound, lhs, span);
    }
}
