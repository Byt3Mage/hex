//! Operators (spec 9.3, 9.4), `try` and `catch` (9.13), and indexing (9.7).
//!
//! On the built-in types that have an operator it is an operation of its own.
//! On any other type it is a call of the trait's method. An operand is not
//! converted to the type the operator takes, except by what a literal's type
//! may still be.

use hex_syntax::{
    ast::{BinOp, ExprId, ExprKind, PatId, UnOp},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    goals::{Goal, GoalKind},
    lookup::DEREFS,
    tree::{Kind, Node},
};
use crate::{
    resolve::DefId,
    types::{
        items::ConstKind,
        traits::{self, Answer},
        ty::{Arg, Field, TraitRef, TyId, TyKind, ValueId, VarClass},
        value::{Op, Place, Value},
        values,
    },
};

/// What an operator needs of its operands, checked once their types are known.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Needs {
    Number,
    Int,
    IntOrBool,
}

pub fn symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Concat => "++",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::AddWrap => "+%",
        BinOp::SubWrap => "-%",
        BinOp::MulWrap => "*%",
        BinOp::AddSat => "+|",
        BinOp::SubSat => "-|",
        BinOp::MulSat => "*|",
        BinOp::ShlSat => "<<|",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "and",
        BinOp::Or => "or",
    }
}

/// The compound assignment of an operator, as it is written.
fn assign_symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+=",
        BinOp::Sub => "-=",
        BinOp::Mul => "*=",
        BinOp::Div => "/=",
        BinOp::Rem => "%=",
        BinOp::BitAnd => "&=",
        BinOp::BitOr => "|=",
        BinOp::BitXor => "^=",
        BinOp::Shl => "<<=",
        BinOp::Shr => ">>=",
        op => symbol(op),
    }
}

/// The trait of an operator and its method, and those of its compound
/// assignment.
fn traits_of(op: BinOp) -> Option<[(&'static str, &'static str); 2]> {
    Some(match op {
        BinOp::Add => [("Add", "add"), ("AddAssign", "add_assign")],
        BinOp::Sub => [("Sub", "sub"), ("SubAssign", "sub_assign")],
        BinOp::Mul => [("Mul", "mul"), ("MulAssign", "mul_assign")],
        BinOp::Div => [("Div", "div"), ("DivAssign", "div_assign")],
        BinOp::Rem => [("Rem", "rem"), ("RemAssign", "rem_assign")],
        BinOp::BitAnd => [("BitAnd", "bit_and"), ("BitAndAssign", "bit_and_assign")],
        BinOp::BitOr => [("BitOr", "bit_or"), ("BitOrAssign", "bit_or_assign")],
        BinOp::BitXor => [("BitXor", "bit_xor"), ("BitXorAssign", "bit_xor_assign")],
        BinOp::Shl => [("Shl", "shl"), ("ShlAssign", "shl_assign")],
        BinOp::Shr => [("Shr", "shr"), ("ShrAssign", "shr_assign")],
        _ => return None,
    })
}

/// What a built-in operator needs of its left operand.
fn needs(op: BinOp) -> Needs {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => Needs::Number,
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => Needs::IntOrBool,
        _ => Needs::Int,
    }
}

/// Whether a type of this kind has what `needs` asks for. A number that is
/// not known yet may.
pub fn has(kind: TyKind, needs: Needs) -> bool {
    match kind {
        TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Var { class: VarClass::Int, .. } => true,
        TyKind::Float { .. } | TyKind::Var { class: VarClass::Float, .. } => needs == Needs::Number,
        TyKind::Bool => needs == Needs::IntOrBool,
        _ => false,
    }
}

impl Checker<'_> {
    pub fn binary(&mut self, expr: ExprId, op: BinOp, lhs: ExprId, rhs: ExprId, want: Want, span: Span) -> Node {
        match op {
            BinOp::And => {
                let ty = self.bool();
                let lhs = self.expr(lhs, Want::To(ty));
                let rhs = self.expr(rhs, Want::To(ty));
                self.node(Kind::Binary { op, lhs, rhs }, ty, span)
            }
            BinOp::Or => self.or(lhs, rhs, want, span),
            BinOp::Eq | BinOp::Ne if self.compares_types(lhs) || self.compares_types(rhs) => {
                let kind = match self.in_comptime {
                    true => BodyErrorKind::NotYet { what: self.source(self.span(expr)) },
                    false => BodyErrorKind::TypeAtRunTime,
                };
                self.fail(span, kind)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.compare(op, lhs, rhs, span),
            BinOp::Concat => self.concat(lhs, rhs, want, span),
            _ => self.arithmetic(op, lhs, rhs, span),
        }
    }

    fn compares_types(&mut self, expr: ExprId) -> bool {
        self.lower(|lower| lower.is_type_expr(expr))
    }

    /// `or` of two `bool`s, or the default of an optional (spec 9.4.3).
    fn or(&mut self, lhs: ExprId, rhs: ExprId, want: Want, span: Span) -> Node {
        let at = self.span(lhs);
        let lhs = self.expr(lhs, Want::Nothing);
        self.known(self.body[lhs].ty, at);
        if let TyKind::Optional(inner) = self.kind_of(lhs) {
            if let (Want::To(want) | Want::Hint(want), TyKind::Var { .. }) = (want, self.kind(inner)) {
                self.unify(inner, want);
            }
            let other = self.expr(rhs, Want::To(inner));
            return self.node(Kind::OptOr { opt: lhs, other }, inner, span);
        }
        let ty = self.bool();
        let lhs = self.coerce(lhs, ty);
        let rhs = self.expr(rhs, Want::To(ty));
        self.node(Kind::Binary { op: BinOp::Or, lhs, rhs }, ty, span)
    }

    fn no_operator(&mut self, op: &'static str, lhs: TyId, rhs: TyId, span: Span) -> Node {
        let kind = BodyErrorKind::NoOperator { op, lhs: self.show(lhs), rhs: self.show(rhs) };
        self.fail(span, kind)
    }

    /// Whether one of the operands has an error, which is reported.
    fn failed_operand(&mut self, nodes: &[Node], span: Span) -> Option<Node> {
        let failed = nodes.iter().copied().find(|&node| self.is_error(self.body[node].ty))?;
        let ty = self.body[failed].ty;
        Some(self.node(Kind::Error, ty, span))
    }

    /// A comparison (spec 9.4.1). The operands are of one type.
    fn compare(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let lhs = self.expr(lhs, Want::Nothing);
        let rhs = self.expr(rhs, Want::Hint(self.body[lhs].ty));
        if matches!(self.kind_of(lhs), TyKind::Never) || matches!(self.kind_of(rhs), TyKind::Never) {
            // An operand that does not finish.
            let ty = self.bool();
            return self.node(Kind::Binary { op, lhs, rhs }, ty, span);
        }
        let ty = self.body[lhs].ty;
        if !self.unify(ty, self.body[rhs].ty) {
            return self.no_operator(symbol(op), ty, self.body[rhs].ty, span);
        }
        let ty = self.known(ty, at);
        if let Some(failed) = self.failed_operand(&[lhs, rhs], span) {
            return failed;
        }
        let bool_ty = self.bool();
        let is_eq = matches!(op, BinOp::Eq | BinOp::Ne);
        let cause = BodyErrorKind::NoOperator {
            op: symbol(op),
            lhs: self.show(ty),
            rhs: self.show(ty),
        };
        let direct = match self.db.types.kind(ty) {
            TyKind::Simd(_, lanes) => {
                let mask = self.intern(TyKind::Simd(bool_ty, lanes));
                return self.node(Kind::Binary { op, lhs, rhs }, mask, span);
            }
            TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Var { .. } => true,
            TyKind::Optional(_) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } | TyKind::Raw { .. } => {
                let name = if is_eq { "Eq" } else { "Ord" };
                let Ok(def) = self.core_trait(name) else {
                    return self.node(Kind::Binary { op, lhs, rhs }, bool_ty, span);
                };
                self.operator_goal(ty, def, List::EMPTY, cause.clone(), span);
                true
            }
            // An all-void union that is not `linear` compares by its tag.
            TyKind::Named { def, .. } => values::is_all_void(self.db, def) && values::is_plain_tag(self.db, def),
            _ => false,
        };
        if direct {
            return self.node(Kind::Binary { op, lhs, rhs }, bool_ty, span);
        }
        let (name, method) = if is_eq { ("Eq", "eq") } else { ("Ord", "cmp") };
        let callee = self
            .core_trait(name)
            .and_then(|def| Ok((def, self.trait_method(def, method, ty, List::EMPTY)?)));
        let (def, callee) = match callee {
            Ok(found) => found,
            Err(reported) => {
                let ty = self.db.types.error(reported);
                return self.node(Kind::Error, ty, span);
            }
        };
        self.operator_goal(ty, def, List::EMPTY, cause, span);
        let args = vec![self.borrow(false, lhs), self.borrow(false, rhs)];
        if is_eq {
            let call = self.node(Kind::Call { callee, args }, bool_ty, span);
            return match op {
                BinOp::Ne => self.node(Kind::Unary { op: UnOp::Not, operand: call }, bool_ty, span),
                _ => call,
            };
        }
        // `a < b` is `Ord::cmp(&a, &b) < Ordering::equal`, and so are the
        // others, since the variants are in that order.
        let ordering = self.db.signature(callee.def).ret;
        let call = self.node(Kind::Call { callee, args }, ordering, span);
        let equal = self.db.interner.intern("equal");
        let Some((equal, _)) = self.variant(ordering, equal) else {
            return self.fail(span, BodyErrorKind::MissingCore { name: "Ordering::equal".to_string() });
        };
        let equal = self.node(Kind::Union { variant: equal, payload: None }, ordering, span);
        self.node(Kind::Binary { op, lhs: call, rhs: equal }, bool_ty, span)
    }

    /// `ty` must implement the trait of an operator; `cause` is the error when
    /// it does not.
    fn operator_goal(&mut self, ty: TyId, def: DefId, args: List<Arg>, cause: BodyErrorKind, span: Span) {
        let trait_ref = TraitRef { def, args, fixed: List::EMPTY, notrap: false };
        let mut goal = Goal::new(GoalKind::Trait { ty, trait_ref }, span);
        goal.cause = Some(cause);
        self.goals.push(goal);
        self.select();
    }

    /// Whether `op` on operands of these types is an operation of the built-in
    /// types, which are then of one type, but for a shift's amount.
    fn is_direct(&mut self, op: BinOp, lhs: TyId, rhs: TyId) -> bool {
        let kind = self.kind(lhs);
        if !has(kind, needs(op)) {
            return false;
        }
        if matches!(op, BinOp::Shl | BinOp::Shr | BinOp::ShlSat) {
            if matches!(self.kind(rhs), TyKind::Var { class: VarClass::Any, .. }) {
                let ty = self.fresh_of(VarClass::Int);
                self.unify(rhs, ty);
            }
            if op == BinOp::ShlSat {
                // The amount is unsigned, so a number alone is a `u32`.
                let ty = self.intern(TyKind::Int { signed: false, bits: 32 });
                if matches!(self.kind(rhs), TyKind::Var { .. }) {
                    self.unify(rhs, ty);
                }
            }
            return has(self.kind(rhs), Needs::Int);
        }
        self.unify(lhs, rhs)
    }

    /// Whether `op` is only for the integer types (spec 13.5.2).
    fn is_int_only(op: BinOp) -> bool {
        traits_of(op).is_none()
    }

    fn arithmetic(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let lhs = self.expr(lhs, Want::Nothing);
        let ty = self.known(self.body[lhs].ty, at);
        if self.is_error(ty) {
            self.expr(rhs, Want::Nothing);
            return self.node(Kind::Error, ty, span);
        }
        if has(self.kind(ty), needs(op)) || Self::is_int_only(op) {
            let rhs_node = self.expr(rhs, Want::Nothing);
            if let Some(failed) = self.failed_operand(&[rhs_node], span) {
                return failed;
            }
            if matches!(self.kind_of(rhs_node), TyKind::Never) || self.is_direct(op, ty, self.body[rhs_node].ty) {
                if op == BinOp::ShlSat {
                    self.after.amounts.push(rhs_node);
                }
                let ty = self.shallow(ty);
                return self.node(Kind::Binary { op, lhs, rhs: rhs_node }, ty, span);
            }
            if Self::is_int_only(op) {
                return self.no_operator(symbol(op), ty, self.body[rhs_node].ty, span);
            }
            // The other operand is of a type that a number has an impl for.
            let ty = self.settle_number(ty);
            return self.operator(op, lhs, ty, Err(rhs_node), span);
        }
        self.operator(op, lhs, ty, Ok(rhs), span)
    }

    /// `lhs op rhs` through the operator's trait. `rhs` may be checked already.
    fn operator(&mut self, op: BinOp, lhs: Node, ty: TyId, rhs: Result<ExprId, Node>, span: Span) -> Node {
        let Some([(name, method), _]) = traits_of(op) else {
            return self.no_operator(symbol(op), ty, ty, span);
        };
        let Ok(def) = self.core_trait(name) else { return self.failed_here(span) };
        let (args, rhs) = match self.operand(symbol(op), def, ty, rhs, span) {
            Ok(found) => found,
            Err(failed) => return failed,
        };
        let ret = self.assoc(ty, def, args, "Output");
        self.select();
        let Ok(callee) = self.trait_method(def, method, ty, args) else { return self.failed_here(span) };
        let args = vec![self.passed(lhs), self.passed(rhs)];
        self.node(Kind::Call { callee, args }, ret, span)
    }

    /// The right operand of an operator whose trait is `def`, implemented by
    /// `ty`, and the trait's argument. When one impl alone is for `ty`, it
    /// tells what is expected of the operand.
    fn operand(
        &mut self,
        op: &'static str,
        def: DefId,
        ty: TyId,
        rhs: Result<ExprId, Node>,
        span: Span,
    ) -> Result<(List<Arg>, Node), Node> {
        let takes = self.fresh();
        let args = self.db.types.list_of(&[Arg::Ty(takes)]);
        if !self.may_implement(ty, def) {
            let rhs = match rhs {
                Ok(rhs) => self.expr(rhs, Want::Nothing),
                Err(rhs) => rhs,
            };
            if let Some(failed) = self.failed_operand(&[rhs], span) {
                return Err(failed);
            }
            return Err(self.no_operator(op, ty, self.body[rhs].ty, span));
        }
        let trait_ref = TraitRef { def, args, fixed: List::EMPTY, notrap: false };
        let known = self.probe(|this| {
            // Only what the impls say, before the operand says anything.
            this.implements(ty, trait_ref, span);
            let before = this.body.diagnostics.len();
            this.select_last();
            this.body.diagnostics.truncate(before);
            let takes = this.resolve(takes);
            (!this.db.types.has_vars(Arg::Ty(takes))).then_some(takes)
        });
        let rhs = match rhs {
            Ok(rhs) => self.expr(rhs, known.map_or(Want::Nothing, Want::Hint)),
            Err(rhs) => rhs,
        };
        if let Some(failed) = self.failed_operand(&[rhs], span) {
            return Err(failed);
        }
        let own = self.body[rhs].ty;
        let cause = BodyErrorKind::NoOperator { op, lhs: self.show(ty), rhs: self.show(own) };
        self.unify(takes, own);
        let before = self.body.diagnostics.len();
        self.operator_goal(ty, def, args, cause, span);
        match self.body.diagnostics.len() == before {
            true => Ok((args, rhs)),
            false => Err(self.failed_here(span)),
        }
    }

    /// `a ++ b` of two arrays (spec 9.7.8).
    fn concat(&mut self, lhs: ExprId, rhs: ExprId, want: Want, span: Span) -> Node {
        let hint = match want.ty().map(|ty| self.kind(ty)) {
            Some(TyKind::Array(elem, _)) => {
                let len = self.fresh_value();
                Want::Hint(self.intern(TyKind::Array(elem, len)))
            }
            _ => Want::Nothing,
        };
        let at = self.span(lhs);
        let lhs = self.expr(lhs, hint);
        self.known(self.body[lhs].ty, at);
        let at = self.span(rhs);
        let rhs = self.expr(rhs, Want::Hint(self.body[lhs].ty));
        self.known(self.body[rhs].ty, at);
        if let Some(failed) = self.failed_operand(&[lhs, rhs], span) {
            return failed;
        }
        if let (TyKind::Array(a, n), TyKind::Array(b, m)) = (self.kind_of(lhs), self.kind_of(rhs))
            && self.unify(a, b)
            && let Some(len) = self.length(Op::Add, n, m)
        {
            let ty = self.intern(TyKind::Array(a, len));
            return self.node(Kind::Binary { op: BinOp::Concat, lhs, rhs }, ty, span);
        }
        self.no_operator("++", self.body[lhs].ty, self.body[rhs].ty, span)
    }

    /// `a op b`, for the length of an array.
    pub fn length(&mut self, op: Op, a: ValueId, b: ValueId) -> Option<ValueId> {
        let at = Place(self.file, self.at);
        let (a, b) = match (self.resolve_arg(Arg::Value(a)), self.resolve_arg(Arg::Value(b))) {
            (Arg::Value(a), Arg::Value(b)) => (a, b),
            _ => return None,
        };
        let value = Value::op(op, self.db.types.value(a), self.db.types.value(b), at).ok()?;
        Some(self.db.types.intern_value(value))
    }

    /// `-x`, `~x`, or `not x`
    pub fn unary(&mut self, op: UnOp, operand: ExprId, want: Want, span: Span) -> Node {
        if op == UnOp::Not {
            let ty = self.bool();
            let operand = self.expr(operand, Want::To(ty));
            return self.node(Kind::Unary { op, operand }, ty, span);
        }
        let at = self.span(operand);
        let operand = self.expr(operand, want.hint());
        let ty = self.known(self.body[operand].ty, at);
        let kind = self.kind(ty);
        if matches!(kind, TyKind::Error(_)) {
            return self.node(Kind::Error, ty, span);
        }
        let (symbol, name, method, direct) = match op {
            UnOp::Neg => {
                let is_signed = matches!(
                    kind,
                    TyKind::Int { signed: true, .. }
                        | TyKind::Size { signed: true }
                        | TyKind::Float { .. }
                        | TyKind::Var { .. }
                );
                ("-", "Neg", "neg", is_signed)
            }
            _ => ("~", "BitNot", "bit_not", has(kind, Needs::Int)),
        };
        if direct || (kind == TyKind::Never) {
            if op == UnOp::Neg {
                self.after.negated.push(operand);
            }
            return self.node(Kind::Unary { op, operand }, ty, span);
        }
        let cause = BodyErrorKind::NoUnary { op: symbol, ty: self.show(ty) };
        let Ok(def) = self.core_trait(name) else { return self.failed_here(span) };
        if !self.may_implement(ty, def) {
            return self.fail(span, cause);
        }
        self.operator_goal(ty, def, List::EMPTY, cause, span);
        let ret = self.assoc(ty, def, List::EMPTY, "Output");
        self.select();
        let Ok(callee) = self.trait_method(def, method, ty, List::EMPTY) else {
            return self.failed_here(span);
        };
        let args = vec![self.passed(operand)];
        self.node(Kind::Call { callee, args }, ret, span)
    }

    /// `lhs op= rhs` (spec 9.3.8).
    pub fn compound(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let place = self.expr(lhs, Want::Nothing);
        let ty = self.known(self.body[place].ty, at);
        if self.is_error(ty) {
            self.expr(rhs, Want::Nothing);
            return self.node(Kind::Error, ty, span);
        }
        if !self.body.is_place(place) {
            let kind = self.not_assigned(place, at);
            return self.fail(at, kind);
        }
        self.make_mutable(place, at);
        self.after.changed.push((place, false));
        let void = self.void();
        let is_number = has(self.kind(ty), needs(op));
        let mut given = Ok(rhs);
        if is_number || Self::is_int_only(op) {
            let value = self.expr(rhs, Want::Nothing);
            if let Some(failed) = self.failed_operand(&[value], span) {
                return failed;
            }
            if matches!(self.kind_of(value), TyKind::Never) || self.is_direct(op, ty, self.body[value].ty) {
                if op == BinOp::ShlSat {
                    self.after.amounts.push(value);
                }
                return self.node(Kind::AssignOp { op, place, value, method: None }, void, span);
            }
            given = Err(value);
        }
        let found = traits_of(op).map(|[_, assign]| assign);
        let (Some((name, method)), true) = (found, !Self::is_int_only(op)) else {
            let own = given.map_or_else(|value| self.body[value].ty, |_| ty);
            return self.no_operator(assign_symbol(op), ty, own, span);
        };
        let ty = self.settle_number(ty);
        let Ok(def) = self.core_trait(name) else { return self.failed_here(span) };
        let (args, value) = match self.operand(assign_symbol(op), def, ty, given, span) {
            Ok(found) => found,
            Err(failed) => return failed,
        };
        let Ok(method) = self.trait_method(def, method, ty, args) else { return self.failed_here(span) };
        let value = self.passed(value);
        self.node(Kind::AssignOp { op, place, value, method: Some(method) }, void, span)
    }

    // ---------------------------------------------------------------------
    // Errors as values

    /// The `Output` and the `Residual` of `ty`, which must implement `Try`.
    fn try_parts(&mut self, trait_def: DefId, ty: TyId, span: Span) -> (TyId, TyId) {
        let trait_ref = TraitRef {
            def: trait_def,
            args: List::EMPTY,
            fixed: List::EMPTY,
            notrap: false,
        };
        self.implements(ty, trait_ref, span);
        let at = std::mem::replace(&mut self.at, span);
        let output = self.assoc(ty, trait_def, List::EMPTY, "Output");
        let residual = self.assoc(ty, trait_def, List::EMPTY, "Residual");
        self.at = at;
        self.select();
        (output, residual)
    }

    /// `try value` (spec 9.13.2).
    pub fn try_value(&mut self, value: ExprId, span: Span) -> Node {
        let at = self.span(value);
        let value = self.expr(value, Want::Nothing);
        let ty = self.known(self.body[value].ty, at);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let ret = match self.around.last() {
            Some(around) => match around.ret {
                Some(ret) => ret,
                None => return self.fail(span, BodyErrorKind::LeavesDefer { what: "try" }),
            },
            None => return self.fail(span, BodyErrorKind::TryOutside),
        };
        let (Ok(try_trait), Ok(from)) = (self.core_trait("Try"), self.core_trait("FromResidual")) else {
            return self.failed_here(span);
        };
        let (output, residual) = self.try_parts(try_trait, ty, at);
        let args = self.db.types.list_of(&[Arg::Ty(residual)]);
        let trait_ref = TraitRef { def: from, args, fixed: List::EMPTY, notrap: false };
        self.implements(ret, trait_ref, span);
        self.select();
        let branch = self.trait_method(try_trait, "branch", ty, List::EMPTY);
        let from_residual = self.trait_method(from, "from_residual", ret, args);
        let (Ok(branch), Ok(from_residual)) = (branch, from_residual) else {
            return self.failed_here(span);
        };
        self.node(Kind::Try { value, branch, from_residual }, output, span)
    }

    /// `value catch |binding| handler` (spec 9.13.3).
    pub fn catch(&mut self, value: ExprId, binding: Option<PatId>, handler: ExprId, span: Span) -> Node {
        let at = self.span(value);
        let value = self.expr(value, Want::Nothing);
        let ty = self.known(self.body[value].ty, at);
        let (output, residual, branch) = match self.is_error(ty) {
            true => (ty, ty, None),
            false => {
                let Ok(def) = self.core_trait("Try") else { return self.failed_here(span) };
                let (output, residual) = self.try_parts(def, ty, at);
                (output, residual, self.trait_method(def, "branch", ty, List::EMPTY).ok())
            }
        };
        let binding = binding.map(|binding| {
            let pat = self.pattern(binding, residual);
            self.after.irrefutable.push(pat);
            pat
        });
        let handler = self.expr(handler, Want::To(output));
        let kind = match branch {
            Some(branch) => Kind::Catch { value, branch, binding, handler },
            None => Kind::Error,
        };
        self.node(kind, output, span)
    }

    // ---------------------------------------------------------------------
    // Indexing

    /// `base[index]`
    pub fn index(&mut self, base: ExprId, index: ExprId, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let at = self.span(base);
        let base = self.expr(base, Want::Nothing);
        let base = self.peel(base, at);
        let ty = self.shallow(self.body[base].ty);
        if self.is_error(ty) {
            self.expr(index, Want::Nothing);
            return self.node(Kind::Error, ty, span);
        }
        if let ExprKind::Range { start, end, is_count, inclusive } = parsed.ast[index].kind
            && let Some(node) = self.slice(base, start, end, is_count, inclusive, index, span)
        {
            return node;
        }
        let mut place = base;
        for _ in 0..=DEREFS {
            let ty = self.shallow(self.body[place].ty);
            if let TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Simd(elem, _) = self.db.types.kind(ty) {
                let usize_ty = self.usize();
                let at = self.span(index);
                let index = self.expr(index, Want::Hint(usize_ty));
                if matches!(self.kind_of(index), TyKind::Never) || self.unify(self.body[index].ty, usize_ty) {
                    return self.node(Kind::Index { base: place, index }, elem, span);
                }
                if let Some(failed) = self.failed_operand(&[index], span) {
                    return failed;
                }
                // Another integer type goes through the impls of `core`.
                let is_int = has(self.kind_of(index), Needs::Int);
                let mut slice = place;
                if is_int
                    && let TyKind::Array(..) = self.db.types.kind(ty)
                    && let Some(target) = self.deref_target(place)
                {
                    slice = target;
                }
                if is_int && let Some(node) = self.index_through(slice, Err(index), span) {
                    return node;
                }
                let (expected, found) = (self.show(usize_ty), self.show(self.body[index].ty));
                return self.fail(at, BodyErrorKind::Mismatch { expected, found });
            }
            if let Some(node) = self.index_through(place, Ok(index), span) {
                return node;
            }
            match self.deref_target(place) {
                Some(target) => {
                    let target = self.peel(target, at);
                    let ty = self.shallow(self.body[target].ty);
                    if self.is_error(ty) {
                        return self.node(Kind::Error, ty, span);
                    }
                    place = target;
                }
                None => break,
            }
        }
        self.expr(index, Want::Nothing);
        let ty = self.show(ty);
        self.fail(at, BodyErrorKind::NotIndexable { ty })
    }

    /// The place that the `Index` of the type of `base` gives, or `None` when
    /// it has none. The index may be checked already.
    fn index_through(&mut self, base: Node, index: Result<ExprId, Node>, span: Span) -> Option<Node> {
        let ty = self.shallow(self.body[base].ty);
        let def = self.db.core_def("Index")?;
        if !self.may_implement(ty, def) {
            return None;
        }
        let (args, index) = match self.operand("[]", def, ty, index, span) {
            Ok(found) => found,
            Err(failed) => return Some(failed),
        };
        let output = self.assoc(ty, def, args, "Output");
        self.select();
        let callee = self.trait_method(def, "index", ty, args).ok()?;
        let receiver = self.reference(false, ty);
        let at = self.body[base].span;
        let receiver = self.node(Kind::Borrow { mutable: false, place: base }, receiver, at);
        let index = self.passed(index);
        let place = self.reference(false, output);
        let call = self.node(Kind::Call { callee, args: vec![receiver, index] }, place, span);
        self.overloaded.insert(call);
        let place = self.deref_of(call);
        self.body[place].span = span;
        Some(place)
    }

    /// `base[start..end]` of an array, a slice, a `str`, or a tuple. `None` for
    /// another type, which may have an `Index` that takes a range.
    #[expect(clippy::too_many_arguments, reason = "they are the parts of the range")]
    fn slice(
        &mut self,
        base: Node,
        start: Option<ExprId>,
        end: Option<ExprId>,
        is_count: bool,
        inclusive: bool,
        range: ExprId,
        span: Span,
    ) -> Option<Node> {
        let mut place = base;
        let ty = loop {
            let ty = self.shallow(self.body[place].ty);
            match self.db.types.kind(ty) {
                TyKind::Slice(_) | TyKind::Str => break ty,
                TyKind::Array(elem, _) => break self.intern(TyKind::Slice(elem)),
                TyKind::Record { union: false, .. } if place == base => {
                    return Some(self.slice_tuple(base, start, end, is_count, inclusive, range, span));
                }
                _ => {}
            }
            // An `Index` of its own comes before what it dereferences to.
            if let Some(def) = self.db.core_def("Index")
                && self.may_implement(ty, def)
            {
                return None;
            }
            place = self.deref_target(place)?;
        };
        if is_count && start.is_none() {
            return Some(self.fail(self.span(range), BodyErrorKind::CountWithoutStart));
        }
        let usize_ty = self.usize();
        let start = start.map(|start| self.expr(start, Want::To(usize_ty)));
        let end = end.map(|end| self.expr(end, Want::To(usize_ty)));
        Some(self.node(Kind::Slice { base: place, start, end, is_count, inclusive }, ty, span))
    }

    /// `t[a..b]` of a tuple, whose bounds are known (spec 9.7.9).
    #[expect(clippy::too_many_arguments, reason = "they are the parts of the range")]
    fn slice_tuple(
        &mut self,
        base: Node,
        start: Option<ExprId>,
        end: Option<ExprId>,
        is_count: bool,
        inclusive: bool,
        range: ExprId,
        span: Span,
    ) -> Node {
        let ty = self.shallow(self.body[base].ty);
        let TyKind::Record { fields, .. } = self.db.types.kind(ty) else { return self.failed_here(span) };
        let fields = self.db.types.list(fields).to_vec();
        if fields.iter().any(|(name, _)| matches!(name, Field::Named(_))) {
            let ty = self.show(ty);
            return self.fail(self.body[base].span, BodyErrorKind::NotIndexable { ty });
        }
        let usize_ty = self.usize();
        let bound = |this: &mut Self, expr: Option<ExprId>, default: usize| match expr {
            None => Ok(default as i128),
            Some(expr) => {
                let value = this.lower(|lower| lower.value_of(expr, usize_ty))?;
                match this.db.types.value(value).as_constant() {
                    Some(value) => Ok(value),
                    None => {
                        let span = this.span(expr);
                        let what = this.source(span);
                        Err(this.error(span, BodyErrorKind::NotYet { what }))
                    }
                }
            }
        };
        let (low, high) = match (bound(self, start, 0), bound(self, end, fields.len())) {
            (Ok(low), Ok(high)) => (low, high),
            (Err(reported), _) | (_, Err(reported)) => {
                let ty = self.db.types.error(reported);
                return self.node(Kind::Error, ty, span);
            }
        };
        let high = high.saturating_add(if is_count { low } else { 0 });
        let high = high.saturating_add(i128::from(inclusive && end.is_some()));
        if (low > high) || (high > fields.len() as i128) {
            let kind = BodyErrorKind::TupleBounds { len: fields.len() };
            return self.fail(self.span(range), kind);
        }
        let (start, end) = (low as usize, high as usize);
        let tys: Vec<(Field, TyId)> = fields[start..end]
            .iter()
            .enumerate()
            .map(|(index, &(_, ty))| (Field::Index(index as u32), ty))
            .collect();
        let fields = self.db.types.list_of(&tys);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let kind = Kind::TupleSlice { base, start: start as u32, end: end as u32 };
        self.node(kind, ty, span)
    }

    // ---------------------------------------------------------------------
    // Iteration

    /// The iterator that `for` takes from `value` (spec 9.11.5), and its type.
    pub fn iterator(&mut self, value: Node, span: Span) -> Option<Node> {
        let ty = self.known(self.body[value].ty, span);
        let through = |this: &mut Self, mutable: bool| {
            let (name, method, iter) = match mutable {
                true => ("IterableMut", "iter_mut", "IterMut"),
                false => ("Iterable", "iter", "Iter"),
            };
            let def = this.core_trait(name).ok()?;
            let mut place = this.deref_of(value);
            for _ in 0..=DEREFS {
                let ty = this.shallow(this.body[place].ty);
                if this.may_implement(ty, def) {
                    let trait_ref = TraitRef {
                        def,
                        args: List::EMPTY,
                        fixed: List::EMPTY,
                        notrap: false,
                    };
                    this.implements(ty, trait_ref, span);
                    let ret = this.assoc(ty, def, List::EMPTY, iter);
                    this.select();
                    let callee = this.trait_method(def, method, ty, List::EMPTY).ok()?;
                    if mutable {
                        this.make_mutable(place, span);
                    }
                    let receiver = this.borrow(mutable, place);
                    return Some(this.node(Kind::Call { callee, args: vec![receiver] }, ret, span));
                }
                place = this.deref_target(place)?;
            }
            None
        };
        let iterator = self.core_trait("Iterator").ok()?;
        match self.kind(ty) {
            TyKind::Error(_) => None,
            TyKind::Ref { mutable: false, .. } => through(self, false),
            TyKind::Ref { mutable: true, to, .. } => {
                through(self, true).or_else(|| self.may_implement(to, iterator).then_some(value))
            }
            _ if self.may_implement(ty, iterator) => Some(value),
            _ => {
                let def = self.core_trait("IntoIterator").ok()?;
                if !self.may_implement(ty, def) {
                    return None;
                }
                let trait_ref = TraitRef {
                    def,
                    args: List::EMPTY,
                    fixed: List::EMPTY,
                    notrap: false,
                };
                self.implements(ty, trait_ref, span);
                let ret = self.assoc(ty, def, List::EMPTY, "IntoIter");
                self.select();
                let callee = self.trait_method(def, "into_iter", ty, List::EMPTY).ok()?;
                Some(self.node(Kind::Call { callee, args: vec![value] }, ret, span))
            }
        }
    }

    /// Whether `ty` is `Copy`, as far as this body knows.
    pub fn is_copy(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        match self.db.core_def("Copy") {
            Some(copy) => traits::solve(self.db, self.env, copy, List::EMPTY, ty) != Answer::No,
            None => true,
        }
    }

    /// The value of a constant that a pattern compares with, when it is known.
    pub fn constant_value(&mut self, def: DefId) -> Option<i128> {
        match self.db.const_item(def).kind {
            ConstKind::Value { value: Some(value), .. } => self.db.types.value(value).as_constant(),
            _ => None,
        }
    }
}
