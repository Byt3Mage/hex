//! Operators (spec 9.3, 9.4) and indexing (9.7).
//!
//! On the built-in types that have an operator it is an operation of its own.
//! On any other type it is a call of the trait's method. An operand is not
//! converted to the type the operator takes, except by what a literal's type
//! may still be.

use hex_syntax::{
    ast::{BinOp, ExprId, ExprKind, Ident, UnOp},
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    goals::{Cause, Goal, GoalKind},
    places::DEREFS,
    tree::{Deciding, FnRef, Kind, Node},
};
use crate::{
    resolve::DefId,
    types::{
        traits::{self, Answer},
        ty::{Arg, Field, TyId, TyKind, ValueId, VarClass},
        value::{Op, Place, Value},
    },
};

/// `base[start..end]`, as it is written.
#[derive(Clone, Copy)]
struct Slice {
    expr: ExprId,
    want: Want,
    range: ExprId,
    start: Option<ExprId>,
    end: Option<ExprId>,
    is_count: bool,
    inclusive: bool,
}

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

/// The trait of an operator and its method.
fn trait_of(op: BinOp) -> Option<(&'static str, &'static str)> {
    Some(match op {
        BinOp::Add => ("Add", "add"),
        BinOp::Sub => ("Sub", "sub"),
        BinOp::Mul => ("Mul", "mul"),
        BinOp::Div => ("Div", "div"),
        BinOp::Rem => ("Rem", "rem"),
        BinOp::BitAnd => ("BitAnd", "bit_and"),
        BinOp::BitOr => ("BitOr", "bit_or"),
        BinOp::BitXor => ("BitXor", "bit_xor"),
        BinOp::Shl => ("Shl", "shl"),
        BinOp::Shr => ("Shr", "shr"),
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

/// The right operand of an arithmetic operator, checked.
enum Operand {
    /// Of an operator of the built-in types.
    Direct(Node),
    /// For the method of the operator's trait, by the trait and the name, which
    /// `ty` implements with the arguments `args`.
    Through {
        ty: TyId,
        args: List<Arg>,
        method: (DefId, &'static str),
        value: Node,
    },
}

impl Checker<'_> {
    pub fn binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, want: Want, span: Span) -> Node {
        match op {
            BinOp::And | BinOp::Or => {
                let ty = self.bool();
                let lhs = self.expr(lhs, Want::To(ty));
                let rhs = self.expr(rhs, Want::To(ty));
                self.node(Kind::Binary { op, lhs, rhs }, ty, span)
            }
            BinOp::Eq | BinOp::Ne if self.compares_types(lhs) || self.compares_types(rhs) => match self.in_comptime {
                true => self.same_type(op, lhs, rhs, span),
                false => self.fail(span, BodyErrorKind::TypeAtRunTime),
            },
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.compare(op, lhs, rhs, span),
            BinOp::Concat => self.concat(lhs, rhs, want, span),
            _ => self.arithmetic(op, lhs, rhs, span),
        }
    }

    fn compares_types(&mut self, expr: ExprId) -> bool {
        self.lower(|lower| lower.is_type_expr(expr))
    }

    fn no_operator(&mut self, op: &'static str, lhs: TyId, rhs: TyId, span: Span) -> Node {
        let kind = BodyErrorKind::NoOperator { op, lhs: self.show(lhs), rhs: self.show(rhs) };
        self.fail(span, kind)
    }

    /// Whether one of the operands has an error, which is reported. One that is checked in
    /// each instance, with no type that is expected of it, has none to compute with.
    pub fn failed_operand(&mut self, nodes: &[Node], span: Span) -> Option<Node> {
        for &node in nodes {
            if let Kind::Varying(index) = self.body[node].kind
                && !self.body.varying[index as usize].is_expected
            {
                return Some(self.fail(self.body[node].span, BodyErrorKind::VaryingOperand));
            }
        }
        let failed = nodes.iter().copied().find(|&node| self.is_error(self.body[node].ty))?;
        let ty = self.body[failed].ty;
        Some(self.node(Kind::Error, ty, span))
    }

    /// A comparison (spec 9.4.1). The operands are of one type.
    fn compare(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let is_eq = matches!(op, BinOp::Eq | BinOp::Ne);
        let name = match self.parsed.ast[rhs].kind {
            ExprKind::Variant(name) if is_eq => Some(name),
            _ => None,
        };
        let lhs = self.expr(lhs, Want::Nothing);
        let lhs = self.plain(lhs);
        if let Some(name) = name
            && let Some(error) = self.only_a_variant(self.body[lhs].ty, name)
        {
            let error = self.compared_variant(error, op, name);
            return self.fail(self.span(rhs), error);
        }
        let rhs = self.expr(rhs, Want::Hint(self.body[lhs].ty));
        let rhs = self.plain(rhs);
        if matches!(self.kind_of(lhs), TyKind::Never) || matches!(self.kind_of(rhs), TyKind::Never) {
            // An operand that does not finish.
            let ty = self.bool();
            return self.node(Kind::Binary { op, lhs, rhs }, ty, span);
        }
        if let Some(failed) = self.failed_operand(&[lhs, rhs], span) {
            return failed;
        }
        // Two types that are computed. `binary` tells one that is written.
        let is_type = |node: Node| matches!(self.kind_of(node), TyKind::Type(_));
        if is_eq && is_type(lhs) && is_type(rhs) {
            return match self.in_comptime {
                true => self.compared_types(op, lhs, rhs, span),
                false => self.fail(span, BodyErrorKind::TypeAtRunTime),
            };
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
        let mut cause = BodyErrorKind::NoOperator {
            op: symbol(op),
            lhs: self.show(ty),
            rhs: self.show(ty),
        };
        if let Some(name) = name
            && self.variant(ty, name.name).is_some()
        {
            cause = self.compared_variant(cause, op, name);
        }
        let direct = match self.db.types.kind(ty) {
            TyKind::Simd(lane, lanes) => {
                let Some(def) = self.db.core_path(&["vector", "Mask"]) else {
                    return self.fail(span, BodyErrorKind::MissingCore { name: "vector::Mask".to_string() });
                };
                let args = self.db.types.list_of(&[Arg::Ty(lane), Arg::Value(lanes)]);
                let mask = self.intern(TyKind::Named { def, args });
                return self.node(Kind::Binary { op, lhs, rhs }, mask, span);
            }
            TyKind::Int { .. }
            | TyKind::Size { .. }
            | TyKind::Float { .. }
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Module
            | TyKind::Void
            | TyKind::Var { .. } => true,
            TyKind::Array(..) | TyKind::Slice(_) | TyKind::Record { .. } | TyKind::Raw { .. } => {
                let name = if is_eq { "Eq" } else { "Ord" };
                let Ok(def) = self.core_trait(name) else {
                    return self.node(Kind::Binary { op, lhs, rhs }, bool_ty, span);
                };
                // Their parts are compared, each with its own operator.
                self.operator_goal(ty, def, List::EMPTY, cause.clone(), span);
                true
            }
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

    /// Why `.name` cannot be compared with a `ty`, when it is a variant of `ty` or of what
    /// `ty` refers to, and `@tag` could tell.
    fn only_a_variant(&mut self, ty: TyId, name: Ident) -> Option<BodyErrorKind> {
        let mut union = self.shallow(ty);
        while let TyKind::Ref { to, .. } = self.kind(union) {
            union = self.shallow(to);
        }
        let (_, part) = self.variant(union, name.name)?;
        let text = self.db.text(name.name).to_string();
        match self.kind(part.ty) {
            TyKind::Error(_) => None,
            _ if union != self.shallow(ty) => Some(BodyErrorKind::VariantNeedsType { name: text }),
            TyKind::Void => None,
            _ => Some(BodyErrorKind::PayloadNeeded { name: text, ty: self.show(part.ty) }),
        }
    }

    fn compared_variant(&self, error: BodyErrorKind, op: BinOp, name: Ident) -> BodyErrorKind {
        let name = self.db.text(name.name).to_string();
        BodyErrorKind::ComparedVariant { error: Box::new(error), op: symbol(op), name }
    }

    /// `ty` must implement the trait of an operator; `cause` is the error when
    /// it does not.
    fn operator_goal(&mut self, ty: TyId, def: DefId, args: List<Arg>, cause: BodyErrorKind, span: Span) {
        let mut goal = Goal::new(GoalKind::Trait { ty, def, args }, span);
        goal.cause = Some(Cause::Error(cause));
        self.goals.push(goal);
        self.select();
    }

    /// Whether an operator of the built-in types may have an operand of the
    /// type `ty`, which one on vectors has in each lane.
    fn is_operand(&self, ty: TyId, needs: Needs) -> bool {
        let lane = match self.kind(ty) {
            TyKind::Simd(lane, _) => self.kind(lane),
            kind => kind,
        };
        has(lane, needs)
    }

    /// Whether `op` on operands of these types is an operation of the built-in
    /// types, which are then of one type, but for a shift's amount.
    fn is_direct(&mut self, op: BinOp, lhs: TyId, rhs: TyId) -> bool {
        if !self.is_operand(lhs, needs(op)) {
            return false;
        }
        if matches!(op, BinOp::Shl | BinOp::Shr | BinOp::ShlSat) {
            if let TyKind::Simd(_, lanes) = self.kind(lhs) {
                let TyKind::Simd(_, own) = self.kind(rhs) else { return false };
                return self.is_operand(rhs, Needs::Int) && self.equate_values(lanes, own);
            }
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

    fn arithmetic(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let lhs = self.expr(lhs, Want::Nothing);
        self.known(self.body[lhs].ty, at);
        let lhs = self.plain(lhs);
        let ty = self.shallow(self.body[lhs].ty);
        if let Some(failed) = self.failed_operand(&[lhs], span) {
            self.expr(rhs, Want::Hint(self.body[failed].ty));
            return failed;
        }
        if self.kind(ty) == TyKind::Never {
            let rhs = self.expr(rhs, Want::Nothing);
            return self.node(Kind::Binary { op, lhs, rhs }, ty, span);
        }
        match self.second_operand(op, ty, rhs, span) {
            Ok(Operand::Direct(rhs)) => {
                let ty = self.shallow(ty);
                self.node(Kind::Binary { op, lhs, rhs }, ty, span)
            }
            Ok(Operand::Through { ty, args, method, value }) => {
                let ret = self.assoc(ty, method.0, args, "Output");
                self.select();
                let Ok(callee) = self.trait_method(method.0, method.1, ty, args) else {
                    return self.failed_here(span);
                };
                let args = vec![self.passed(lhs), value];
                self.node(Kind::Call { callee, args }, ret, span)
            }
            Err(failed) => failed,
        }
    }

    /// The method that adds the count of a range to `start`, which is of the same
    /// type (spec 9.7.7). `None` for an addition of the built-in types, and for
    /// a type that has none, which is reported.
    pub fn count_method(&mut self, start: Node, span: Span) -> Option<FnRef> {
        let ty = self.known(self.body[start].ty, self.body[start].span);
        if self.is_error(ty) || (self.kind(ty) == TyKind::Never) || self.is_operand(ty, Needs::Number) {
            return None;
        }
        let def = self.core_trait("Add").ok()?;
        let args = self.db.types.list_of(&[Arg::Ty(ty)]);
        let shown = self.show(ty);
        let cause = BodyErrorKind::NoOperator { op: "+", lhs: shown.clone(), rhs: shown };
        if !self.may_implement(ty, def) {
            self.error(span, cause);
            return None;
        }
        self.operator_goal(ty, def, args, cause.clone(), span);
        let sum = self.assoc(ty, def, args, "Output");
        self.select();
        if !self.unify(sum, ty) {
            self.error(span, cause);
            return None;
        }
        self.trait_method(def, "add", ty, args).ok()
    }

    /// The right operand `rhs` of `op`, whose left one has the type `ty`, and
    /// what does the operation. `Err` when nothing does, which is reported.
    fn second_operand(&mut self, op: BinOp, ty: TyId, rhs: ExprId, span: Span) -> Result<Operand, Node> {
        let mut given = Ok(rhs);
        if self.is_operand(ty, needs(op)) || trait_of(op).is_none() {
            let value = self.expr(rhs, Want::Nothing);
            let value = self.plain(value);
            if let Some(failed) = self.failed_operand(&[value], span) {
                return Err(failed);
            }
            if matches!(self.kind_of(value), TyKind::Never) || self.is_direct(op, ty, self.body[value].ty) {
                if op == BinOp::ShlSat {
                    self.after.amounts.push(value);
                }
                return Ok(Operand::Direct(value));
            }
            // It may still be of a type that a number has an impl for.
            given = Err(value);
        }
        // The operators with no trait are for the integers alone (spec 13.2.2).
        let Some((name, method)) = trait_of(op) else {
            let own = given.map_or_else(|value| self.body[value].ty, |_| ty);
            return Err(self.no_operator(symbol(op), ty, own, span));
        };
        let ty = self.settle_number(ty);
        let Ok(def) = self.core_trait(name) else { return Err(self.failed_here(span)) };
        let (args, value) = self.operand(symbol(op), def, ty, given, span)?;
        let value = self.passed(value);
        Ok(Operand::Through { ty, args, method: (def, method), value })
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
        let known = self.probe(|this| {
            // Only what the impls say, before the operand says anything.
            this.implements(ty, def, args, span);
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
        let hint = match want.ty().map(|ty| (ty, self.kind(ty))) {
            Some((_, TyKind::Array(elem, _))) => {
                let len = self.fresh_value();
                Want::Hint(self.intern(TyKind::Array(elem, len)))
            }
            Some((error, TyKind::Error(_))) => Want::Hint(error),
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
        let hint = self.plain_hint(want);
        let operand = self.expr(operand, hint);
        self.known(self.body[operand].ty, at);
        let operand = self.plain(operand);
        let ty = self.shallow(self.body[operand].ty);
        let kind = self.kind(ty);
        if matches!(kind, TyKind::Error(_)) {
            return self.node(Kind::Error, ty, span);
        }
        let (symbol, name, method, direct) = match op {
            UnOp::Neg => {
                let lane = match kind {
                    TyKind::Simd(lane, _) => self.kind(lane),
                    kind => kind,
                };
                let is_signed = matches!(
                    lane,
                    TyKind::Int { signed: true, .. }
                        | TyKind::Size { signed: true }
                        | TyKind::Float { .. }
                        | TyKind::Var { .. }
                );
                ("-", "Neg", "neg", is_signed)
            }
            _ => ("~", "BitNot", "bit_not", self.is_operand(ty, Needs::Int)),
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

    /// `lhs op= rhs`, which is `lhs = (lhs op rhs)` with the place found once
    /// (spec 9.3.8, 10.4.6).
    pub fn compound(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let place = self.expr(lhs, Want::Nothing);
        let ty = self.known(self.body[place].ty, at);
        if self.is_error(ty) {
            self.expr(rhs, Want::Hint(ty));
            return self.node(Kind::Error, ty, span);
        }
        if !self.body.is_place(place) {
            let kind = self.not_assigned(place, at);
            return self.fail(at, kind);
        }
        if let TyKind::Pattern { base, .. } = self.db.types.kind(ty) {
            self.expr(rhs, Want::Hint(base));
            let kind = BodyErrorKind::PatternCompound {
                op: symbol(op),
                ty: self.show(ty),
                base: self.show(base),
            };
            return self.fail(span, kind);
        }
        self.make_mutable(place, at);
        self.after.changed.push((place, false));
        let void = self.void();
        let (value, method) = match self.second_operand(op, ty, rhs, span) {
            Ok(Operand::Direct(value)) => (value, None),
            Ok(Operand::Through { ty, args, method, value }) => {
                let result = self.assoc(ty, method.0, args, "Output");
                self.select();
                if !self.unify(result, ty) {
                    let kind = BodyErrorKind::CompoundResult {
                        op: symbol(op),
                        ty: self.show(ty),
                        result: self.show(result),
                    };
                    return self.fail(span, kind);
                }
                let Ok(method) = self.trait_method(method.0, method.1, ty, args) else {
                    return self.failed_here(span);
                };
                (value, Some(method))
            }
            Err(failed) => return failed,
        };
        self.node(Kind::AssignOp { op, place, value, method }, void, span)
    }

    // ---------------------------------------------------------------------
    // Indexing

    /// `expr`, which is `base[index]`
    pub fn index(&mut self, expr: ExprId, base: ExprId, index: ExprId, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let at = self.span(base);
        let base = self.expr(base, Want::Nothing);
        let base = self.peel(base, at);
        let ty = self.shallow(self.body[base].ty);
        if self.is_error(ty) {
            self.expr(index, Want::Hint(ty));
            return self.node(Kind::Error, ty, span);
        }
        if let ExprKind::Range { start, end, is_count, inclusive } = parsed.ast[index].kind {
            let written = Slice {
                expr,
                want,
                range: index,
                start,
                end,
                is_count,
                inclusive,
            };
            if let Some(node) = self.slice(base, written) {
                return node;
            }
        }
        let mut place = base;
        for _ in 0..=DEREFS {
            let ty = self.shallow(self.body[place].ty);
            if let TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Simd(elem, _) = self.db.types.kind(ty) {
                let hint = Want::Hint(self.usize());
                let index = self.expr(index, hint);
                return match self.position(index) {
                    Ok(index) => self.node(Kind::Index { base: place, index }, elem, span),
                    Err(failed) => failed,
                };
            }
            if let Some(node) = self.index_through(place, index, span) {
                return node;
            }
            match self.target(place) {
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
        let ty = self.show(ty);
        let failed = self.fail(at, BodyErrorKind::NotIndexable { ty });
        self.expr(index, Want::Hint(self.body[failed].ty));
        failed
    }

    /// `index` as the `usize` it stands for: an index and a bound of a slice are of any
    /// integer type, and of `usize` when nothing else says which (spec 9.7.4). `Err` for
    /// one that is no integer, which is reported.
    fn position(&mut self, index: Node) -> Result<Node, Node> {
        let index = self.plain(index);
        let (ty, span) = (self.body[index].ty, self.body[index].span);
        let usize_ty = self.usize();
        if matches!(self.kind(ty), TyKind::Never) || self.unify(ty, usize_ty) {
            return Ok(index);
        }
        if let Some(failed) = self.failed_operand(&[index], span) {
            return Err(failed);
        }
        let ty = self.resolve(ty);
        if !matches!(self.core_answer(ty, &["num", "Int"]), Answer::Yes(_)) {
            let is_range = matches!(self.kind(ty), TyKind::Named { .. })
                && (self.core_answer(ty, &["slice", "SliceRange"]) != Answer::No);
            let found = self.show(ty);
            return Err(self.fail(span, BodyErrorKind::NotAnIndex { found, is_range }));
        }
        let Some(def) = self.db.core_path(&["slice", "position"]) else {
            let name = "slice::position".to_string();
            return Err(self.fail(span, BodyErrorKind::MissingCore { name }));
        };
        let args = self.db.types.list_of(&[Arg::Ty(ty)]);
        let callee = FnRef { def, args };
        Ok(self.node(Kind::Call { callee, args: vec![index] }, usize_ty, span))
    }

    /// The place that the `Index` of the type of `base` gives, or `None` when
    /// it has none.
    fn index_through(&mut self, base: Node, index: ExprId, span: Span) -> Option<Node> {
        let ty = self.shallow(self.body[base].ty);
        let def = self.db.core_def("Index")?;
        if !self.may_implement(ty, def) {
            return None;
        }
        let (args, index) = match self.operand("[]", def, ty, Ok(index), span) {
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
        self.body.overloaded.insert(call);
        let place = self.deref_of(call);
        self.body[place].span = span;
        Some(place)
    }

    /// `written`, a slice of an array, a slice, a `str`, or a tuple. `None` for
    /// another type, which may have an `Index` that takes a range.
    fn slice(&mut self, base: Node, written: Slice) -> Option<Node> {
        let Slice { expr, want, range, start, end, is_count, inclusive } = written;
        let span = self.span(expr);
        let mut place = base;
        let ty = loop {
            let ty = self.shallow(self.body[place].ty);
            match self.db.types.kind(ty) {
                TyKind::Slice(_) | TyKind::Str => break ty,
                TyKind::Array(elem, _) => break self.intern(TyKind::Slice(elem)),
                TyKind::Record { union: false, .. } if place == base => {
                    return Some(self.slice_tuple(base, written));
                }
                _ => {}
            }
            // An `Index` of its own comes before what it dereferences to.
            if let Some(def) = self.db.core_def("Index")
                && self.may_implement(ty, def)
            {
                return None;
            }
            if (place == base) && self.is_opaque(ty) && (self.target(place).is_none()) {
                // It is a tuple, or nothing that has slices.
                let on = self.asked_of(None, ty);
                return Some(self.vary(expr, Deciding::Again, on, want.ty(), span));
            }
            place = self.target(place)?;
        };
        if is_count && start.is_none() {
            return Some(self.fail(self.span(range), BodyErrorKind::CountWithoutStart));
        }
        // Both bounds are of one type, as in any range.
        let hint = Want::Hint(self.usize());
        let start = start.map(|start| self.expr(start, hint));
        let start = start.map(|start| self.plain(start));
        let end = end.map(|end| self.expr(end, start.map_or(hint, |start| Want::Hint(self.body[start].ty))));
        let end = end.map(|end| self.plain(end));
        if let (Some(start), Some(end)) = (start, end) {
            self.same(end, self.body[start].ty);
        }
        let start = start.map(|start| self.position(start)).transpose();
        let end = end.map(|end| self.position(end)).transpose();
        Some(match (start, end) {
            (Ok(start), Ok(end)) => self.node(Kind::Slice { base: place, start, end, is_count, inclusive }, ty, span),
            (Err(failed), _) | (_, Err(failed)) => failed,
        })
    }

    /// `written`, a slice of a tuple, whose bounds are known (spec 9.7.9).
    fn slice_tuple(&mut self, base: Node, written: Slice) -> Node {
        let Slice { expr, want, range, start, end, is_count, inclusive } = written;
        let span = self.span(expr);
        let ty = self.shallow(self.body[base].ty);
        let TyKind::Record { fields, .. } = self.db.types.kind(ty) else { return self.failed_here(span) };
        let fields = self.db.types.list(fields).to_vec();
        if fields.iter().any(|(name, _)| matches!(name, Field::Named(_))) {
            let ty = self.show(ty);
            return self.fail(self.body[base].span, BodyErrorKind::NotIndexable { ty });
        }
        let usize_ty = self.usize();
        let mut on = Vec::new();
        let mut bounds = [Some(0), Some(fields.len() as i128)];
        for (bound, own) in bounds.iter_mut().zip([start, end]) {
            let Some(own) = own else { continue };
            let of = self.value(self.span(own), |inner| inner.expr(own, Want::To(usize_ty)));
            let open = of.map_or(Vec::new(), |of| self.asked_of(Some(of), ty));
            *bound = match of {
                Some(of) if open.is_empty() => self
                    .computed(of)
                    .and_then(|data| self.db.known_at(data.into(), usize_ty)),
                _ => None,
            };
            on.extend(open);
        }
        if !on.is_empty() {
            on.sort_unstable();
            on.dedup();
            return self.vary(expr, Deciding::Again, on, want.ty(), span);
        }
        let [Some(low), Some(high)] = bounds else {
            let reported = self.failed_already(self.span(range));
            let ty = self.db.types.error(reported);
            return self.node(Kind::Error, ty, span);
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

    /// Whether `ty` is `Copy`, as far as this body knows.
    pub fn is_copy(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        match self.db.core_def("Copy") {
            Some(copy) => traits::solve(self.db, self.env, copy, List::EMPTY, ty) != Answer::No,
            None => true,
        }
    }
}
