//! `?t`, `t!e`, `*own t`, `*t`, `*mut t`, and `[t; n]`, where `t`, `e`, or `n` is a value
//! that code computes while it runs at compile time (spec 7.5.9). One whose parts are all
//! known where it is written is a type like any other, which `types::lower` reads.

use hex_syntax::{
    ast::{ExprId, UnOp},
    span::Span,
    visit::{Child, for_each_child},
};

use super::{
    BodyErrorKind, Checker, Want,
    tree::{FnRef, Kind, Node, Stands},
};
use crate::{
    resolve::Res,
    types::ty::{Arg, TyKind},
};

impl Checker<'_> {
    /// `op operand` where a value is written, for an operator that makes a type.
    pub fn derived_type(&mut self, expr: ExprId, op: UnOp, operand: ExprId) -> Node {
        let is_written = self.lower(|lower| lower.is_type_expr(operand));
        if !self.in_comptime || (is_written && !self.names_local(operand)) {
            return self.type_value(expr);
        }
        let span = self.span(expr);
        let value = self.expr(operand, Want::Nothing);
        let ty = self.known(self.body[value].ty, self.span(operand));
        let name = match (self.kind(ty), op) {
            (TyKind::Error(_), _) => return self.node(Kind::Error, ty, span),
            (TyKind::Type(_), UnOp::Optional) => "optional_of",
            (TyKind::Type(_), UnOp::RawOwn) => "own_of",
            (TyKind::Type(_), UnOp::RawMut) => "raw_mut_of",
            (TyKind::Type(_), _) => "raw_of",
            // What a pointer points at.
            (_, UnOp::Deref) => return self.deref_value(value, span),
            _ => return self.not_a_value(expr),
        };
        self.make_type(name, vec![value], span)
    }

    /// `ok!error` where a value is written.
    pub fn result_type(&mut self, expr: ExprId, ok: ExprId, error: ExprId) -> Node {
        let span = self.span(expr);
        let mut is_known = true;
        for part in [ok, error] {
            let is_written = self.lower(|lower| lower.is_type_expr(part));
            if !is_written && !self.in_comptime {
                return self.not_a_result(part);
            }
            is_known &= is_written && (!self.in_comptime || !self.names_local(part));
        }
        if is_known {
            return self.type_value(expr);
        }
        let mut parts = Vec::with_capacity(2);
        for part in [ok, error] {
            let value = self.expr(part, Want::Nothing);
            let ty = self.known(self.body[value].ty, self.span(part));
            match self.kind(ty) {
                TyKind::Error(_) => return self.node(Kind::Error, ty, span),
                TyKind::Type(_) => parts.push(value),
                _ => return self.not_a_result(part),
            }
        }
        self.make_type("result_of", parts, span)
    }

    /// `part` is beside the `!` of a result type, and no type.
    fn not_a_result(&mut self, part: ExprId) -> Node {
        let span = self.span(part);
        let name = self.source(span);
        self.fail(span, BodyErrorKind::NotAResult { name })
    }

    /// `[elem; len]` where a value is written.
    pub fn array_type(&mut self, expr: ExprId, elem: ExprId, len: ExprId) -> Node {
        let span = self.span(expr);
        let is_written = self.lower(|lower| lower.is_type_expr(elem));
        if is_written && (!self.in_comptime || !(self.names_local(elem) || self.names_local(len))) {
            return self.type_value(expr);
        }
        let not_a_type = |this: &mut Self| {
            let (elem, len) = (this.source(this.span(elem)), this.source(this.span(len)));
            this.fail(span, BodyErrorKind::ArrayTypeValue { elem, len })
        };
        if !self.in_comptime {
            return not_a_type(self);
        }
        let value = self.expr(elem, Want::Nothing);
        let ty = self.known(self.body[value].ty, self.span(elem));
        match self.kind(ty) {
            TyKind::Error(_) => return self.node(Kind::Error, ty, span),
            TyKind::Type(_) => {}
            _ => return not_a_type(self),
        }
        let usize_ty = self.usize();
        let len = self.expr(len, Want::To(usize_ty));
        self.make_type("array_of", vec![value, len], span)
    }

    /// Whether `expr` names a local that has its value only when the code runs.
    fn names_local(&self, expr: ExprId) -> bool {
        if let Some(&Res::Local(local)) = self.res.names.get(&expr) {
            return matches!(self.stands_for(local), Stands::Local(_));
        }
        let mut found = false;
        for_each_child(&self.parsed.ast, expr, |child| {
            found |= match child {
                Child::Expr(child) => self.names_local(child),
                // It is code of its own.
                Child::Block(_) => true,
            };
        });
        found
    }

    /// A call of the function `name` of `core::mem` that makes a type of `args`.
    fn make_type(&mut self, name: &str, args: Vec<Node>, span: Span) -> Node {
        let Some(def) = self.db.core_path(&["mem", name]) else {
            return self.fail(span, BodyErrorKind::MissingCore { name: format!("mem::{name}") });
        };
        let ty = self.type_ty();
        let own = self.db.types.list_of(&[Arg::Ty(ty)]);
        self.node(Kind::Call { callee: FnRef { def, args: own }, args }, ty, span)
    }
}
