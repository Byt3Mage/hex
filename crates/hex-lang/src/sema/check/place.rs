//! Places: the expressions that name a location, which can be assigned to
//! and borrowed with `&mut`. A place is mutable when it is a `var` local,
//! or is reached from one, or is reached through a
//! `&mut` reference or a raw pointer. Reaching it through a `&` reference
//! makes it immutable, whatever is behind.
//!
//! A union field is never a place. Reading it gives a fresh optional, so
//! assigning to it or borrowing it would act on that copy and leave the
//! union unchanged. Both are errors: a union changes by assigning a whole
//! variant, and there are no references into union payloads.

use super::Checker;
use crate::{
    sema::{errors::SemaErrorKind, tables::builtins::Special, thir::Value, ty::TyKind},
    syntax::ast::*,
};

/// Whether an expression names a location, and whether it may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Place {
    Mutable,
    Immutable,
    /// A value with no location of its own, such as `f()` or `1 + 2`.
    Temporary,
    /// A read of a union field, such as `u.a`. A value like a temporary,
    /// but one that looks like a place, so it cannot be borrowed either.
    Payload,
}

impl Checker<'_> {
    /// What kind of place `expr` is. The expression must have been checked.
    pub(super) fn place(&mut self, expr: ExprId) -> Place {
        let ast = self.ast();
        match ast.ast[expr].kind {
            ExprKind::Paren(inner) => self.place(inner),
            ExprKind::Name(_) => match self.t().values.get(&expr).cloned() {
                Some(Value::Local(local)) => {
                    let declared_var = self.res.locals[local.index()].mutable;
                    match declared_var || self.mutable_locals.contains(&local) {
                        true => Place::Mutable,
                        false => Place::Immutable,
                    }
                }
                _ => Place::Temporary,
            },
            ExprKind::Field { base, .. } => match self.t().fields.get(&expr).copied() {
                Some(access) if access.union => Place::Payload,
                access => self.through_refs(base, access.map_or(0, |a| a.derefs)),
            },
            // `@field(x, name)` is the place `x.name` is.
            ExprKind::Builtin { ref args, .. }
                if self.t().specials.get(&expr).is_some_and(|s| s.which == Special::Field) =>
            {
                match self.t().fields.get(&expr).copied() {
                    Some(access) if access.union => Place::Payload,
                    access => self.through_refs(args[0], access.map_or(0, |a| a.derefs)),
                }
            }
            ExprKind::Index { base, .. } => {
                let base_ty = self.t().expr_ty[&base];
                let (_, derefs) = self.strip_refs(base_ty);
                self.through_refs(base, derefs)
            }
            ExprKind::Unary { op: UnOp::Deref, operand } => match self.operand_kind(operand) {
                TyKind::Ref { mutable: true, .. } | TyKind::Raw(_) => Place::Mutable,
                TyKind::Ref { mutable: false, .. } => Place::Immutable,
                _ => Place::Temporary,
            },
            _ => Place::Temporary,
        }
    }

    /// The kind of the type of `operand`, already checked.
    fn operand_kind(&mut self, operand: ExprId) -> TyKind {
        let ty = self.t().expr_ty[&operand];
        self.kind(ty)
    }

    /// The kind of place reached from `base` after looking through `derefs`
    /// references: the last reference decides, and with none, `base`
    /// itself does.
    fn through_refs(&mut self, base: ExprId, derefs: u32) -> Place {
        if derefs == 0 {
            return match self.place(base) {
                // A field of a temporary or of a payload is still a value
                // to read.
                Place::Temporary | Place::Payload => Place::Immutable,
                place => place,
            };
        }
        let mut ty = self.t().expr_ty[&base];
        let mut last = Place::Immutable;
        for _ in 0..derefs {
            match self.kind(ty) {
                TyKind::Ref { mutable, to } => {
                    last = if mutable { Place::Mutable } else { Place::Immutable };
                    ty = to;
                }
                _ => break,
            }
        }
        last
    }

    /// Requires `expr` to be a mutable place, as the target of an
    /// assignment or a `&mut` borrow. `what` names the action for the
    /// message, such as "assign to".
    pub(super) fn require_mutable(&mut self, expr: ExprId, what: &'static str) {
        match self.place(expr) {
            Place::Mutable => {}
            Place::Immutable => {
                self.fail(expr, SemaErrorKind::Immutable { what });
            }
            Place::Temporary => {
                self.fail(expr, SemaErrorKind::NotAPlace);
            }
            Place::Payload => {
                self.fail(expr, SemaErrorKind::PayloadNotAPlace);
            }
        }
    }

    /// Marks every local the pattern binds as declared with `var`.
    pub(super) fn mark_mutable(&mut self, pat: PatId) {
        for local in self.bound_locals(pat) {
            self.mutable_locals.insert(local);
        }
    }
}
