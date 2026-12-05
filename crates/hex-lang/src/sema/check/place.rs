//! Places: the nodes that name a location, which can be assigned to and
//! borrowed with `&mut`. A place is mutable when it is a `var` local, or is
//! reached from one, or is reached through a `&mut` reference or a raw
//! pointer. Reaching it through a `&` reference makes it immutable,
//! whatever is behind. Every reference looked through is a `Deref` node,
//! so the innermost `Deref` on the way to a place decides.
//!
//! A union field is never a place. Reading it gives a fresh optional, so
//! assigning to it or borrowing it would act on that copy and leave the
//! union unchanged. Both are errors: a union changes by assigning a whole
//! variant, and there are no references into union payloads.

use super::Checker;
use crate::sema::{
    errors::SemaErrorKind,
    thir::{TExprId, TExprKind},
    ty::TyKind,
};

/// Whether a node names a location, and whether it may change.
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
    /// What kind of place `node` is.
    pub(super) fn place(&mut self, node: TExprId) -> Place {
        match self.out[node].kind {
            TExprKind::Local(local) => match self.out[local].mutable {
                true => Place::Mutable,
                false => Place::Immutable,
            },
            // A part of a temporary or of a payload is still a value to read.
            TExprKind::Field { base, .. } | TExprKind::Index { base, .. } => match self.place(base) {
                Place::Temporary | Place::Payload => Place::Immutable,
                place => place,
            },
            TExprKind::Deref(operand) => {
                let ty = self.out[operand].ty;
                match self.kind(ty) {
                    TyKind::Ref { mutable: true, .. } | TyKind::Raw(_) => Place::Mutable,
                    TyKind::Ref { mutable: false, .. } => Place::Immutable,
                    _ => Place::Temporary,
                }
            }
            TExprKind::UnionField { .. } => Place::Payload,
            _ => Place::Temporary,
        }
    }

    /// Requires `node` to be a mutable place, as the target of an
    /// assignment or a `&mut` borrow. `what` names the action for the
    /// message, such as "assign to".
    pub(super) fn require_mutable(&mut self, node: TExprId, what: &'static str) {
        let kind = match self.place(node) {
            Place::Mutable => return,
            Place::Immutable => SemaErrorKind::Immutable { what },
            Place::Temporary => SemaErrorKind::NotAPlace,
            Place::Payload => SemaErrorKind::PayloadNotAPlace,
        };
        let span = self.out[node].span;
        self.error(span, kind);
    }
}
