//! Coercions (spec 9.6): what converts a value to the type expected of it, at
//! most one at each place. Anything else must be the same type, so the two
//! are unified, and that is always tried first.

use hex_syntax::{list::List, span::Span};

use super::{
    BodyErrorKind, Checker, Want,
    tree::{Coercion, Kind, Node},
};
use crate::types::{
    closures,
    subst::Subst,
    traits,
    ty::{Bounds, Field, FnMarks, TyId, TyKind, VarClass},
};

/// The type that several values agree on: the branches of an `if`, the
/// elements of an array, or the values of a loop's `break`s (spec 9.6.10).
pub struct Join {
    /// The type expected of them, when there is one.
    to: Option<TyId>,
    /// The type once it is known, for those before it.
    ty: TyId,
    /// Whether a value has set `ty`.
    set: bool,
}

impl Join {
    pub fn new(checker: &mut Checker, to: Option<TyId>) -> Join {
        let ty = match to {
            Some(to) => to,
            None => checker.fresh(),
        };
        Join { to, ty, set: false }
    }

    /// What is expected of the next value.
    pub fn want(&self) -> Want {
        match (self.to, self.set) {
            (Some(to), _) => Want::To(to),
            (None, true) => Want::Hint(self.ty),
            (None, false) => Want::Nothing,
        }
    }

    /// Adds a value, which may be a conversion of `node`.
    pub fn add(&mut self, checker: &mut Checker, node: Node) -> Node {
        let is_never = checker.kind_of(node) == TyKind::Never;
        if !is_never && !self.set {
            self.set = true;
            if self.to.is_none() {
                let ty = checker.body[node].ty;
                checker.unify(self.ty, ty);
                return node;
            }
        }
        checker.coerce(node, self.ty)
    }

    /// The type of them all, which is `never` when each is.
    pub fn finish(self, checker: &mut Checker) -> TyId {
        if self.set {
            return self.ty;
        }
        let never = checker.never();
        if self.to.is_none() {
            checker.unify(self.ty, never);
        }
        never
    }
}

impl Checker<'_> {
    /// `node` as a value of the type `to`.
    pub fn coerce(&mut self, node: Node, to: TyId) -> Node {
        let span = self.body[node].span;
        self.coerce_at(node, to, span)
    }

    /// `node` as a value of the type `to`, with any error reported at `span`.
    pub fn coerce_at(&mut self, node: Node, to: TyId, span: Span) -> Node {
        let before = self.body.diagnostics.len();
        if let Some(node) = self.convert(node, to, span) {
            return node;
        }
        if self.body.diagnostics.len() == before {
            let (expected, found) = (self.show(to), self.show(self.body[node].ty));
            self.error(span, BodyErrorKind::Mismatch { expected, found });
        }
        self.node(Kind::Error, to, span)
    }

    /// `node` as a value of the type `to`, or `None` when it cannot be one. An
    /// error may be reported then.
    fn convert(&mut self, node: Node, to: TyId, span: Span) -> Option<Node> {
        let from = self.body[node].ty;
        let (source, target) = (self.kind(from), self.kind(to));
        if (source == TyKind::Never) && (target != TyKind::Never) {
            return Some(self.coerced(Coercion::Never, node, to));
        }
        if self.unify(from, to) {
            return Some(node);
        }
        match (source, target) {
            (_, TyKind::Optional(inner)) if self.unify(from, inner) => Some(self.coerced(Coercion::Wrap, node, to)),
            (TyKind::Ref { mutable, to: from, .. }, TyKind::Ref { mutable: wants, to: into, .. }) => {
                match mutable || !wants {
                    true => self.convert_pointee(node, (mutable, from), (wants, into), to, span),
                    false => None,
                }
            }
            (TyKind::Ref { mutable, to: from, .. }, TyKind::Raw { mutable: wants, to: into }) => {
                let fits = (mutable || !wants) && self.unify(from, into);
                fits.then(|| self.coerced(Coercion::Raw, node, to))
            }
            (TyKind::Closure { id, args }, TyKind::Fn { marks, params, ret }) => {
                let (own_params, own_ret) = closures::signature(self.db, self.env, id, args);
                let own = self.intern(TyKind::Fn { marks, params: own_params, ret: own_ret });
                let wanted = self.intern(TyKind::Fn { marks, params, ret });
                if !self.unify(own, wanted) {
                    return None;
                }
                self.after.fn_values.push((id, span));
                Some(self.coerced(Coercion::Function, node, to))
            }
            (TyKind::Fn { marks, params, ret }, TyKind::Fn { marks: wanted, .. }) => {
                let weaker = FnMarks { notrap: false, ..marks };
                let own = self.intern(TyKind::Fn { marks: weaker, params, ret });
                let fits = marks.notrap && !wanted.notrap && self.unify(own, to);
                fits.then(|| self.coerced(Coercion::Weaken, node, to))
            }
            (TyKind::Record { union: true, fields: from }, TyKind::Record { union: true, fields: into }) => {
                let widened = self.widens(from, into, to, span)?;
                widened.then(|| self.coerced(Coercion::Widen, node, to))
            }
            _ => None,
        }
    }

    fn coerced(&mut self, how: Coercion, value: Node, to: TyId) -> Node {
        let span = self.body[value].span;
        self.node(Kind::Coerce { how, value }, to, span)
    }

    /// The reference `node`, whose pointee does not unify with the one that is
    /// expected, or which is `&mut` where `&` is.
    fn convert_pointee(
        &mut self,
        node: Node,
        (mutable, from): (bool, TyId),
        (wants, into): (bool, TyId),
        to: TyId,
        span: Span,
    ) -> Option<Node> {
        if self.unify(from, into) {
            // Only the mutability differs.
            let place = self.deref_of(node);
            return Some(self.borrow(wants, place));
        }
        let (source, target) = (self.kind(from), self.kind(into));
        match (source, target) {
            (TyKind::Array(elem, _), TyKind::Slice(wanted)) if self.unify(elem, wanted) => {
                return Some(self.coerced(Coercion::Slice, node, to));
            }
            (TyKind::Any { traits: own, .. }, TyKind::Any { traits, .. }) => {
                let own = traits::elaborate(self.db, self.env, own, from);
                for index in 0..traits.len() {
                    let wanted = self.db.types.trait_ref(self.db.types.at(traits, index));
                    let has = own.iter().any(|bound| {
                        let fits = (bound.def == wanted.def) && (bound.notrap || !wanted.notrap);
                        fits && self.unify_args(bound.args, wanted.args) && {
                            let fixed: Vec<_> = self.db.types.list(wanted.fixed).to_vec();
                            let given: Vec<_> = self.db.types.list(bound.fixed).to_vec();
                            fixed.iter().all(|&(item, arg)| {
                                let same = given.iter().find(|&&(other, _)| other == item);
                                same.is_some_and(|&(_, own)| {
                                    let (own, arg) = (self.db.types.list_of(&[own]), self.db.types.list_of(&[arg]));
                                    self.unify_args(own, arg)
                                })
                            })
                        }
                    });
                    if !has {
                        return None;
                    }
                }
                return Some(self.coerced(Coercion::Upcast, node, to));
            }
            (TyKind::Str | TyKind::Slice(_) | TyKind::View { .. } | TyKind::Var { class: VarClass::Any, .. }, _) => {}
            (_, TyKind::Any { traits, .. }) => {
                let from = self.settle_number(from);
                let bounds = Bounds { traits, linear: true, outlives: List::EMPTY };
                self.bounds(from, bounds, &Subst::default(), span);
                return Some(self.coerced(Coercion::Object, node, to));
            }
            _ => {}
        }
        if let TyKind::View { of, fields } = target {
            let shown = match source {
                TyKind::View { of: own, fields: given } if self.unify(own, of) => Some(given),
                _ if self.unify(from, of) => None,
                _ => return None,
            };
            let covered = |path: List<Field>| match shown {
                None => true,
                Some(given) => {
                    let path = self.db.types.list(path);
                    let mut given = self.db.types.list(given).iter();
                    given.any(|&own| path.starts_with(self.db.types.list(own)))
                }
            };
            let all = self.db.types.list(fields).iter().all(|&path| covered(path));
            return all.then(|| self.coerced(Coercion::View, node, to));
        }
        self.select();
        let place = self.deref_of(node);
        let place = self.deref_target(place)?;
        if !self.unify(self.body[place].ty, into) {
            return None;
        }
        if wants {
            self.make_mutable(place, span);
        }
        debug_assert!(mutable || !wants);
        Some(self.borrow(wants, place))
    }

    /// Whether the anonymous union `from` widens to `into` (spec 9.6.9). `None`
    /// when a variant has another payload, which is reported.
    fn widens(&mut self, from: List<(Field, TyId)>, into: List<(Field, TyId)>, to: TyId, span: Span) -> Option<bool> {
        let into: Vec<_> = self.db.types.list(into).to_vec();
        let from: Vec<_> = self.db.types.list(from).to_vec();
        let all = from.iter().all(|(name, _)| into.iter().any(|(other, _)| other == name));
        if !all {
            return Some(false);
        }
        for (name, payload) in from {
            let own = into.iter().find(|&&(other, _)| other == name);
            if let Some(&(_, own)) = own
                && !self.unify(payload, own)
            {
                let kind = BodyErrorKind::WidenPayload {
                    name: self.db.show_field(name),
                    to: self.show(to),
                    expected: self.show(own),
                    found: self.show(payload),
                };
                self.error(span, kind);
                return None;
            }
        }
        Some(true)
    }

    /// `node`, whose type must be `ty` with no conversion.
    pub fn same(&mut self, node: Node, ty: TyId) {
        let own = self.body[node].ty;
        if !self.unify(own, ty) {
            let (expected, found) = (self.show(ty), self.show(own));
            self.error(self.body[node].span, BodyErrorKind::Mismatch { expected, found });
        }
    }
}
