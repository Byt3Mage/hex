//! Coercions (spec 9.6): what converts a value to the type expected of it, at
//! most one at each place. Anything else must be the same type, so the two
//! are unified, and that is always tried first.

use hex_syntax::{list::List, span::Span};

use super::{
    BodyErrorKind, Checker, Number, Want,
    outcomes::Outcome,
    places::DEREFS,
    tree::{Coercion, Kind, Node},
};
use crate::types::{
    closures, kinds,
    subst::Subst,
    traits,
    ty::{Bounds, Field, TraitRef, TyId, TyKind, VarClass},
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

    /// Whether no value was added that gives a type.
    pub fn is_empty(&self) -> bool {
        !self.set
    }

    /// The type when there may be values that were not added: the one that is
    /// expected, and otherwise `void`.
    pub fn finish_open(self, checker: &mut Checker) -> TyId {
        let ty = match self.to {
            Some(to) => to,
            None => checker.void(),
        };
        checker.unify(self.ty, ty);
        ty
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

/// Why a value is not converted.
enum Refused {
    /// The error is reported.
    Reported,
    Silent,
}

impl Checker<'_> {
    /// `node` as a value of the type `to`.
    pub fn coerce(&mut self, node: Node, to: TyId) -> Node {
        let span = self.body[node].span;
        self.coerce_at(node, to, span)
    }

    /// `node` as a value of the type `to`, with any error reported at `span`.
    pub fn coerce_at(&mut self, node: Node, to: TyId, span: Span) -> Node {
        match self.convert(node, to, span) {
            Ok(node) => return node,
            Err(Refused::Reported) => {}
            Err(Refused::Silent) => {
                let mut from = self.body[node].ty;
                // The signature of a function says why it is not the pointer.
                if let (TyKind::FnDef { def, args }, TyKind::Fn { .. }) = (self.kind(from), self.kind(to)) {
                    from = closures::declared_pointer(self.db, self.env, def, args);
                }
                let kind = self
                    .literal_type(node, to)
                    .unwrap_or_else(|| BodyErrorKind::Mismatch { expected: self.show(to), found: self.show(from) });
                self.error(span, kind);
            }
        }
        self.node(Kind::Error, to, span)
    }

    /// Why `node` is no `to`, when it is a local, or a reference to one, that a literal
    /// gave its type, and the literal could be one of the struct or union that is wanted.
    fn literal_type(&mut self, node: Node, to: TyId) -> Option<BodyErrorKind> {
        let (place, wanted) = match (&self.body[node].kind, self.kind(to)) {
            (&Kind::Borrow { place, .. }, TyKind::Ref { to, .. }) => (place, to),
            _ => (node, to),
        };
        let wanted = self.success_of(wanted);
        let Kind::Local(local) = self.body[place].kind else { return None };
        let local = self.body.locals[local.index()];
        let TyKind::Record { fields, .. } = self.kind(local.ty) else { return None };
        if !local.from_literal || !matches!(self.kind(wanted), TyKind::Named { .. }) {
            return None;
        }
        let parts = self.parts(wanted)?;
        let has = |name: Field| parts.fields.iter().any(|part| part.name == name);
        if !self.db.types.list(fields).iter().all(|&(name, _)| has(name)) {
            return None;
        }
        Some(BodyErrorKind::LiteralType {
            name: self.db.text(local.name.name).to_string(),
            ty: self.show(wanted),
            expected: self.show(to),
            found: self.show(self.body[node].ty),
        })
    }

    /// `node` as a value of the type `to`, when it can be one.
    fn convert(&mut self, node: Node, to: TyId, span: Span) -> Result<Node, Refused> {
        self.type_in_pattern(node, to);
        let from = self.body[node].ty;
        let (source, target) = (self.kind(from), self.kind(to));
        if (source == TyKind::Never) && (target != TyKind::Never) {
            return Ok(self.coerced(Coercion::Never, node, to));
        }
        if self.unify(from, to) {
            return Ok(node);
        }
        if let Some(outcome) = self.outcome(to)
            && self.unify(from, outcome.value)
        {
            return Ok(self.coerced(Coercion::Success, node, to));
        }
        if let Some(node) = self.out_of_pattern(node, to) {
            return Ok(node);
        }
        // A function goes on to the success value (spec 9.6.3).
        if let Some(outcome) = self.outcome(to)
            && matches!(source, TyKind::Closure { .. } | TyKind::FnDef { .. })
            && let TyKind::Fn { .. } = self.kind(outcome.value)
        {
            let pointer = self.convert(node, outcome.value, span)?;
            return Ok(self.coerced(Coercion::Success, pointer, to));
        }
        if self.points_alike(from, to) {
            return Ok(self.coerced(Coercion::Raw, node, to));
        }
        match (source, target) {
            (TyKind::Ref { mutable, to: from, .. }, TyKind::Ref { mutable: wants, to: into, .. }) => {
                if wants && !mutable {
                    return Err(Refused::Silent);
                }
                if self.unify(from, into) {
                    // Only the mutability differs.
                    let place = self.deref_of(node);
                    return Ok(self.borrow(wants, place));
                }
                match self.convert_pointee(from, into, span) {
                    Some(how) => Ok(self.coerced(how, node, to)),
                    None => self.convert_through_deref(node, wants, into).ok_or(Refused::Silent),
                }
            }
            (TyKind::Own(from), TyKind::Own(into)) => {
                let how = self.convert_pointee(from, into, span).ok_or(Refused::Silent)?;
                Ok(self.coerced(how, node, to))
            }
            (TyKind::Closure { id, args }, TyKind::Fn { marks, .. }) => {
                let (params, ret) = closures::signature(self.db, self.env, id, args);
                let own = self.intern(TyKind::Fn { marks, params, ret });
                if !self.unify(own, to) {
                    return Err(Refused::Silent);
                }
                self.db.closures[id.0 as usize].is_c |= marks.abi.is_some();
                self.after.fn_values.push((id, span));
                Ok(self.coerced(Coercion::Function, node, to))
            }
            (TyKind::FnDef { def, args }, TyKind::Fn { .. }) => {
                let own = closures::declared_pointer(self.db, self.env, def, args);
                match self.unify(own, to) {
                    true => Ok(self.coerced(Coercion::Function, node, to)),
                    false => Err(Refused::Silent),
                }
            }
            (TyKind::Record { union: true, fields: from }, TyKind::Record { union: true, fields: into }) => {
                self.widens(from, into, to, span)?;
                Ok(self.coerced(Coercion::Widen, node, to))
            }
            // What code computes is asked where it is given: for a parameter, or as what a
            // function or a constant is (spec 7.6.10).
            (TyKind::Type(_), TyKind::Type(bounds)) => {
                if let Kind::Type(ty) = self.body[node].kind {
                    self.bounds(ty, bounds, &Subst::default(), span);
                }
                Ok(self.coerced(Coercion::Constraint, node, to))
            }
            _ => Err(Refused::Silent),
        }
    }

    /// `node` as a value of the type that its own is on, when that is a pattern type: what
    /// the operators take (spec 5.10.9).
    pub fn plain(&mut self, node: Node) -> Node {
        match self.kind_of(node) {
            TyKind::Pattern { base, .. } => self.coerced(Coercion::Pattern, node, base),
            _ => node,
        }
    }

    /// What is expected of an operand where `want` is of what the operator gives: a value of the
    /// type that a pattern type is on.
    pub fn plain_hint(&mut self, want: Want) -> Want {
        let Some(ty) = want.ty() else { return Want::Nothing };
        let wanted = self.success_of(ty);
        match self.kind(wanted) {
            TyKind::Pattern { base, .. } => Want::Hint(base),
            _ => Want::Hint(ty),
        }
    }

    /// Gives `node` the pattern type that is wanted, when it is a literal of the type that
    /// one is on. Whether it is one of its values is checked with the other numbers.
    pub fn type_in_pattern(&mut self, node: Node, to: TyId) {
        let wanted = self.success_of(to);
        let TyKind::Pattern { base, .. } = self.kind(wanted) else { return };
        let own = self.body[node].ty;
        let value = match self.body[node].kind {
            Kind::Int(value) => value,
            Kind::Char(value) => u32::from(value).into(),
            _ => return,
        };
        if self.unify(own, base) {
            self.body[node].ty = wanted;
            self.after.numbers.push((node, Number::Int(value)));
        }
    }

    /// `node`, of a pattern type or a pointer to one, as a `to`, when it is one by itself
    /// (spec 5.10.7).
    fn out_of_pattern(&mut self, node: Node, to: TyId) -> Option<Node> {
        let from = self.body[node].ty;
        let is_base = |this: &mut Self, from: TyId, to: TyId| match this.kind(from) {
            TyKind::Pattern { base, .. } => this.unify(base, to),
            _ => false,
        };
        let node = match (self.kind(from), self.kind(to)) {
            (TyKind::Pattern { .. }, _) => {
                let (own, wanted) = (self.resolve(from), self.resolve(to));
                (is_base(self, from, to) || self.db.types.is_within(own, wanted)).then_some(node)?
            }
            (TyKind::Ref { to: from, .. }, TyKind::Ref { mutable: false, to: into, .. }) => {
                is_base(self, from, into).then_some(())?;
                let place = self.deref_of(node);
                self.borrow(false, place)
            }
            (TyKind::Raw { to: from, .. }, TyKind::Raw { mutable: false, to: into }) => {
                is_base(self, from, into).then_some(node)?
            }
            _ => return None,
        };
        Some(self.coerced(Coercion::Pattern, node, to))
    }

    pub fn coerced(&mut self, how: Coercion, value: Node, to: TyId) -> Node {
        let span = self.body[value].span;
        self.node(Kind::Coerce { how, value }, to, span)
    }

    /// Whether the reference or raw pointer `from` becomes the raw pointer `to`
    /// (spec 9.6.5): one that promises no more, to the same type or to `void`.
    fn points_alike(&mut self, from: TyId, to: TyId) -> bool {
        // Whether it may be changed through, may be `.none`, and what it is to.
        let raw = |this: &Self, ty: TyId| match this.kind(ty) {
            TyKind::Raw { mutable, to } => Some((mutable, false, to)),
            _ => match (this.outcome(ty), this.kind(this.success_of(ty))) {
                (Some(Outcome { error: None, .. }), TyKind::Raw { mutable, to }) => Some((mutable, true, to)),
                _ => None,
            },
        };
        let Some((wants, may_be_none, into)) = raw(self, to) else { return false };
        let own = match self.kind(from) {
            TyKind::Ref { mutable, to, .. } => Some((mutable, false, to)),
            _ => raw(self, from),
        };
        let Some((mutable, is_none, from)) = own else { return false };
        if (wants && !mutable) || (is_none && !may_be_none) {
            return false;
        }
        let from = self.shallow(from);
        let is_thin = !kinds::is_unsized(self.db, from) || kinds::is_foreign(self.db, from);
        self.unify(from, into) || (is_thin && (self.kind(into) == TyKind::Void))
    }

    /// How what a reference or a `*own` points at becomes another type (spec
    /// 9.6.6). `None` when it does not.
    fn convert_pointee(&mut self, from: TyId, into: TyId, span: Span) -> Option<Coercion> {
        match (self.kind(from), self.kind(into)) {
            (TyKind::Array(elem, _), TyKind::Slice(wanted)) => self.unify(elem, wanted).then_some(Coercion::Slice),
            (TyKind::Any { traits: own, .. }, TyKind::Any { traits, .. }) => {
                let own = traits::elaborate(self.db, self.env, own, from);
                let all = (0..traits.len()).all(|index| {
                    let wanted = self.db.types.trait_ref(self.db.types.at(traits, index));
                    own.iter().any(|&bound| self.lists_as(bound, wanted))
                });
                all.then_some(Coercion::Upcast)
            }
            (TyKind::Var { class: VarClass::Any, .. }, _) => None,
            (_, TyKind::Any { traits, .. }) if !kinds::is_unsized(self.db, self.shallow(from)) => {
                let from = self.settle_number(from);
                let bounds = Bounds { traits, outlives: List::EMPTY };
                self.bounds(from, bounds, &Subst::default(), span);
                Some(Coercion::Object)
            }
            _ => None,
        }
    }

    /// Whether the trait `bound` that a trait object lists is `wanted`, with all
    /// that `wanted` fixes.
    fn lists_as(&mut self, bound: TraitRef, wanted: TraitRef) -> bool {
        let (bound, wanted) = (self.db.types.called(bound), self.db.types.called(wanted));
        (bound.def == wanted.def)
            && self.unify_args(bound.args, wanted.args)
            && (0..wanted.fixed.len()).all(|index| {
                let (item, arg) = self.db.types.at(wanted.fixed, index);
                let own = self
                    .db
                    .types
                    .list(bound.fixed)
                    .iter()
                    .find(|&&(other, _)| other == item);
                let Some(&(_, own)) = own else { return false };
                let (own, arg) = (self.db.types.list_of(&[own]), self.db.types.list_of(&[arg]));
                self.unify_args(own, arg)
            })
    }

    /// The reference `node` as one to `into`, `&mut` when `wants`, through the
    /// `Deref` of what it points at (spec 9.6.7).
    fn convert_through_deref(&mut self, node: Node, wants: bool, into: TyId) -> Option<Node> {
        self.select();
        let mut place = self.deref_of(node);
        for _ in 0..DEREFS {
            place = self.deref_target(place)?;
            if self.unify(self.body[place].ty, into) {
                if wants {
                    let span = self.body[place].span;
                    self.make_mutable(place, span);
                }
                return Some(self.borrow(wants, place));
            }
        }
        None
    }

    /// Whether the anonymous union `from` widens to `into` (spec 9.6.9). A
    /// variant with another payload is reported.
    fn widens(
        &mut self,
        from: List<(Field, TyId)>,
        into: List<(Field, TyId)>,
        to: TyId,
        span: Span,
    ) -> Result<(), Refused> {
        let into: Vec<_> = self.db.types.list(into).to_vec();
        let from: Vec<_> = self.db.types.list(from).to_vec();
        let all = from.iter().all(|(name, _)| into.iter().any(|(other, _)| other == name));
        if !all {
            return Err(Refused::Silent);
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
                return Err(Refused::Reported);
            }
        }
        Ok(())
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
