//! Places (spec 9.7, 10.2): how one is reached from another, through
//! pointers, `Deref`, and fields, and what borrowing or writing it asks for.

use hex_syntax::{list::List, span::Span};

use super::{
    BodyErrorKind, Checker, Unsafe,
    reflect::{By, FieldValue},
    tree::{Kind, Node},
};
use crate::{
    resolve::{DefId, DefKind},
    types::{
        subst::Subst,
        ty::{Arg, Field, TyId, TyKind, VarClass},
    },
};

/// How many times what is asked for is looked for through `Deref`.
pub const DEREFS: usize = 16;

impl Checker<'_> {
    /// The outside of `ty`, which must be known where it is used, at `span`.
    pub fn known(&mut self, ty: TyId, span: Span) -> TyId {
        if !matches!(self.kind(ty), TyKind::Var { .. }) {
            return self.shallow(ty);
        }
        self.select();
        let known = self.shallow(ty);
        if matches!(self.db.types.kind(known), TyKind::Var { class: VarClass::Any, .. }) {
            // An error reported already may be why it is not known.
            let error = match self.reported() {
                Some(reported) => self.db.types.error(reported),
                None => self.error_ty(span, BodyErrorKind::TypeNeeded),
            };
            self.unify(known, error);
            return error;
        }
        known
    }

    /// The place behind the reference, raw pointer, or `*own` `node`.
    pub fn deref_of(&mut self, node: Node) -> Node {
        let ty = match self.kind_of(node) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => to,
            _ => self.body[node].ty,
        };
        let span = self.body[node].span;
        self.node(Kind::Deref(node), ty, span)
    }

    /// A reference to `place`. The one to a place behind a `&` is that `&`.
    pub fn borrow(&mut self, mutable: bool, place: Node) -> Node {
        if let Kind::Deref(node) = self.body[place].kind
            && !mutable
            && matches!(self.kind_of(node), TyKind::Ref { mutable: false, .. })
        {
            return node;
        }
        let ty = self.reference(mutable, self.body[place].ty);
        let span = self.body[place].span;
        // Code that nobody writes a `&` for may be given a copy of a part.
        if mutable && let Some(what) = self.part_of_value(place) {
            self.error(span, BodyErrorKind::PartBorrow { what });
        }
        self.node(Kind::Borrow { mutable, place }, ty, span)
    }

    /// The place reached from `node` through every reference, whose type is
    /// known.
    pub fn peel(&mut self, node: Node, span: Span) -> Node {
        let mut node = node;
        loop {
            self.known(self.body[node].ty, span);
            match self.kind_of(node) {
                TyKind::Ref { .. } => node = self.deref_of(node),
                _ => return node,
            }
        }
    }

    /// The place that is looked through when what is asked for does not fit the
    /// type of `place`: what a `*own` points at (spec 9.7.2, 10.20.7), or the
    /// target of `Deref` (9.7.10).
    pub fn target(&mut self, place: Node) -> Option<Node> {
        match self.kind_of(place) {
            TyKind::Own(_) => Some(self.deref_of(place)),
            _ => self.deref_target(place),
        }
    }

    /// The place behind `place` through its type's `Deref`, or `None` when it
    /// has none.
    pub fn deref_target(&mut self, place: Node) -> Option<Node> {
        let ty = self.shallow(self.body[place].ty);
        if matches!(self.db.types.kind(ty), TyKind::Error(_) | TyKind::Var { .. }) {
            return None;
        }
        let deref = self.db.core_def("Deref")?;
        if !self.may_implement(ty, deref) {
            return None;
        }
        let span = self.body[place].span;
        let callee = self.trait_method(deref, "deref", ty, List::EMPTY).ok()?;
        self.implements(ty, deref, List::EMPTY, span);
        let target = self.assoc(ty, deref, List::EMPTY, "Target");
        self.select();
        let receiver = self.reference(false, ty);
        let receiver = self.node(Kind::Borrow { mutable: false, place }, receiver, span);
        let ty = self.reference(false, target);
        let call = self.node(Kind::Call { callee, args: vec![receiver] }, ty, span);
        self.body.overloaded.insert(call);
        Some(self.deref_of(call))
    }

    /// Makes each overloaded dereference and index on the way to `place` give
    /// a `&mut`, since the place is changed or borrowed `&mut` (spec 9.7.5).
    pub fn make_mutable(&mut self, place: Node, span: Span) {
        let mut place = place;
        loop {
            match self.body[place].kind {
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => place = base,
                Kind::OptValue(base) | Kind::Unwrap(base) => place = self.body.optional_place(base),
                Kind::Deref(node) if self.is_shared_call(node) => {
                    let Kind::Call { callee, ref args } = self.body[node].kind else { return };
                    let receiver = args[0];
                    let ty = match self.db.types.at(callee.args, 0) {
                        Arg::Ty(ty) => ty,
                        _ => return,
                    };
                    let rest = self.db.types.list(callee.args)[1..].to_vec();
                    let rest = self.db.types.list_of(&rest);
                    let of = self.db.def(callee.def).parent;
                    let is_deref = of.is_some_and(|of| self.db.core_name(of) == Some("Deref"));
                    let (name, method) = match is_deref {
                        true => ("DerefMut", "deref_mut"),
                        false => ("IndexMut", "index_mut"),
                    };
                    let Ok(def) = self.core_trait(name) else { return };
                    let Ok(callee) = self.trait_method(def, method, ty, rest) else { return };
                    let changes = self.may_implement(ty, def);
                    if changes {
                        self.implements(ty, def, rest, span);
                    } else {
                        let kind = BodyErrorKind::OnlyShared { ty: self.show(ty), needs: name };
                        self.error(span, kind);
                    }
                    if let Kind::Call { callee: own, .. } = &mut self.body[node].kind {
                        *own = callee;
                    }
                    self.body[node].ty = self.reference(true, self.body[place].ty);
                    let Kind::Borrow { place: base, .. } = self.body[receiver].kind else { return };
                    self.body[receiver].kind = Kind::Borrow { mutable: true, place: base };
                    self.body[receiver].ty = self.reference(true, self.body[base].ty);
                    if !changes {
                        return;
                    }
                    self.after.changed.push((base, false));
                    place = base;
                }
                Kind::Deref(node)
                    if matches!(self.kind_of(node), TyKind::Ref { mutable: true, .. } | TyKind::Own(_)) =>
                {
                    place = node;
                }
                _ => return,
            }
        }
    }

    /// Whether `node` is an overloaded dereference or index that gives a `&`.
    fn is_shared_call(&self, node: Node) -> bool {
        self.body.overloaded.contains(&node) && !matches!(self.kind_of(node), TyKind::Ref { mutable: true, .. })
    }

    /// `&place` or `&mut place`. A payload of a union is borrowed where it is,
    /// and so is the field in `opt?.field` (spec 9.7.3, 9.10.7).
    pub fn borrow_written(&mut self, place: Node, mutable: bool, span: Span) -> Node {
        match self.body[place].kind {
            Kind::Payload { base, variant } => {
                if mutable {
                    self.make_mutable(base, span);
                    self.after.changed.push((base, false));
                }
                let Some(payload) = self.outcome(self.body[place].ty) else { return place };
                let to = self.reference(mutable, payload.value);
                let ty = self.optional(to);
                self.node(Kind::PayloadRef { mutable, base, variant }, ty, span)
            }
            Kind::OptChain { base, body }
                if matches!(self.body[body].kind, Kind::Field { .. } | Kind::Payload { .. }) =>
            {
                let body = self.borrow_written(body, mutable, span);
                let ty = self.optional(self.body[body].ty);
                self.node(Kind::OptChain { base, body }, ty, span)
            }
            _ => {
                self.borrowed(place, mutable, span);
                let ty = self.reference(mutable, self.body[place].ty);
                self.node(Kind::Borrow { mutable, place }, ty, span)
            }
        }
    }

    /// `place` is borrowed, `&mut` when `mutable`.
    pub fn borrowed(&mut self, place: Node, mutable: bool, span: Span) {
        if let Some(what) = self.part_of_value(place) {
            self.error(span, BodyErrorKind::PartBorrow { what });
        }
        if mutable {
            self.make_mutable(place, span);
            self.after.changed.push((place, false));
        }
    }

    /// What `place` is when it has no address of its own.
    fn part_of_value(&mut self, place: Node) -> Option<&'static str> {
        match self.body[place].kind {
            Kind::Index { base, .. } if matches!(self.kind_of(base), TyKind::Simd(..)) => Some("a lane of a vector"),
            Kind::Field { base, .. } => {
                let ty = self.body[base].ty;
                let packed = self.parts(ty).is_some_and(|parts| parts.shape == Shape::Packed);
                packed.then_some("a field of a packed struct")
            }
            _ => None,
        }
    }

    /// Only the address of `place` is taken, so what reaches it reads nothing
    /// that needs `unsafe` (spec 10.21.5).
    pub fn only_addressed(&mut self, place: Node) {
        let mut place = place;
        loop {
            self.after.unsafe_places.retain(|&(node, _)| node != place);
            place = match self.body[place].kind {
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => base,
                _ => return,
            };
        }
    }

    /// Writing the place `place` reads no raw union on the way to it (spec
    /// 10.17.10).
    pub fn only_written(&mut self, place: Node) {
        let mut part = place;
        while let Kind::Field { base, .. } = self.body[part].kind {
            self.after
                .unsafe_places
                .retain(|&(node, what)| (node != part) || (what != Unsafe::RawField));
            part = base;
        }
    }

    /// Why nothing is assigned to `node`, which is not a place.
    pub fn not_assigned(&mut self, node: Node, at: Span) -> BodyErrorKind {
        let Kind::Payload { base, variant } = self.body[node].kind else { return BodyErrorKind::NotAPlace };
        let name = match self.parts(self.body[base].ty) {
            Some(parts) => self.db.show_field(parts.fields[variant as usize].name),
            None => return BodyErrorKind::NotAPlace,
        };
        BodyErrorKind::AssignVariant { name, place: self.source(at) }
    }

    // ---------------------------------------------------------------------
    // Fields

    /// The field `name` of what `base` is or points at, or of what that stands
    /// for (spec 9.7.2).
    pub fn field(&mut self, base: Node, name: Field, at: Span, span: Span) -> Node {
        self.field_named(base, &By::Name(name), at, span)
    }

    /// The field that `by` names of what `base` is or points at, or of what that
    /// stands for.
    pub fn field_named(&mut self, base: Node, by: &By, at: Span, span: Span) -> Node {
        let base_span = self.body[base].span;
        let mut place = self.peel(base, base_span);
        let first = self.shallow(self.body[place].ty);
        let mut hidden = None;
        for _ in 0..=DEREFS {
            let ty = self.shallow(self.body[place].ty);
            if self.is_error(ty) {
                return self.node(Kind::Error, ty, span);
            }
            match self.part_by(ty, by, at) {
                Some((shape, index, part)) if part.visible => return self.part_of(place, shape, index, part, span),
                Some((shape, ..)) => hidden = hidden.or(Some((shape, ty))),
                None => {}
            }
            let Some(target) = self.target(place) else { break };
            place = self.peel(target, base_span);
        }
        let kind = self.no_part(first, by, hidden);
        self.fail(at, kind)
    }

    /// Why `ty` has no part that `by` names, or `hidden` one that is not visible.
    pub fn no_part(&mut self, ty: TyId, by: &By, hidden: Option<(Shape, TyId)>) -> BodyErrorKind {
        let name = match by {
            By::Name(name) | By::Typed(name, _) => self.db.show_field(*name),
            By::Of(FieldValue { name, owner, .. }) => {
                let (owner, ty) = (self.show(*owner), self.show(ty));
                return BodyErrorKind::FieldOwner { name: name.clone(), owner, ty };
            }
        };
        match hidden {
            Some((Shape::Union, ty)) => BodyErrorKind::PrivateVariant { ty: self.show(ty), name },
            Some((_, ty)) => BodyErrorKind::PrivateField { ty: self.show(ty), name },
            None => BodyErrorKind::NoField { ty: self.show(ty), name },
        }
    }

    /// The part `part`, at `index`, of the value in the place `base`.
    fn part_of(&mut self, base: Node, shape: Shape, index: u32, part: Part, span: Span) -> Node {
        if shape == Shape::Union {
            let ty = self.optional(part.ty);
            return self.node(Kind::Payload { base, variant: index }, ty, span);
        }
        let node = self.node(Kind::Field { base, index }, part.ty, span);
        if (shape == Shape::Raw) && !self.in_unsafe {
            self.after.unsafe_places.push((node, Unsafe::RawField));
        }
        node
    }

    /// The field or variant `name` of `ty`, with its index.
    pub fn part(&mut self, ty: TyId, name: Field) -> Option<(Shape, u32, Part)> {
        match self.kind(ty) {
            TyKind::Named { def, args } => {
                let shape = self.shape(def)?;
                let declared = self.db.fields(def);
                let index = declared.fields.iter().position(|field| field.name == name)?;
                let field = &declared.fields[index];
                let part = Part {
                    name,
                    ty: self.put(&Subst::of(def, args), field.ty),
                    visible: self.db.visible(field.vis, self.module),
                };
                Some((shape, index as u32, part))
            }
            TyKind::Record { union, fields } => {
                let fields = self.db.types.list(fields);
                let index = fields.iter().position(|&(own, _)| own == name)?;
                let part = Part { name, ty: fields[index].1, visible: true };
                Some((if union { Shape::Union } else { Shape::Struct }, index as u32, part))
            }
            _ => None,
        }
    }

    /// What the declared type `def` is. `None` for a foreign type.
    fn shape(&mut self, def: DefId) -> Option<Shape> {
        let kind = self.db.def(def).kind;
        let declared = self.db.fields(def);
        match kind {
            DefKind::Struct if declared.backing.is_some() => Some(Shape::Packed),
            DefKind::Struct => Some(Shape::Struct),
            DefKind::Union if declared.raw => Some(Shape::Raw),
            DefKind::Union => Some(Shape::Union),
            _ => None,
        }
    }

    /// The fields or variants of `ty`, as they are seen in this body. `None`
    /// for a type that has none.
    pub fn parts(&mut self, ty: TyId) -> Option<Parts> {
        match self.kind(ty) {
            TyKind::Named { def, args } => {
                let shape = self.shape(def)?;
                let declared = self.db.fields(def);
                let subst = Subst::of(def, args);
                let mut fields = Vec::with_capacity(declared.fields.len());
                for field in &declared.fields {
                    fields.push(Part {
                        name: field.name,
                        ty: self.put(&subst, field.ty),
                        visible: self.db.visible(field.vis, self.module),
                    });
                }
                Some(Parts { shape, fields })
            }
            TyKind::Record { union, fields } => {
                let fields = self.db.types.list(fields).iter();
                Some(Parts {
                    shape: if union { Shape::Union } else { Shape::Struct },
                    fields: fields.map(|&(name, ty)| Part { name, ty, visible: true }).collect(),
                })
            }
            _ => None,
        }
    }

    /// The type behind every reference of `ty`.
    pub fn behind_refs(&self, ty: TyId) -> TyId {
        let mut ty = self.shallow(ty);
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty) {
            ty = self.shallow(to);
        }
        ty
    }

    /// Whether `ty` is an open union (spec 5.3.8).
    pub fn is_open_union(&mut self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Named { def, .. } => (self.db.def(def).kind == DefKind::Union) && self.db.fields(def).open,
            _ => false,
        }
    }
}

/// What holds fields or variants.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Struct,
    /// A packed struct, whose fields are not places of their own.
    Packed,
    Union,
    Raw,
}

pub struct Parts {
    pub shape: Shape,
    pub fields: Vec<Part>,
}

#[derive(Clone, Copy)]
pub struct Part {
    pub name: Field,
    pub ty: TyId,
    pub visible: bool,
}
