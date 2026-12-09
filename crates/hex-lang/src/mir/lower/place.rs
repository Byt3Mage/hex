//! Places: locals, constants, fields, elements and dereferences, and the
//! reads that are not places: union fields, slices, `?.` chains, `or` on
//! optionals, and `!`. An associated constant reached through a type is
//! chosen per instance, as a trait method is.
//!
//! Every reference looked through is a `Deref` node of its own, so a place
//! is built one projection per node. Indexing checks the index against the
//! length first and traps with `out_of_bounds`, unless the checker knows
//! the index fits; the index is compared as unsigned, so a negative index
//! fails the same check. A `List` is indexed through the slice its
//! `Deref` gives, which the checker writes as a call.

use super::Lowerer;
use crate::{
    mir::{
        Trap,
        body::Lowering,
        builder::{Builder, Structured},
        instance::{self, Instance, Item},
        operand::Operand,
        place::{Place, Proj},
        resolve,
        stmt::{BinOp, Rvalue},
    },
    resolve::{DefId, DefKind},
    sema::{
        coerce::Coercion,
        tables::{casts::Cast, intrinsics::Intrinsic},
        thir::{ConstRef, TExprId, TExprKind},
        ty::{Prim, TyId, TyKind},
    },
};

impl Lowerer<'_> {
    /// Whether `node` names a location that can be read, written or
    /// borrowed where it is.
    pub(super) fn is_place(&self, node: TExprId) -> bool {
        matches!(
            self.thir[node].kind,
            TExprKind::Local(_)
                | TExprKind::Const(_)
                | TExprKind::AssocConst(_)
                | TExprKind::Field { .. }
                | TExprKind::Deref(_)
                | TExprKind::Index { .. }
                | TExprKind::Present(_)
                | TExprKind::Chained
        )
    }

    /// The place `node` names, or a temporary holding its value when it
    /// names none.
    pub(super) fn place(&mut self, node: TExprId) -> Place {
        crate::stack::deep(|| match self.thir[node].kind {
            TExprKind::Local(local) => self.local(local),
            TExprKind::Const(def) => {
                let ty = self.ty(node);
                self.const_place(def, ty)
            }
            TExprKind::AssocConst(constant) => {
                let ty = self.ty(node);
                self.assoc_const_place(constant, ty)
            }
            TExprKind::Field { base, index } => {
                let base = self.place(base);
                self.project(base, Proj::Field(index))
            }
            TExprKind::Deref(pointer) => {
                let pointer = self.place(pointer);
                self.project(pointer, Proj::Deref)
            }
            TExprKind::Index { base, index } => self.element(base, index),
            TExprKind::Present(optional) => {
                let optional = self.place(optional);
                self.project(optional, Proj::Present)
            }
            // The checker writes `Chained` only inside the `then` of a `?.`
            // chain, which `opt_chain_into` lowers with its place pushed.
            TExprKind::Chained => match self.chained.last() {
                Some(&place) => place,
                None => {
                    let ty = self.malformed("`Chained` is outside a `?.` chain");
                    self.b.temp_of(ty, Rvalue::Abstract(Box::new([])))
                }
            },
            _ => {
                let ty = self.ty(node);
                let temp = self.b.temp(ty);
                self.expr_into(&temp, node);
                temp
            }
        })
    }

    /// `base[index]`, after the bounds check.
    fn element(&mut self, base: TExprId, index: TExprId) -> Place {
        let base = self.place(base);
        let index = self.operand(index);
        let (items, len) = self.items(base);
        self.check_below(index.clone(), len, false);
        let at = self.b.index_local(self.db, index);
        self.project(items, Proj::Index(at))
    }

    /// The elements of the array or slice at `base`, and how many there
    /// are.
    pub(super) fn items(&mut self, base: Place) -> (Place, Operand) {
        let int = self.prim(Prim::I64);
        let len = Operand::Copy(self.b.temp_of(int, Rvalue::Len(base)));
        (base, len)
    }

    /// Traps unless `value < limit`, or `value <= limit` when `inclusive`,
    /// both `int`s compared as unsigned.
    fn check_below(&mut self, value: Operand, limit: Operand, inclusive: bool) {
        let (uint, bool_ty) = (self.prim(Prim::U64), self.prim(Prim::Bool));
        let value = Operand::Copy(self.b.temp_of(uint, Rvalue::Cast(Cast::IntToInt, value, uint)));
        let limit = Operand::Copy(self.b.temp_of(uint, Rvalue::Cast(Cast::IntToInt, limit, uint)));
        let op = if inclusive { BinOp::Le } else { BinOp::Lt };
        let fits = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, value, limit)));
        self.b.check(fits, true, Trap::OutOfBounds);
    }

    /// `&base[start..end]` or `&mut ...`: the elements from `start` up to
    /// before `end`, the start and the length when missing. Traps unless
    /// `start <= end <= len`.
    pub(super) fn slice_into(
        &mut self,
        dest: &Place,
        base: TExprId,
        start: Option<TExprId>,
        end: Option<TExprId>,
        mutable: bool,
    ) {
        let base = self.place(base);
        let (base, len) = self.items(base);
        let start = match start {
            Some(start) => self.operand(start),
            None => Builder::int(self.db, 0),
        };
        let end = match end {
            Some(end) => self.operand(end),
            None => len.clone(),
        };
        // `0 <= end` always holds, compared as unsigned, so a start of 0
        // needs no check; `&v[0..n]` is the common case.
        if !is_zero(&start) {
            self.check_below(start.clone(), end.clone(), true);
        }
        self.check_below(end.clone(), len, true);
        self.b
            .assign(*dest, Rvalue::SubSlice { mutable, place: base, start, end });
    }

    /// Whether the union at `union` holds variant `index`, as a `bool`.
    pub(super) fn is_variant(&mut self, union: Place, index: u32) -> Operand {
        let (u32_ty, bool_ty) = (self.prim(Prim::U32), self.prim(Prim::Bool));
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(union)));
        let wanted = Builder::scalar(self.db, Prim::U32, u64::from(index));
        Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)))
    }

    /// Writes the payload of variant `index` of the union at `union` to
    /// `dest` as an optional, or `null` when another variant is active.
    pub(super) fn payload_into(&mut self, dest: &Place, union: Place, index: u32) {
        let optional = self.place_ty(dest);
        // The checker gives a union field read the type `?T` of its payload.
        let TyKind::Optional(payload_ty) = self.db.types.kind(optional) else {
            self.malformed("a union field does not read as an optional");
            return self.abstract_into(dest, Vec::new());
        };
        let is_it = self.is_variant(union, index);
        self.either(
            |this, other| {
                this.require(is_it, true, other);
                let payload = this.project(union, Proj::Payload(index));
                let payload = this.read(payload, payload_ty);
                this.b
                    .assign(*dest, Rvalue::Coerce(Coercion::WrapOptional, payload, optional));
            },
            |this| this.b.assign(*dest, Rvalue::Null(optional)),
        );
    }

    /// `base?.rest`: `then`, with `Chained` naming the value inside the
    /// optional `base` where it is, made optional unless it already is
    /// (`flatten`); or `null` when `base` is. With `take`, the value is
    /// taken out of `base` into a local first, leaving `null`, as `@take`
    /// does; `Chained` names the local, and the value goes back into `base`
    /// once `then` is done.
    pub(super) fn opt_chain_into(&mut self, dest: &Place, base: TExprId, then: TExprId, flatten: bool, take: bool) {
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(base);
        let result_ty = self.place_ty(dest);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional)));
        let optional_ty = self.place_ty(&optional);
        self.either(
            |this, absent| {
                this.require(present, true, absent);
                let inner = this.project(optional, Proj::Present);
                let taken = take.then(|| {
                    let inner_ty = this.place_ty(&inner);
                    let reference_ty = this.db.types.intern(TyKind::Ref { mutable: false, to: inner_ty });
                    let reference = this
                        .b
                        .temp_of(reference_ty, Rvalue::Ref { mutable: false, place: inner });
                    let read = Rvalue::Intrinsic(Intrinsic::Read, Box::new([Operand::Copy(reference)]));
                    let local = this.b.temp_of(inner_ty, read);
                    this.b.assign(optional, Rvalue::Null(optional_ty));
                    local
                });
                this.chained.push(taken.unwrap_or(inner));
                match flatten {
                    true => this.expr_into(dest, then),
                    false => {
                        let value = this.operand(then);
                        this.b
                            .assign(*dest, Rvalue::Coerce(Coercion::WrapOptional, value, result_ty));
                    }
                }
                if let Some(local) = taken {
                    let local_ty = this.place_ty(&local);
                    let value = this.read(local, local_ty);
                    this.b
                        .assign(optional, Rvalue::Coerce(Coercion::WrapOptional, value, optional_ty));
                }
                this.chained.pop();
            },
            |this| this.b.assign(*dest, Rvalue::Null(result_ty)),
        );
    }

    /// `opt or value`: the optional's value, or `value` when it is `null`.
    pub(super) fn or_else_into(&mut self, dest: &Place, lhs: TExprId, rhs: TExprId) {
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(lhs);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional)));
        self.either(
            |this, absent| {
                this.require(present, true, absent);
                let inner = this.project(optional, Proj::Present);
                let ty = this.place_ty(&inner);
                let value = this.read(inner, ty);
                this.b.assign(*dest, Rvalue::Use(value));
            },
            |this| this.expr_into(dest, rhs),
        );
    }

    /// `base!`: the optional's value, or a `null_unwrap` trap.
    pub(super) fn unwrap_into(&mut self, dest: &Place, base: TExprId) {
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(base);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional)));
        self.b.check(present, true, Trap::NullUnwrap);
        let inner = self.project(optional, Proj::Present);
        let ty = self.place_ty(&inner);
        let value = self.read(inner, ty);
        self.b.assign(*dest, Rvalue::Use(value));
    }

    /// The place of the constant `def` used by name from this body. A
    /// constant without generic parameters has no arguments; an
    /// associated constant used inside its own impl or trait takes that
    /// impl's arguments from this instance, which only an instance knows.
    fn const_place(&mut self, def: DefId, ty: TyId) -> Place {
        let Some(parent) = instance::generic_parent(self.db, def) else {
            return Place::constant(self.db.instances.intern(Instance::plain(def)));
        };
        if Some(parent) != instance::generic_parent(self.db, self.owner) {
            self.unknown("an associated constant is named outside its own impl or trait");
            return Place::abstract_const(ty);
        }
        let Lowering::Instance(id) = self.b.body.source else {
            return Place::abstract_const(ty);
        };
        let mut count = self.db.generics(parent).params.len();
        if self.db.def(parent).kind == DefKind::Trait {
            count += 1;
        }
        let current = self.db.instances.get(id).holder().args;
        let args = self.db.types.sub_list(current, 0..count);
        match self.instance(Item::Def(def), args) {
            Some(id) => Place::constant(id),
            None => Place::abstract_const(ty),
        }
    }

    /// The place of an associated constant reached through a type, with
    /// this body's arguments filled in.
    fn assoc_const_place(&mut self, constant: ConstRef, ty: TyId) -> Place {
        let found = match constant {
            ConstRef::Item { def, args } => {
                let args = self.mono_args(args);
                self.instance(Item::Def(def), args)
            }
            ConstRef::Trait { item, self_ty, trait_args } => {
                let self_ty = self.mono(self_ty);
                let trait_args = self.mono_args(trait_args);
                let found = resolve::trait_const(self.db, item, self_ty, trait_args);
                self.known(found)
            }
        };
        match found {
            Some(id) => Place::constant(id),
            None => Place::abstract_const(ty),
        }
    }
}

/// Whether `operand` is the constant 0.
fn is_zero(operand: &Operand) -> bool {
    matches!(
        operand,
        Operand::Const(crate::mir::operand::Const::Scalar { bits: 0, .. })
    )
}
