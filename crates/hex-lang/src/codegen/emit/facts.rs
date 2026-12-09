//! What the body's types say, for the code written from them. Each fact is
//! one a verified body guarantees: every body is checked by `mir::verify`
//! before it is compiled (`inline::inlined_body`), and each function below
//! names the property it relies on. A body breaking one is a compiler bug,
//! given back as `Malformed`, which stops the function (`FnGen::write`).
//!
//! - every place's base exists and each projection applies to the type it
//!   is used on, so every place and operand has a type;
//! - every rvalue's operands have the types it needs, and its type is the
//!   type of the place it is assigned to;
//! - in an instance, every local's type is concrete and sized, so each
//!   type met is monomorphic, its array lengths are constants, and it has
//!   a layout.

use std::rc::Rc;

use super::{Emit, FnGen, Malformed};
use crate::{
    codegen::repr::{Form, Repr},
    layout::{LayoutKind, OptionalRepr, Scalar, UnionAt},
    mir::{Base, Operand, Place, Proj, types},
    sema::ty::{PolyId, TyId, TyKind},
};

impl FnGen<'_, '_> {
    /// How a value of `ty` is held.
    pub fn form(&mut self, ty: TyId) -> Form {
        self.g.reprs.of(self.g.db, ty)
    }

    /// The representation of `ty`, a type the code holds in registers.
    /// `what` names the invariant that puts it there, for the error when
    /// it does not hold.
    pub fn regs_repr(&mut self, ty: TyId, what: &'static str) -> Emit<Rc<Repr>> {
        match self.form(ty) {
            Form::Regs(repr) => Ok(repr),
            Form::Memory => Err(Malformed(what)),
        }
    }

    /// The type of `base`: a local of the body, or a constant, which
    /// exists.
    pub fn base_ty(&mut self, base: Base) -> Emit<TyId> {
        types::base_ty(self.g.db, &self.body, base).ok_or(Malformed("a place's base does not exist"))
    }

    /// The type of `place`: its base exists and each projection applies.
    pub fn place_ty(&mut self, place: &Place) -> Emit<TyId> {
        types::place_ty(self.g.db, &self.body, place).ok_or(Malformed("a place has no type"))
    }

    /// The type of `operand`, which a place's or a constant's type gives.
    pub fn operand_ty(&mut self, operand: &Operand) -> Emit<TyId> {
        types::operand_ty(self.g.db, &self.body, operand).ok_or(Malformed("an operand has no type"))
    }

    /// The type `proj` narrows `ty` to; each projection applies to the type
    /// it is used on.
    pub fn project_ty(&mut self, ty: TyId, proj: Proj) -> Emit<TyId> {
        types::project(self.g.db, ty, proj).ok_or(Malformed("a projection does not apply to its place"))
    }

    /// The scalar a value of `ty` is: arithmetic, comparisons, casts and
    /// conditions are only given operands of scalar types.
    pub fn scalar_of(&mut self, ty: TyId) -> Emit<Scalar> {
        match self.g.db.layout(ty).kind.clone() {
            LayoutKind::Scalar(scalar) => Ok(scalar),
            _ => Err(Malformed("a scalar operation is given a value that is not a scalar")),
        }
    }

    /// The scalar `operand` is.
    pub fn operand_scalar(&mut self, operand: &Operand) -> Emit<Scalar> {
        let ty = self.operand_ty(operand)?;
        self.scalar_of(ty)
    }

    /// The integer a value of `ty` is: its bytes, and whether it is
    /// signed. Only integers are tested for overflow, and integer casts
    /// are given integers.
    pub fn int_of(&mut self, ty: TyId) -> Emit<(u8, bool)> {
        match self.scalar_of(ty)? {
            Scalar::Int { bytes, signed } => Ok((bytes, signed)),
            _ => Err(Malformed(
                "an integer operation is given a value that is not an integer",
            )),
        }
    }

    /// The bytes of the float a value of `ty` is.
    pub fn float_of(&mut self, ty: TyId) -> Emit<u8> {
        match self.scalar_of(ty)? {
            Scalar::Float { bytes } => Ok(bytes),
            _ => Err(Malformed("a float operation is given a value that is not a float")),
        }
    }

    /// The value of an array length, which is a constant in an instance.
    pub fn length(&mut self, len: PolyId) -> Emit<u64> {
        let constant = self.g.db.types.poly(len).as_constant();
        // A length is never negative: `layout` lays out none.
        constant
            .and_then(|len| u64::try_from(len).ok())
            .ok_or(Malformed("an array length is not a constant"))
    }

    /// The element type and length of the array type `ty`.
    pub fn array_of(&mut self, ty: TyId) -> Emit<(TyId, u64)> {
        match self.g.db.types.kind(ty) {
            TyKind::Array(elem, len) => Ok((elem, self.length(len)?)),
            _ => Err(Malformed("an array operation is given a value that is not an array")),
        }
    }

    /// The type the reference or raw pointer type `ty` points at.
    pub fn pointee(&mut self, ty: TyId) -> Emit<TyId> {
        match self.g.db.types.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw(to) => Ok(to),
            _ => Err(Malformed(
                "a reference operation is given a value that is not a reference",
            )),
        }
    }

    /// The element type of the slice a reference of type `ty` refers to.
    pub fn slice_elem(&mut self, ty: TyId) -> Emit<TyId> {
        let to = self.pointee(ty)?;
        match self.g.db.types.kind(to) {
            TyKind::Slice(elem) => Ok(elem),
            _ => Err(Malformed("a slice operation is given a reference to something else")),
        }
    }

    /// The element type of an array, slice or `str`: what a sub-slice of it
    /// holds.
    pub fn element_of(&mut self, ty: TyId) -> Emit<TyId> {
        match self.g.db.types.kind(ty) {
            TyKind::Prim(crate::sema::ty::Prim::Str) => Ok(self.g.db.types.prim(crate::sema::ty::Prim::U8)),
            _ => types::element(self.g.db, ty).ok_or(Malformed("a sliced place has no elements")),
        }
    }

    /// The field types of the struct, tuple or closure type `ty`, which an
    /// aggregate builds.
    pub fn fields_of(&mut self, ty: TyId) -> Emit<Vec<TyId>> {
        types::fields(self.g.db, ty)
            .map(|(fields, _)| fields)
            .ok_or(Malformed("an aggregate is built of a type with no fields"))
    }

    /// Where the tag and payload of the union or tagged optional `ty` are:
    /// tags are read, written and switched on only for those.
    pub fn union_at(&mut self, ty: TyId) -> Emit<UnionAt> {
        match self.g.db.layout(ty).kind.clone() {
            LayoutKind::Union(at) | LayoutKind::Optional(OptionalRepr::Tagged(at)) => Ok(at),
            _ => Err(Malformed(
                "a tag is used on a value that is neither a union nor a tagged optional",
            )),
        }
    }

    /// The type an optional reference of type `ty` refers to, which an
    /// `any` cast gives.
    pub fn optional_ref(&mut self, ty: TyId) -> Emit<TyId> {
        match self.g.db.types.kind(ty) {
            TyKind::Optional(inner) => self.pointee(inner),
            _ => Err(Malformed(
                "an `any` cast gives something other than an optional reference",
            )),
        }
    }
}
