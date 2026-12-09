//! Places as addresses. A place starts at its base, a local's object or a
//! constant's static object, and each projection moves the address:
//!
//! - `Field(i)` adds the field's offset; `Payload(i)` and `Present` add the
//!   payload's offset, which is 0 for an optional with a null niche;
//! - `Deref` reads the reference. A reference to a slice or a `str` adds
//!   the length, and one to an `any(..)` its vtables
//!   (`layout::meta_words`); where those words are travels with the
//!   address, and the first of them as `meta`;
//! - `Index(l)` adds the index times the element's size, once the index is
//!   below the length: past it, the code traps with code 3, as indexing
//!   does at run time (spec 9.7). Lowering checks the index first, so the
//!   check here only keeps memory safe if that ever changes.
//!
//! The types a place goes through are the ones `mir::verify` checked, so
//! each projection applies to the type it is used on; a step that does not
//! stops with an internal error.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    exec::Frame,
};
use crate::{
    layout::{LayoutKind, OptionalRepr, is_unsized},
    mir::{
        Base, Place, Proj,
        types::{self, place_ty},
    },
    sema::{
        tables::traps::Trap,
        ty::{TyId, TyKind},
    },
};

use super::memory::Address;

/// Where a place is: its address and type, and for an unsized place the
/// words after the address of the reference that reached it: where they
/// are, and the first of them.
#[derive(Clone, Copy, Debug)]
pub(super) struct At {
    pub addr: Address,
    pub ty: TyId,
    pub meta: u64,
    pub meta_at: Address,
}

impl Machine<'_> {
    /// The type of a place in `frame`'s body, which `mir::verify` checked.
    pub(super) fn place_ty(&mut self, frame: &Frame, place: &Place) -> Result<TyId, ComptimeError> {
        let ty = place_ty(self.db, &frame.body, place);
        self.verified(ty)
    }

    pub(super) fn place(&mut self, frame: &Frame, place: &Place) -> Result<At, ComptimeError> {
        let mut at = match place.base {
            Base::Local(local) => {
                let Some(addr) = frame.local(local.index()) else { return self.verified(None) };
                At {
                    addr,
                    ty: frame.body.local(local).ty,
                    meta: 0,
                    meta_at: Address::NULL,
                }
            }
            Base::Const(id) => {
                let addr = self.const_item(id)?;
                let ty = types::base_ty(self.db, &frame.body, place.base);
                At {
                    addr,
                    ty: self.verified(ty)?,
                    meta: 0,
                    meta_at: Address::NULL,
                }
            }
            // Only a generic body holds one, which `mir::verify` refuses in
            // an instance.
            Base::AbstractConst(_) => return self.verified(None),
        };
        for &proj in frame.body.projs(*place) {
            at = self.project(frame, at, proj)?;
        }
        Ok(at)
    }

    fn project(&mut self, frame: &Frame, at: At, proj: Proj) -> Result<At, ComptimeError> {
        let ty = types::project(self.db, at.ty, proj);
        let ty = self.verified(ty)?;
        let addr = match proj {
            // A field, payload or present value lies inside a sized value,
            // whose layout says where.
            Proj::Field(_) | Proj::Payload(_) | Proj::Present => {
                let layout = self.db.layout(at.ty);
                let offset = match (proj, &layout.kind) {
                    (Proj::Field(index), LayoutKind::Fields(offsets)) => offsets.get(index as usize).copied(),
                    // Every field of a value with no bytes is at its start.
                    (Proj::Field(_), LayoutKind::Zero) => Some(0),
                    (Proj::Payload(_), LayoutKind::Union(union)) => Some(union.payload),
                    (Proj::Present, LayoutKind::Optional(OptionalRepr::Null)) => Some(0),
                    (Proj::Present, LayoutKind::Optional(OptionalRepr::Tagged(union))) => Some(union.payload),
                    _ => None,
                };
                at.addr.plus(self.verified(offset)?)
            }
            Proj::Deref => {
                if matches!(self.db.types.kind(at.ty), TyKind::Raw(_)) {
                    let what = "a raw pointer".to_string();
                    return self.fail(ComptimeErrorKind::NotAtCompileTime { what });
                }
                let target = Address(self.read_word(at.addr, 8)?);
                let (meta, meta_at) = match is_unsized(self.db, ty) {
                    true => (self.read_word(at.addr.plus(8), 8)?, at.addr.plus(8)),
                    false => (0, Address::NULL),
                };
                return Ok(At { addr: target, ty, meta, meta_at });
            }
            // An array, or a slice reached through a reference, which gives
            // its length.
            Proj::Index(local) => {
                let Some(slot) = frame.local(local.index()) else { return self.verified(None) };
                let index = self.read_word(slot, 8)?;
                let (_, len, stride) = self.elements(at.addr, at.ty, at.meta)?;
                if index >= len {
                    return self.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
                }
                at.addr.plus(index * stride)
            }
        };
        Ok(At { addr, ty, meta: 0, meta_at: Address::NULL })
    }
}
