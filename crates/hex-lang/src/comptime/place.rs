//! Places as addresses. A place starts at its base, a local's object or a
//! constant's static object, and each projection moves the address:
//!
//! - `Field(i)` adds the field's offset; `Payload(i)` and `Present` add the
//!   payload's offset, which is 0 for an optional with a null niche;
//! - `Deref` reads the reference. A reference to a slice or a `str` adds
//!   the length, and one to an `any(..)` its vtables
//!   (`layout::meta_words`); where those words are travels with the
//!   address, and the first of them as `meta`;
//! - `Index(l)` adds the index times the element's size. Lowering checks
//!   the index first, and reaches a `vec`'s elements through its buffer
//!   field.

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
    sema::ty::{TyId, TyKind},
};

use super::memory::{Address, word};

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
    /// The type of a place in `frame`'s body.
    pub(super) fn place_ty(&mut self, frame: &Frame, place: &Place) -> TyId {
        place_ty(self.db, &frame.body, place).expect("lowered places are valid")
    }

    pub(super) fn place(&mut self, frame: &Frame, place: &Place) -> Result<At, ComptimeError> {
        let mut at = match place.base {
            Base::Local(local) => At {
                addr: frame.local(local.index()),
                ty: frame.body.local(local).ty,
                meta: 0,
                meta_at: Address::NULL,
            },
            Base::Const(id) => At {
                addr: self.const_item(id)?,
                ty: types::base_ty(self.db, &frame.body, place.base).expect("constants have types"),
                meta: 0,
                meta_at: Address::NULL,
            },
        };
        for &proj in frame.body.projs(*place) {
            at = self.project(frame, at, proj)?;
        }
        Ok(at)
    }

    fn project(&mut self, frame: &Frame, at: At, proj: Proj) -> Result<At, ComptimeError> {
        let ty = types::project(self.db, at.ty, proj).expect("lowered projections are valid");
        let addr = match proj {
            Proj::Field(index) => match &self.db.layout(at.ty).kind {
                LayoutKind::Fields(offsets) => at.addr.plus(offsets[index as usize]),
                _ => at.addr,
            },
            Proj::Payload(_) => match &self.db.layout(at.ty).kind {
                LayoutKind::Union(union) => at.addr.plus(union.payload),
                other => unreachable!("a payload is read from a union, not {other:?}"),
            },
            Proj::Present => match &self.db.layout(at.ty).kind {
                LayoutKind::Optional(OptionalRepr::Null) => at.addr,
                LayoutKind::Optional(OptionalRepr::Tagged(union)) => at.addr.plus(union.payload),
                other => unreachable!("a present value is read from an optional, not {other:?}"),
            },
            Proj::Deref => {
                if matches!(self.db.types.kind(at.ty), TyKind::Raw(_)) {
                    let what = "a raw pointer".to_string();
                    return self.fail(ComptimeErrorKind::NotAtCompileTime { what });
                }
                let target = Address(self.memory.read_word(at.addr, 8));
                let (meta, meta_at) = match is_unsized(self.db, ty) {
                    true => (self.memory.read_word(at.addr.plus(8), 8), at.addr.plus(8)),
                    false => (0, Address::NULL),
                };
                return Ok(At { addr: target, ty, meta, meta_at });
            }
            Proj::Index(local) => {
                let index = word(self.memory.read(frame.local(local.index()), 8));
                let stride = self.size(ty);
                at.addr.plus(index * stride)
            }
        };
        Ok(At { addr, ty, meta: 0, meta_at: Address::NULL })
    }
}
