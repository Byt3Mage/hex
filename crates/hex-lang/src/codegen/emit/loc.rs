//! Places as locations. A location is a value of a known type held either
//! in registers or in memory at a register's address plus an offset;
//! projections narrow it to a part. Reaching through a reference loads the
//! address into a scratch register, and indexing computes the element's
//! address into one.
//!
//! A location in memory records what memory it is (`Area`), which decides
//! whether a store into it needs a write barrier: only memory that may be
//! a heap object does.

use hex_vm::{daddr, load};

use super::{Emit, FnGen, Malformed};
use crate::{
    codegen::{
        frame::Slot,
        repr::{Form, Repr},
    },
    layout::{LayoutKind, OptionalRepr},
    mir::{Base, Local, Place, Proj},
    sema::ty::TyId,
};

#[derive(Clone, Debug)]
pub struct Loc {
    pub ty: TyId,
    pub at: At,
    /// For a place of an unsized type, reached through a reference: the
    /// first of the registers holding the reference's words after the
    /// address, the length of a slice or `str` or the vtables of an `any`
    /// (`layout::meta_words`).
    pub meta: Option<u8>,
}

#[derive(Clone, Copy, Debug)]
pub enum At {
    /// A value with no bytes.
    Zero,
    /// In registers from this one.
    Regs(u8),
    Mem {
        base: u8,
        offset: u64,
        area: Area,
    },
}

/// Where a value with bytes is: `At` without `Zero`, for code that reads or
/// writes a value's words.
#[derive(Clone, Copy, Debug)]
pub enum Stored {
    Regs(u8),
    Mem { base: u8, offset: u64, area: Area },
}

/// A place in memory: a register's address plus an offset.
#[derive(Clone, Copy, Debug)]
pub struct Mem {
    pub base: u8,
    pub offset: u64,
    pub area: Area,
}

/// What memory a location is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Area {
    /// This function's shadow-stack frame, which the collector scans whole.
    Stack,
    /// Static data, which is never written.
    Static,
    /// A heap object allocated since the last statement started, which
    /// holds nothing yet.
    Fresh,
    /// Anywhere, the heap included.
    Any,
}

impl Loc {
    pub fn regs(ty: TyId, first: u8) -> Loc {
        Loc { ty, at: At::Regs(first), meta: None }
    }

    pub fn zero(ty: TyId) -> Loc {
        Loc { ty, at: At::Zero, meta: None }
    }

    pub fn mem(ty: TyId, base: u8, offset: u64, area: Area) -> Loc {
        Loc { ty, at: At::Mem { base, offset, area }, meta: None }
    }

    /// A value of type `ty` at `mem`.
    pub fn at_mem(ty: TyId, mem: Mem) -> Loc {
        Loc::mem(ty, mem.base, mem.offset, mem.area)
    }

    /// Where the value's bytes are; `None` for a value with none.
    pub fn stored(&self) -> Option<Stored> {
        match self.at {
            At::Zero => None,
            At::Regs(first) => Some(Stored::Regs(first)),
            At::Mem { base, offset, area } => Some(Stored::Mem { base, offset, area }),
        }
    }

    /// The same storage seen as a value of type `ty` further in by
    /// `offset` bytes, or `reg` registers, held as `form`.
    fn part(&self, ty: TyId, reg: u8, offset: u64, form: &Form) -> Loc {
        let at = match self.at {
            _ if form.is_zero() => At::Zero,
            At::Zero => At::Zero,
            At::Regs(first) => At::Regs(first.wrapping_add(reg)),
            At::Mem { base, offset: at, area } => At::Mem { base, offset: at + offset, area },
        };
        Loc { ty, at, meta: None }
    }
}

impl FnGen<'_, '_> {
    /// Where the value of a reference, whose type `layout` lays out in one
    /// word or more, is: a reference always has bytes.
    pub fn reference_words(&self, loc: &Loc) -> Emit<Stored> {
        loc.stored().ok_or(Malformed("a reference has no bytes"))
    }

    /// The type of `local` and where it lives: every local a place names
    /// exists (`mir::verify`), and `Frame::plan` gives each one a slot.
    pub fn local_slot(&self, local: Local) -> Emit<(TyId, Slot)> {
        let missing = Malformed("a place names a local that does not exist");
        let ty = self.body.locals.get(local.index()).ok_or(missing)?.ty;
        let slot = self.frame.slots.get(local.index()).ok_or(missing)?.clone();
        Ok((ty, slot))
    }

    /// Where local `local` lives.
    pub fn local_loc(&mut self, local: Local) -> Emit<Loc> {
        let (ty, slot) = self.local_slot(local)?;
        Ok(match slot {
            Slot::Zero => Loc::zero(ty),
            Slot::Regs { first, .. } => Loc::regs(ty, first),
            Slot::Stack { offset } => {
                self.use_stack();
                Loc::mem(ty, self.frame.sp, u64::from(offset), Area::Stack)
            }
            Slot::Heap { ptr } | Slot::Indirect { ptr } => Loc::mem(ty, ptr, 0, Area::Any),
        })
    }

    /// The location of a place.
    pub fn place(&mut self, place: &Place) -> Emit<Loc> {
        let mut loc = match place.base {
            Base::Local(local) => self.local_loc(local)?,
            Base::Const(id) => {
                let ty = self.base_ty(place.base)?;
                match self.g.const_value(id) {
                    Some(offset) => {
                        let reg = self.reg();
                        self.asm.ops(&daddr(reg, offset));
                        Loc::mem(ty, reg, 0, Area::Static)
                    }
                    // The failure is reported and the module discarded.
                    None => Loc::mem(ty, self.frame.zero, 0, Area::Static),
                }
            }
            // `mir::verify`: only a generic body lowered for the move check
            // holds one, and only instances are compiled.
            Base::AbstractConst(_) => return Err(Malformed("compiled code reads a constant only an instance knows")),
        };
        let body = self.body.clone();
        for &proj in body.projs(*place) {
            loc = self.project(loc, proj)?;
        }
        Ok(loc)
    }

    /// `loc` narrowed by one projection.
    pub fn project(&mut self, loc: Loc, proj: Proj) -> Emit<Loc> {
        let ty = self.project_ty(loc.ty, proj)?;
        match proj {
            Proj::Field(index) => self.field(&loc, index as usize, ty),
            Proj::Payload(index) => self.payload(&loc, index as usize, ty),
            Proj::Present => match self.g.db.layout(loc.ty).kind.clone() {
                LayoutKind::Optional(OptionalRepr::Null) => Ok(Loc { ty, ..loc }),
                _ => self.payload(&loc, 1, ty),
            },
            Proj::Deref => self.deref(&loc, ty),
            Proj::Index(index) => self.index(&loc, index, ty),
        }
    }

    /// Field `index` of a struct, tuple or closure, or word `index` of a fat
    /// reference. The field exists: `project_ty` found its type.
    pub fn field(&mut self, loc: &Loc, index: usize, ty: TyId) -> Emit<Loc> {
        let missing = Malformed("a field past its type's fields");
        let offset = match &self.g.db.layout(loc.ty).kind {
            LayoutKind::Fields(offsets) => *offsets.get(index).ok_or(missing)?,
            _ => 0,
        };
        let whole = self.form(loc.ty);
        let (reg, part) = match &whole {
            Form::Regs(repr) => match repr.as_ref() {
                Repr::Parts { parts, .. } => {
                    let part = parts.get(index).ok_or(missing)?;
                    (part.reg, Form::Regs(part.repr.clone()))
                }
                _ => (0, self.form(ty)),
            },
            Form::Memory => (0, self.form(ty)),
        };
        Ok(loc.part(ty, reg, offset, &part))
    }

    /// Element `index` of an array, known at compile time. An array held
    /// in registers holds every element in them, `index * width` below its
    /// width, which is at most 255.
    pub fn element(&mut self, loc: &Loc, index: u64, elem: TyId) -> Loc {
        let form = self.form(elem);
        let stride = self.g.db.layout(elem).size;
        loc.part(elem, (index as u8).wrapping_mul(form.width()), index * stride, &form)
    }

    /// The payload of variant `index` of a union or tagged optional.
    pub fn payload(&mut self, loc: &Loc, index: usize, ty: TyId) -> Emit<Loc> {
        let payload_at = self.union_at(loc.ty)?.payload;
        let variant = match self.form(loc.ty) {
            Form::Regs(repr) => match repr.as_ref() {
                Repr::Union { variants, .. } => {
                    let variant = variants
                        .get(index)
                        .ok_or(Malformed("a variant past its union's variants"))?;
                    Form::Regs(variant.clone())
                }
                _ => self.form(ty),
            },
            Form::Memory => self.form(ty),
        };
        Ok(loc.part(ty, 1, payload_at, &variant))
    }

    /// What the reference or raw pointer at `loc` points at.
    fn deref(&mut self, loc: &Loc, ty: TyId) -> Emit<Loc> {
        let unsized_ = crate::layout::is_unsized(self.g.db, ty);
        let (address, meta) = match self.reference_words(loc)? {
            Stored::Regs(first) => (first, unsized_.then(|| first.wrapping_add(1))),
            Stored::Mem { base, offset, .. } => {
                let reg = self.reg();
                self.load_word(reg, base, offset);
                let meta = match unsized_ {
                    true => {
                        let words = crate::layout::meta_words(self.g.db, ty);
                        let count = self.count_regs(words);
                        let meta = self.regs(count);
                        for word in 0..count {
                            self.load_word(meta + word, base, offset + 8 + (8 * u64::from(word)));
                        }
                        Some(meta)
                    }
                    false => None,
                };
                (reg, meta)
            }
        };
        Ok(Loc {
            ty,
            at: At::Mem { base: address, offset: 0, area: Area::Any },
            meta,
        })
    }

    /// The element of an array or slice at the index local `index` holds.
    fn index(&mut self, loc: &Loc, index: Local, elem: TyId) -> Emit<Loc> {
        let stride = self.g.db.layout(elem).size;
        let index = self.read_word(index)?;
        let scaled = self.reg();
        // One-byte elements are found at the index itself.
        let offset_reg = match stride {
            1 => index,
            _ => {
                self.mul_const(scaled, index, stride);
                scaled
            }
        };
        match loc.at {
            At::Mem { base, offset, area } => {
                self.add_regs(scaled, offset_reg, base);
                Ok(Loc::mem(elem, scaled, offset, area))
            }
            // An array with no elements has no bytes, and no index fits it:
            // the bounds check in front traps, so the element is never
            // reached, and any location stands for it.
            At::Zero => Ok(Loc::mem(elem, offset_reg, 0, Area::Any)),
            // `Frame::plan` keeps every local indexed at run time on the
            // stack, and a slice is reached through a reference, so an
            // indexed place is in memory.
            At::Regs(_) => Err(Malformed("an array indexed at run time is held in registers")),
        }
    }

    /// Loads the word at `base + offset` into `dst`.
    pub fn load_word(&mut self, dst: u8, base: u8, offset: u64) {
        let (base, offset) = self.reach_offset(base, offset);
        self.asm.op(load(dst, base, offset));
    }

    /// A base register and an 8-bit offset reaching `base + offset`.
    pub fn reach_offset(&mut self, base: u8, offset: u64) -> (u8, u8) {
        match u8::try_from(offset) {
            Ok(small) => (base, small),
            Err(_) => {
                let reg = self.reg();
                self.add_const(reg, base, offset);
                (reg, 0)
            }
        }
    }

    /// A register holding the address of a location in memory.
    pub fn address(&mut self, base: u8, offset: u64) -> u8 {
        if offset == 0 {
            return base;
        }
        let reg = self.reg();
        self.add_const(reg, base, offset);
        reg
    }

    /// A register holding the one-word value of `local`: its own register,
    /// or a scratch one it is loaded into.
    pub fn read_word(&mut self, local: Local) -> Emit<u8> {
        let loc = self.local_loc(local)?;
        match loc.at {
            At::Regs(reg) => Ok(reg),
            _ => {
                let reg = self.reg();
                self.move_to(&loc, &Loc::regs(loc.ty, reg))?;
                Ok(reg)
            }
        }
    }

    /// Fresh storage for a value of `ty`: scratch registers, or temporary
    /// shadow stack for a value held in memory.
    pub fn value_loc(&mut self, ty: TyId) -> Loc {
        match self.form(ty) {
            Form::Memory => self.temp(ty),
            form if form.is_zero() => Loc::zero(ty),
            form => {
                let first = self.regs(form.width());
                Loc::regs(ty, first)
            }
        }
    }
}
