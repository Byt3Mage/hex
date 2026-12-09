//! Places as locations. A location is a value of a known type held either
//! in registers or in memory at a register's address plus an offset;
//! projections narrow it to a part. Reaching through a reference loads the
//! address into a scratch register, and indexing computes the element's
//! address into one.
//!
//! A location in memory records what memory it is (`Area`), which decides
//! whether a store into it needs a write barrier: only memory that may be
//! a heap object does.

use std::rc::Rc;

use hex_vm::{daddr, load};

use super::FnGen;
use crate::{
    codegen::{frame::Slot, repr::Repr},
    layout::{LayoutKind, OptionalRepr},
    mir::{Base, Local, Place, Proj, types},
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

    /// The same storage seen as a value of type `ty` further in by
    /// `offset` bytes, or `reg` registers.
    fn part(&self, ty: TyId, reg: u8, offset: u64, repr: &Repr) -> Loc {
        let at = match (self.at, repr) {
            (_, Repr::Zero) | (At::Zero, _) => At::Zero,
            (At::Regs(first), _) => At::Regs(first + reg),
            (At::Mem { base, offset: at, area }, _) => At::Mem { base, offset: at + offset, area },
        };
        Loc { ty, at, meta: None }
    }
}

impl FnGen<'_, '_> {
    pub fn repr(&mut self, ty: TyId) -> Rc<Repr> {
        self.g.reprs.of(self.g.db, ty)
    }

    /// Where local `local` lives.
    pub fn local_loc(&mut self, local: Local) -> Loc {
        let ty = self.body.local(local).ty;
        match self.frame.slot(local).clone() {
            Slot::Zero => Loc::zero(ty),
            Slot::Regs { first, .. } => Loc::regs(ty, first),
            Slot::Stack { offset } => {
                self.use_stack();
                Loc::mem(ty, self.frame.sp, u64::from(offset), Area::Stack)
            }
            Slot::Heap { ptr } | Slot::Indirect { ptr } => Loc::mem(ty, ptr, 0, Area::Any),
        }
    }

    /// The location of a place.
    pub fn place(&mut self, place: &Place) -> Loc {
        let mut loc = match place.base {
            Base::Local(local) => self.local_loc(local),
            Base::Const(id) => {
                let ty = types::base_ty(self.g.db, &self.body, place.base).expect("lowered places are valid");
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
            // Only a broken body holds one, and `function` writes none.
            Base::AbstractConst(ty) => {
                self.g
                    .internal_error("compiled code reads a constant only an instance knows");
                Loc::mem(ty, self.frame.zero, 0, Area::Static)
            }
        };
        let body = self.body.clone();
        for &proj in body.projs(*place) {
            loc = self.project(loc, proj);
        }
        loc
    }

    /// `loc` narrowed by one projection.
    pub fn project(&mut self, loc: Loc, proj: Proj) -> Loc {
        let ty = types::project(self.g.db, loc.ty, proj).expect("lowered places are valid");
        match proj {
            Proj::Field(index) => self.field(&loc, index as usize, ty),
            Proj::Payload(index) => self.payload(&loc, index as usize, ty),
            Proj::Present => match self.g.db.layout(loc.ty).kind.clone() {
                LayoutKind::Optional(OptionalRepr::Null) => Loc { ty, ..loc },
                _ => self.payload(&loc, 1, ty),
            },
            Proj::Deref => self.deref(&loc, ty),
            Proj::Index(index) => self.index(&loc, index, ty),
        }
    }

    /// Field `index` of a struct, tuple or closure, or word `index` of a fat
    /// reference.
    pub fn field(&mut self, loc: &Loc, index: usize, ty: TyId) -> Loc {
        let repr = self.repr(loc.ty);
        let layout = self.g.db.layout(loc.ty);
        let offset = match &layout.kind {
            LayoutKind::Fields(offsets) => offsets[index],
            _ => 0,
        };
        let (reg, part) = match repr.as_ref() {
            Repr::Parts { parts, .. } => (parts[index].reg, parts[index].repr.clone()),
            _ => (0, self.repr(ty)),
        };
        loc.part(ty, reg, offset, &part)
    }

    /// Element `index` of an array, known at compile time.
    pub fn element(&mut self, loc: &Loc, index: u64, elem: TyId) -> Loc {
        let repr = self.repr(elem);
        let stride = self.g.db.layout(elem).size;
        let width = if repr.is_memory() { 0 } else { repr.width() };
        loc.part(elem, (index as u8).wrapping_mul(width), index * stride, &repr)
    }

    /// The payload of variant `index` of a union or tagged optional.
    pub fn payload(&mut self, loc: &Loc, index: usize, ty: TyId) -> Loc {
        let repr = self.repr(loc.ty);
        let payload_at = match self.g.db.layout(loc.ty).kind.clone() {
            LayoutKind::Union(at) | LayoutKind::Optional(OptionalRepr::Tagged(at)) => at.payload,
            _ => unreachable!("a payload belongs to a union or tagged optional"),
        };
        let variant = match repr.as_ref() {
            Repr::Union { variants, .. } => variants[index].clone(),
            _ => self.repr(ty),
        };
        loc.part(ty, 1, payload_at, &variant)
    }

    /// What the reference or raw pointer at `loc` points at.
    fn deref(&mut self, loc: &Loc, ty: TyId) -> Loc {
        let (address, meta) = match loc.at {
            At::Regs(first) => (first, Some(first + 1)),
            At::Mem { base, offset, .. } => {
                let reg = self.reg();
                self.load_word(reg, base, offset);
                let meta = match crate::layout::is_unsized(self.g.db, ty) {
                    true => {
                        let words = crate::layout::meta_words(self.g.db, ty);
                        let meta = self.regs(words as u32);
                        for word in 0..words {
                            self.load_word(meta + (word as u8), base, offset + 8 + (8 * word as u64));
                        }
                        Some(meta)
                    }
                    false => None,
                };
                (reg, meta)
            }
            At::Zero => unreachable!("a reference has bytes"),
        };
        let meta = match crate::layout::is_unsized(self.g.db, ty) {
            true => meta,
            false => None,
        };
        Loc {
            ty,
            at: At::Mem { base: address, offset: 0, area: Area::Any },
            meta,
        }
    }

    /// The element of an array or slice at the index local `index` holds.
    fn index(&mut self, loc: &Loc, index: Local, elem: TyId) -> Loc {
        let stride = self.g.db.layout(elem).size;
        let index = self.read_word(index);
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
                Loc::mem(elem, scaled, offset, area)
            }
            // An array with no elements has no bytes, and no index fits it:
            // the bounds check in front traps, so the element is never
            // reached, and any location stands for it.
            At::Zero => Loc::mem(elem, offset_reg, 0, Area::Any),
            At::Regs(_) => unreachable!("an array indexed at run time lives in memory"),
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
    pub fn read_word(&mut self, local: Local) -> u8 {
        let loc = self.local_loc(local);
        match loc.at {
            At::Regs(reg) => reg,
            _ => {
                let reg = self.reg();
                self.move_to(&loc, &Loc::regs(loc.ty, reg));
                reg
            }
        }
    }

    /// Fresh storage for a value of `ty`: scratch registers, or temporary
    /// shadow stack for a `Memory` value.
    pub fn value_loc(&mut self, ty: TyId) -> Loc {
        let repr = self.repr(ty);
        match repr.as_ref() {
            Repr::Zero => Loc::zero(ty),
            Repr::Memory => self.temp(ty),
            repr => {
                let first = self.regs(u32::from(repr.width()));
                Loc::regs(ty, first)
            }
        }
    }
}
