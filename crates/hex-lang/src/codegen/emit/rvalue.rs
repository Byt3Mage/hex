//! Assignments: each rvalue is computed into fresh storage, scratch
//! registers or temporary shadow stack, then moved to the destination. The
//! destination is found after the value is computed, and the two never
//! share storage, so an rvalue may read the place it assigns.
//!
//! When the destination is a whole local in registers or on the shadow
//! stack that the rvalue cannot read, directly or through a reference, the
//! rvalue is computed in the local itself and the move is skipped.

use hex_vm::{copy, daddr, fref, load32u, mcopy, ne, store32};

use super::{
    Emit, FnGen, Malformed,
    loc::{Area, At, Loc, Stored},
};
use crate::{
    codegen::{frame::Slot, liveness, repr::Form},
    layout::{LayoutKind, OptionalRepr, Scalar},
    mir::{Const, Local, Operand, Place, Rvalue, vtable},
    sema::{
        coerce::{Coercion, Pointee},
        ty::{TyId, TyKind},
    },
};

impl FnGen<'_, '_> {
    /// `place = value`. The value is built in fresh storage, then moved to
    /// the place, unless it can be built in the place itself (see
    /// `in_place`).
    pub fn assign(&mut self, place: &Place, value: &Rvalue) -> Emit {
        if let Some(local) = place.as_local()
            && self.in_place(local, value)
        {
            let dest = self.local_loc(local)?;
            return self.rvalue_to(value, &dest);
        }
        let ty = self.place_ty(place)?;
        let tmp = self.value_loc(ty);
        self.rvalue_to(value, &tmp)?;
        if !matches!(tmp.at, At::Zero) {
            let dest = self.place(place)?;
            self.move_to(&tmp, &dest)?;
        }
        Ok(())
    }

    /// Whether `value` can be built straight into the whole local `local`.
    /// The local's storage must need no write barrier, so registers or the
    /// shadow stack, and building must not read the local's old value
    /// while writing the new one: `value` names no part of it, and no
    /// reference to it exists to read it through. A value held in
    /// registers is computed into registers, so it is built on the shadow
    /// stack only when its type is laid out in memory; one that ran out of
    /// registers is computed into fresh registers and then stored.
    /// A local that does not exist is not built in place, and `place`
    /// finds it missing.
    fn in_place(&mut self, local: Local, value: &Rvalue) -> bool {
        let Ok((ty, slot)) = self.local_slot(local) else { return false };
        let storage = match slot {
            Slot::Zero | Slot::Regs { .. } => true,
            Slot::Stack { .. } => self.form(ty) == Form::Memory,
            Slot::Heap { .. } | Slot::Indirect { .. } => false,
        };
        if !storage || (self.borrowed.get(local.index()) != Some(&false)) {
            return false;
        }
        let mut reads = Vec::new();
        liveness::rvalue_reads(&self.body, value, &mut reads);
        !reads.contains(&local)
    }

    /// Computes `value` into `dst`: fresh storage, or a local `in_place`
    /// allows.
    pub fn rvalue_to(&mut self, value: &Rvalue, dst: &Loc) -> Emit {
        match value {
            Rvalue::Use(operand) => self.operand_to(operand, dst)?,
            Rvalue::Binary(op, a, b) => {
                let reg = self.dst_reg(dst)?;
                self.binary(*op, a, b, reg)?;
            }
            Rvalue::Overflows(op, a, b) => {
                let reg = self.dst_reg(dst)?;
                self.overflows(*op, a, b, reg)?;
            }
            Rvalue::Unary(op, a) => {
                let reg = self.dst_reg(dst)?;
                self.unary(*op, a, reg)?;
            }
            Rvalue::Cast(cast, a, to) => {
                let reg = self.dst_reg(dst)?;
                self.cast(*cast, a, *to, reg)?;
            }
            Rvalue::Coerce(coercion, a, to) => self.coerce(*coercion, a, *to, dst)?,
            Rvalue::Ref { place, .. } => {
                let loc = self.place(place)?;
                self.reference_to(&loc, dst)?;
            }
            Rvalue::SubSlice { place, start, end, .. } => self.sub_slice(place, start, end, dst)?,
            Rvalue::Aggregate(ty, operands) => self.aggregate(*ty, operands, dst)?,
            Rvalue::Variant { index, payload, .. } => {
                let payload_ty = self.operand_ty(payload)?;
                self.set_tag(dst, *index)?;
                let at = self.payload(dst, *index as usize, payload_ty)?;
                self.operand_to(payload, &at)?;
            }
            Rvalue::Repeat(operand, count) => self.repeat(operand, *count, dst)?,
            Rvalue::Null(_) => self.null(dst)?,
            Rvalue::IsPresent(place) => {
                let loc = self.place(place)?;
                let reg = self.dst_reg(dst)?;
                self.is_present(&loc, reg)?;
            }
            Rvalue::VariantIndex(place) => {
                let loc = self.place(place)?;
                let reg = self.dst_reg(dst)?;
                self.read_tag(&loc, reg)?;
            }
            Rvalue::Len(place) => {
                let loc = self.place(place)?;
                let reg = self.dst_reg(dst)?;
                self.len(&loc, reg)?;
            }
            Rvalue::Call(callee, args) => self.call(callee, args, dst)?,
            Rvalue::Intrinsic(which, args) => self.intrinsic(*which, args, dst)?,
            // `mir::verify`: only a generic body lowered for the move check
            // holds one, and only instances are compiled.
            Rvalue::Abstract(_) => return Err(Malformed("compiled code holds a value only an instance knows")),
        }
        Ok(())
    }

    /// The one register of a scalar destination. A scalar is held in one
    /// register (`repr`), so its fresh storage (`value_loc`) and a local
    /// built in place (`in_place`) are registers, or nothing for a value
    /// with no bytes.
    pub fn dst_reg(&mut self, dst: &Loc) -> Emit<u8> {
        match dst.at {
            At::Regs(reg) => Ok(reg),
            // The value has no bytes; it is computed into a scratch
            // register nobody reads.
            At::Zero => Ok(self.reg()),
            At::Mem { .. } => Err(Malformed("a scalar is computed into memory")),
        }
    }

    /// Copies or moves `operand` into `dst`.
    pub fn operand_to(&mut self, operand: &Operand, dst: &Loc) -> Emit {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let loc = self.place(place)?;
                self.move_to(&loc, dst)
            }
            Operand::Const(constant) => self.const_to(constant, dst),
        }
    }

    fn const_to(&mut self, constant: &Const, dst: &Loc) -> Emit {
        if matches!(dst.at, At::Zero) {
            return Ok(());
        }
        // A value placed in static data is read from there.
        let placed = match constant {
            Const::Static(id) => Some(self.g.static_value(*id)),
            Const::Layout(ty) => Some(self.g.layout_value(*ty)),
            _ => None,
        };
        if let Some(offset) = placed {
            let base = self.reg();
            self.asm.ops(&daddr(base, offset));
            return self.move_to(&Loc::mem(dst.ty, base, 0, Area::Static), dst);
        }
        // Built in registers, then stored when `dst` is in memory.
        let regs = match dst.at {
            At::Regs(first) => first,
            _ => {
                // Every other constant is a scalar, a string reference, a
                // function, a type id, a type or `void` (`mir::Const`),
                // each held in registers.
                let width = self
                    .regs_repr(dst.ty, "a constant other than a static is held in memory")?
                    .width();
                self.regs(width)
            }
        };
        match constant {
            Const::Scalar { ty, bits } => {
                let scalar = self.scalar_of(*ty)?;
                self.asm.konst(regs, extend(scalar, *bits));
            }
            Const::Void => {}
            Const::Str(text) => {
                let (offset, len) = self.g.string(*text);
                self.asm.ops(&daddr(regs, offset));
                self.asm.konst(regs + 1, len);
            }
            Const::Fn(instance) => {
                let function = self.g.function(*instance);
                self.asm.op(fref(regs, function));
            }
            Const::TypeId(ty) => {
                let id = self.g.type_id(*ty);
                self.asm.konst(regs, id);
            }
            Const::Type(ty) => self.asm.konst(regs, u64::from(ty.index())),
            // `mir::mono` refuses a comptime-only value in run-time code.
            Const::TypeInfo { .. } => return Err(Malformed("a `TypeInfo` reaches run-time code")),
            Const::Module(_) => return Err(Malformed("a `module` value reaches run-time code")),
            Const::Decls { .. } => return Err(Malformed("a `&[Decl]` reaches run-time code")),
            // Read from static data above.
            Const::Static(_) | Const::Layout(_) => {
                return Err(Malformed("a constant in static data is built in registers"));
            }
        }
        if !matches!(dst.at, At::Regs(_)) {
            self.move_to(&Loc::regs(dst.ty, regs), dst)?;
        }
        Ok(())
    }

    fn coerce(&mut self, coercion: Coercion, a: &Operand, to: TyId, dst: &Loc) -> Emit {
        let from_ty = self.operand_ty(a)?;
        match coercion {
            // The operand is never produced; nothing runs past it.
            Coercion::Never => Ok(()),
            Coercion::WrapOptional => match self.g.db.layout(to).kind.clone() {
                LayoutKind::Optional(OptionalRepr::Null) => self.operand_to(a, &Loc { ty: from_ty, ..dst.clone() }),
                _ => {
                    self.set_tag(dst, 1)?;
                    let at = self.payload(dst, 1, from_ty)?;
                    self.operand_to(a, &at)
                }
            },
            // A type value keeps its bits whatever its bounds.
            Coercion::Bounds => self.operand_to(a, &Loc { ty: from_ty, ..dst.clone() }),
            Coercion::ClosureToFn => {
                // `mir::verify` checks that each coercion is one its two
                // types allow: this one converts a closure.
                let TyKind::Closure { id, args, .. } = self.g.db.types.kind(from_ty) else {
                    return Err(Malformed("a value that is not a closure converts to a function"));
                };
                let Ok(instance) = crate::mir::Instance::new(self.g.db, crate::mir::Item::Closure(id), args) else {
                    return Err(Malformed(
                        "a closure's generic arguments are not concrete in compiled code",
                    ));
                };
                let instance = self.g.db.instances.intern(instance);
                let function = self.g.thunk(instance);
                let reg = self.dst_reg(dst)?;
                self.asm.op(fref(reg, function));
                Ok(())
            }
            Coercion::Ref { pointee, .. } => match pointee {
                Pointee::Same => self.operand_to(a, &Loc { ty: from_ty, ..dst.clone() }),
                Pointee::ToAny => self.make_any(a, from_ty, to, dst),
                Pointee::Upcast => self.upcast(a, from_ty, to, dst),
                Pointee::ArrayToSlice => {
                    let reg = self.dst_reg(dst)?;
                    let address = self.operand_reg(a)?;
                    self.asm.op(copy(reg, address));
                    let array = self.pointee(from_ty)?;
                    let (_, len) = self.array_of(array)?;
                    self.asm.konst(reg + 1, len);
                    Ok(())
                }
                // The checker writes a dereferencing coercion as a call,
                // and `mir::verify` allows none in a `Coerce`.
                Pointee::Deref => Err(Malformed("a coercion dereferences")),
            },
        }
    }

    /// `&T` to `&any(..)`: the address, then the type's vtable for each of
    /// the target's parts (`mir::vtable`).
    fn make_any(&mut self, a: &Operand, from_ty: TyId, to: TyId, dst: &Loc) -> Emit {
        let (ty, any) = (self.pointee(from_ty)?, self.pointee(to)?);
        let address = self.operand_reg(a)?;
        self.set_fat_word(dst, 0, address, true)?;
        for (index, part) in vtable::parts(self.g.db, any).into_iter().enumerate() {
            let at = self.g.vtable(ty, part);
            let reg = self.reg();
            self.asm.ops(&daddr(reg, at));
            self.set_fat_word(dst, 1 + (index as u32), reg, false)?;
        }
        Ok(())
    }

    /// `&any(..)` to `&any(..)` with fewer or other traits: the address,
    /// then each vtable the target carries, reached from the source's.
    fn upcast(&mut self, a: &Operand, from_ty: TyId, to: TyId, dst: &Loc) -> Emit {
        let (from_any, to_any) = (self.pointee(from_ty)?, self.pointee(to)?);
        let fat = self.value_loc(from_ty);
        self.operand_to(a, &fat)?;
        let data = self.fat_word(&fat, 0)?;
        self.set_fat_word(dst, 0, data, true)?;
        // `mir::verify` checked that the upcast reaches every wanted trait.
        let routes = vtable::upcast_routes(self.g.db, from_any, to_any)
            .ok_or(Malformed("an upcast the verifier passed reaches no vtable"))?;
        for (index, route) in routes.iter().enumerate() {
            let reg = self.route(&fat, route)?;
            self.set_fat_word(dst, 1 + (index as u32), reg, false)?;
        }
        Ok(())
    }

    /// Writes the register `reg` as word `index` of the reference at
    /// `dst`: the data address when `traced`, which the barrier sees, and
    /// otherwise a vtable or length.
    fn set_fat_word(&mut self, dst: &Loc, index: u32, reg: u8, traced: bool) -> Emit {
        let ty = match traced {
            true => {
                let byte = self.g.db.types.prim(crate::sema::ty::Prim::U8);
                self.g.db.types.intern(TyKind::Ref { mutable: false, to: byte })
            }
            false => self.g.db.types.prim(crate::sema::ty::Prim::U64),
        };
        let word = match self.reference_words(dst)? {
            Stored::Regs(first) => Loc::regs(ty, first.wrapping_add(index as u8)),
            Stored::Mem { base, offset, area } => Loc::mem(ty, base, offset + (8 * u64::from(index)), area),
        };
        self.move_to(&Loc::regs(ty, reg), &word)
    }

    /// The address of `loc` in a register; a place with no bytes has
    /// the address of the empty buffer, since a reference is never 0.
    pub fn address_of(&mut self, loc: &Loc) -> Emit<u8> {
        match loc.at {
            At::Mem { base, offset, .. } => Ok(self.address(base, offset)),
            At::Zero => {
                let reg = self.reg();
                let empty = self.g.empty();
                self.asm.ops(&daddr(reg, empty));
                Ok(reg)
            }
            // `liveness::borrowed` marks the base local of every place a
            // `Ref` or `SubSlice` names, and escape analysis keeps a
            // borrowed local off the registers; every other base is in
            // memory or reached through a reference.
            At::Regs(_) => Err(Malformed("a place whose address is taken is held in registers")),
        }
    }

    /// `dst = &loc`: the address, and for an unsized place the words after
    /// the address of the reference it was reached through: the length of
    /// a slice or `str`, or the vtables of an `any` (`layout::meta_words`).
    /// `dst` may be in registers or, for a reference with more words than
    /// registers hold, in memory.
    fn reference_to(&mut self, loc: &Loc, dst: &Loc) -> Emit {
        let address = self.address_of(loc)?;
        self.set_fat_word(dst, 0, address, true)?;
        if let Some(meta) = loc.meta {
            let words = crate::layout::meta_words(self.g.db, loc.ty);
            let count = self.count_regs(words);
            for word in 0..count {
                self.set_fat_word(dst, 1 + u32::from(word), meta + word, false)?;
            }
        }
        Ok(())
    }

    /// `&place[start..end]`.
    fn sub_slice(&mut self, place: &Place, start: &Operand, end: &Operand, dst: &Loc) -> Emit {
        let loc = self.place(place)?;
        let reg = self.dst_reg(dst)?;
        let elem = self.element_of(loc.ty)?;
        let stride = self.g.db.layout(elem).size;
        let data = self.address_of(&loc)?;
        let re = self.operand_reg(end)?;
        // A slice from the start begins where the place does and is as
        // long as its end. The length goes first: `end` may be read from
        // the destination's own first register.
        if let Operand::Const(Const::Scalar { bits: 0, .. }) = start {
            self.asm.op(copy(reg + 1, re));
            self.asm.op(copy(reg, data));
            return Ok(());
        }
        let rs = self.operand_reg(start)?;
        match stride {
            1 => self.add_regs(reg, data, rs),
            _ => {
                let scaled = self.reg();
                self.mul_const(scaled, rs, stride);
                self.add_regs(reg, data, scaled);
            }
        }
        self.asm.op(hex_vm::sub(reg + 1, re, rs));
        Ok(())
    }

    fn aggregate(&mut self, ty: TyId, operands: &[Operand], dst: &Loc) -> Emit {
        match self.g.db.types.kind(ty) {
            TyKind::Array(elem, _) => {
                for (index, operand) in operands.iter().enumerate() {
                    let at = self.element(dst, index as u64, elem);
                    self.operand_to(operand, &at)?;
                }
            }
            _ => {
                let fields = self.fields_of(ty)?;
                for ((index, operand), field) in operands.iter().enumerate().zip(fields) {
                    let at = self.field(dst, index, field)?;
                    self.operand_to(operand, &at)?;
                }
            }
        }
        Ok(())
    }

    /// `[operand; count]`: the first element, then copies of it.
    fn repeat(&mut self, operand: &Operand, count: u64, dst: &Loc) -> Emit {
        if count == 0 {
            return Ok(());
        }
        let (elem, _) = self.array_of(dst.ty)?;
        let first = self.element(dst, 0, elem);
        self.operand_to(operand, &first)?;
        match dst.at {
            At::Regs(_) => {
                for index in 1..count {
                    let at = self.element(dst, index, elem);
                    self.move_to(&first, &at)?;
                }
            }
            At::Mem { base, offset, .. } => {
                // Doubling: the filled prefix is copied after itself.
                let stride = self.g.db.layout(elem).size;
                let start = self.address(base, offset);
                let (to, len) = (self.reg(), self.reg());
                let mut filled = 1;
                while filled < count {
                    let n = filled.min(count - filled);
                    self.add_const(to, start, filled * stride);
                    self.asm.konst(len, n * stride);
                    self.asm.op(mcopy(to, start, len));
                    filled += n;
                }
            }
            At::Zero => {}
        }
        Ok(())
    }

    /// The empty value of an optional.
    pub fn null(&mut self, dst: &Loc) -> Emit {
        match self.g.db.layout(dst.ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => match dst.at {
                At::Regs(first) => {
                    let width = self.form(dst.ty).width();
                    for i in 0..width {
                        self.asm.konst(first + i, 0);
                    }
                }
                At::Mem { base, offset, .. } => {
                    let zero = self.frame.zero;
                    self.store_scalar(Scalar::Address, zero, base, offset);
                }
                At::Zero => {}
            },
            _ => self.set_tag(dst, 0)?,
        }
        Ok(())
    }

    /// Writes the tag of the union or tagged optional at `dst`.
    pub fn set_tag(&mut self, dst: &Loc, tag: u32) -> Emit {
        match dst.at {
            At::Regs(first) => self.asm.konst(first, u64::from(tag)),
            At::Mem { base, offset, .. } => {
                let tag_at = self.union_at(dst.ty)?.tag;
                let reg = self.reg();
                self.asm.konst(reg, u64::from(tag));
                let (base, off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(store32(base, off, reg));
            }
            At::Zero => {}
        }
        Ok(())
    }

    /// Reads the tag of the union or tagged optional at `loc` into `dst`.
    /// Its tag takes four bytes (`layout::UnionAt`), so it has bytes.
    pub fn read_tag(&mut self, loc: &Loc, dst: u8) -> Emit {
        match loc.stored().ok_or(Malformed("a union has no bytes"))? {
            Stored::Regs(first) => self.asm.op(copy(dst, first)),
            Stored::Mem { base, offset, .. } => {
                let tag_at = self.union_at(loc.ty)?.tag;
                let (base, off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(load32u(dst, base, off));
            }
        }
        Ok(())
    }

    /// `dst = whether the optional at loc holds a value`.
    pub fn is_present(&mut self, loc: &Loc, dst: u8) -> Emit {
        let zero = self.frame.zero;
        match self.g.db.layout(loc.ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => {
                // A null-niche optional is its reference's own words.
                let word = match self.reference_words(loc)? {
                    Stored::Regs(first) => first,
                    Stored::Mem { base, offset, .. } => {
                        let reg = self.reg();
                        self.load_word(reg, base, offset);
                        reg
                    }
                };
                self.asm.op(ne(dst, word, zero));
            }
            _ => {
                self.read_tag(loc, dst)?;
                self.asm.op(ne(dst, dst, zero));
            }
        }
        Ok(())
    }

    /// `dst = the element count of the array, slice or str at loc`. An
    /// unsized place is reached through a reference, whose words after
    /// the address it carries (`Loc::meta`), the first its length.
    pub fn len(&mut self, loc: &Loc, dst: u8) -> Emit {
        match self.g.db.types.kind(loc.ty) {
            TyKind::Array(_, len) => {
                let len = self.length(len)?;
                self.asm.konst(dst, len);
            }
            _ => {
                let meta = loc.meta.ok_or(Malformed("an unsized place carries no length"))?;
                self.asm.op(copy(dst, meta));
            }
        }
        Ok(())
    }
}

/// A constant's bits, zero-extended in its own width, as its register
/// holds them: sign-extended for a signed integer.
fn extend(scalar: Scalar, bits: u64) -> u64 {
    match scalar {
        Scalar::Int { bytes, signed: true } if bytes < 8 => {
            let shift = 64 - (u32::from(bytes) * 8);
            (((bits << shift) as i64) >> shift) as u64
        }
        _ => bits,
    }
}
