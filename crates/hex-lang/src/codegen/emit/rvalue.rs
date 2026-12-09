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
    FnGen,
    loc::{Area, At, Loc},
};
use crate::{
    codegen::{frame::Slot, liveness, repr::Repr},
    layout::{LayoutKind, OptionalRepr, Scalar},
    mir::{Const, Local, Operand, Place, Rvalue, types, vtable},
    sema::{
        coerce::{Coercion, Pointee},
        ty::{TyId, TyKind},
    },
};

impl FnGen<'_, '_> {
    /// `place = value`. The value is built in fresh storage, then moved to
    /// the place, unless it can be built in the place itself (see
    /// `in_place`).
    pub fn assign(&mut self, place: &Place, value: &Rvalue) {
        if let Some(local) = place.as_local()
            && self.in_place(local, value)
        {
            let dest = self.local_loc(local);
            self.rvalue_to(value, &dest);
            return;
        }
        let ty = types::place_ty(self.g.db, &self.body, place).expect("lowered places are valid");
        let tmp = self.value_loc(ty);
        self.rvalue_to(value, &tmp);
        if !matches!(tmp.at, At::Zero) {
            let dest = self.place(place);
            self.move_to(&tmp, &dest);
        }
    }

    /// Whether `value` can be built straight into the whole local `local`.
    /// The local's storage must need no write barrier, so registers or the
    /// shadow stack, and building must not read the local's old value
    /// while writing the new one: `value` names no part of it, and no
    /// reference to it exists to read it through. A value held in
    /// registers is computed into registers, so it is built on the shadow
    /// stack only when its type is laid out in memory; one that ran out of
    /// registers is computed into fresh registers and then stored.
    fn in_place(&mut self, local: Local, value: &Rvalue) -> bool {
        let storage = match self.frame.slot(local) {
            Slot::Zero | Slot::Regs { .. } => true,
            Slot::Stack { .. } => {
                let ty = self.body.local(local).ty;
                matches!(self.repr(ty).as_ref(), Repr::Memory)
            }
            Slot::Heap { .. } | Slot::Indirect { .. } => false,
        };
        if !storage || self.borrowed[local.index()] {
            return false;
        }
        let mut reads = Vec::new();
        liveness::rvalue_reads(&self.body, value, &mut reads);
        !reads.contains(&local)
    }

    /// Computes `value` into `dst`: fresh storage, or a local `in_place`
    /// allows.
    pub fn rvalue_to(&mut self, value: &Rvalue, dst: &Loc) {
        match value {
            Rvalue::Use(operand) => self.operand_to(operand, dst),
            Rvalue::Binary(op, a, b) => {
                let reg = self.dst_reg(dst);
                self.binary(*op, a, b, reg);
            }
            Rvalue::Overflows(op, a, b) => {
                let reg = self.dst_reg(dst);
                self.overflows(*op, a, b, reg);
            }
            Rvalue::Unary(op, a) => {
                let reg = self.dst_reg(dst);
                self.unary(*op, a, reg);
            }
            Rvalue::Cast(cast, a, to) => {
                let reg = self.dst_reg(dst);
                self.cast(*cast, a, *to, reg);
            }
            Rvalue::Coerce(coercion, a, to) => self.coerce(*coercion, a, *to, dst),
            Rvalue::Ref { place, .. } => {
                let loc = self.place(place);
                let reg = self.dst_reg(dst);
                self.reference(&loc, reg);
            }
            Rvalue::SubSlice { place, start, end, .. } => self.sub_slice(place, start, end, dst),
            Rvalue::Aggregate(ty, operands) => self.aggregate(*ty, operands, dst),
            Rvalue::Variant { index, payload, .. } => {
                let payload_ty = types::operand_ty(self.g.db, &self.body, payload).expect("lowered operands are valid");
                self.set_tag(dst, *index);
                let at = self.payload(dst, *index as usize, payload_ty);
                self.operand_to(payload, &at);
            }
            Rvalue::Repeat(operand, count) => self.repeat(operand, *count, dst),
            Rvalue::Null(_) => self.null(dst),
            Rvalue::IsPresent(place) => {
                let loc = self.place(place);
                let reg = self.dst_reg(dst);
                self.is_present(&loc, reg);
            }
            Rvalue::VariantIndex(place) => {
                let loc = self.place(place);
                let reg = self.dst_reg(dst);
                self.read_tag(&loc, reg);
            }
            Rvalue::Len(place) => {
                let loc = self.place(place);
                let reg = self.dst_reg(dst);
                self.len(&loc, reg);
            }
            Rvalue::Call(callee, args) => self.call(callee, args, dst),
            Rvalue::Intrinsic(which, args) => self.intrinsic(*which, args, dst),
            // Only a broken body holds one, and `function` writes none.
            Rvalue::Abstract(_) => self
                .g
                .internal_error("compiled code holds a value only an instance knows"),
        }
    }

    /// The one register of a scalar destination.
    pub fn dst_reg(&mut self, dst: &Loc) -> u8 {
        match dst.at {
            At::Regs(reg) => reg,
            // The value has no bytes; it is computed into a scratch
            // register nobody reads.
            At::Zero => self.reg(),
            At::Mem { .. } => unreachable!("a scalar is computed into a register"),
        }
    }

    /// Copies or moves `operand` into `dst`.
    pub fn operand_to(&mut self, operand: &Operand, dst: &Loc) {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let loc = self.place(place);
                self.move_to(&loc, dst);
            }
            Operand::Const(constant) => self.const_to(constant, dst),
        }
    }

    fn const_to(&mut self, constant: &Const, dst: &Loc) {
        if matches!(dst.at, At::Zero) {
            return;
        }
        // Built in registers, then stored when `dst` is in memory.
        let regs = match dst.at {
            At::Regs(first) => first,
            _ => {
                if let Const::Static(id) = constant {
                    let offset = self.g.static_value(*id);
                    let base = self.reg();
                    self.asm.ops(&daddr(base, offset));
                    self.move_to(&Loc::mem(dst.ty, base, 0, Area::Static), dst);
                    return;
                }
                let width = self.repr(dst.ty).width();
                self.regs(u32::from(width))
            }
        };
        match constant {
            Const::Scalar { ty, bits } => {
                let scalar = self.scalar_of(*ty);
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
            Const::TypeInfo { ty, viewer } => {
                let offset = self.g.type_info(*ty, *viewer);
                self.asm.ops(&daddr(regs, offset));
            }
            Const::Type(ty) => self.asm.konst(regs, u64::from(ty.index())),
            Const::Static(id) => {
                let offset = self.g.static_value(*id);
                let base = self.reg();
                self.asm.ops(&daddr(base, offset));
                self.move_to(&Loc::mem(dst.ty, base, 0, Area::Static), &Loc::regs(dst.ty, regs));
            }
        }
        if !matches!(dst.at, At::Regs(_)) {
            self.move_to(&Loc::regs(dst.ty, regs), dst);
        }
    }

    fn coerce(&mut self, coercion: Coercion, a: &Operand, to: TyId, dst: &Loc) {
        let from_ty = types::operand_ty(self.g.db, &self.body, a).expect("lowered operands are valid");
        match coercion {
            // The operand is never produced; nothing runs past it.
            Coercion::Never => {}
            Coercion::WrapOptional => match self.g.db.layout(to).kind.clone() {
                LayoutKind::Optional(OptionalRepr::Null) => self.operand_to(a, &Loc { ty: from_ty, ..dst.clone() }),
                _ => {
                    self.set_tag(dst, 1);
                    let at = self.payload(dst, 1, from_ty);
                    self.operand_to(a, &at);
                }
            },
            Coercion::ClosureToFn => {
                let TyKind::Closure { id, args, .. } = self.g.db.types.kind(from_ty) else {
                    unreachable!("only a closure converts to a function")
                };
                let Ok(instance) = crate::mir::Instance::new(self.g.db, crate::mir::Item::Closure(id), args) else {
                    return self
                        .g
                        .internal_error("a closure's generic arguments are not concrete in compiled code");
                };
                let instance = self.g.db.instances.intern(instance);
                let function = self.g.thunk(instance);
                let reg = self.dst_reg(dst);
                self.asm.op(fref(reg, function));
            }
            Coercion::Ref { pointee, .. } => match pointee {
                Pointee::Same => self.operand_to(a, &Loc { ty: from_ty, ..dst.clone() }),
                Pointee::ToAny => self.make_any(a, from_ty, to, dst),
                Pointee::Upcast => self.upcast(a, from_ty, to, dst),
                Pointee::ArrayToSlice => {
                    let reg = self.dst_reg(dst);
                    let address = self.operand_reg(a);
                    self.asm.op(copy(reg, address));
                    let TyKind::Ref { to: array, .. } = self.g.db.types.kind(from_ty) else {
                        unreachable!("a reference to an array")
                    };
                    let TyKind::Array(_, len) = self.g.db.types.kind(array) else {
                        unreachable!("a reference to an array")
                    };
                    let len = self
                        .g
                        .db
                        .types
                        .poly(len)
                        .as_constant()
                        .expect("array lengths are concrete") as u64;
                    self.asm.konst(reg + 1, len);
                }
                Pointee::Deref => unreachable!("the checker writes a deref as a call"),
            },
        }
    }

    /// `&T` to `&any(..)`: the address, then the type's vtable for each of
    /// the target's parts (`mir::vtable`).
    fn make_any(&mut self, a: &Operand, from_ty: TyId, to: TyId, dst: &Loc) {
        let (ty, any) = (pointee(self.g.db, from_ty), pointee(self.g.db, to));
        let address = self.operand_reg(a);
        self.set_fat_word(dst, 0, address, true);
        for (index, part) in vtable::parts(self.g.db, any).into_iter().enumerate() {
            let at = self.g.vtable(ty, part);
            let reg = self.reg();
            self.asm.ops(&daddr(reg, at));
            self.set_fat_word(dst, 1 + (index as u32), reg, false);
        }
    }

    /// `&any(..)` to `&any(..)` with fewer or other traits: the address,
    /// then each vtable the target carries, reached from the source's.
    fn upcast(&mut self, a: &Operand, from_ty: TyId, to: TyId, dst: &Loc) {
        let (from_any, to_any) = (pointee(self.g.db, from_ty), pointee(self.g.db, to));
        let fat = self.value_loc(from_ty);
        self.operand_to(a, &fat);
        let data = self.fat_word(&fat, 0);
        self.set_fat_word(dst, 0, data, true);
        for (index, route) in vtable::upcast_routes(self.g.db, from_any, to_any).iter().enumerate() {
            let reg = self.route(&fat, route);
            self.set_fat_word(dst, 1 + (index as u32), reg, false);
        }
    }

    /// Writes the register `reg` as word `index` of the reference at
    /// `dst`: the data address when `traced`, which the barrier sees, and
    /// otherwise a vtable or length.
    fn set_fat_word(&mut self, dst: &Loc, index: u32, reg: u8, traced: bool) {
        let ty = match traced {
            true => {
                let byte = self.g.db.types.prim(crate::sema::ty::Prim::U8);
                self.g.db.types.intern(TyKind::Ref { mutable: false, to: byte })
            }
            false => self.g.db.types.prim(crate::sema::ty::Prim::U64),
        };
        let word = match dst.at {
            At::Regs(first) => Loc::regs(ty, first + (index as u8)),
            At::Mem { base, offset, area } => Loc::mem(ty, base, offset + (8 * u64::from(index)), area),
            At::Zero => unreachable!("a reference has bytes"),
        };
        self.move_to(&Loc::regs(ty, reg), &word);
    }

    /// `dst = &loc`: the address, and for an unsized place the words after
    /// the address of the reference it was reached through: the length of
    /// a slice or `str`, or the vtables of an `any` (`layout::meta_words`).
    pub fn reference(&mut self, loc: &Loc, dst: u8) {
        match loc.at {
            At::Mem { base, offset, .. } => {
                if offset == 0 {
                    self.asm.op(copy(dst, base));
                } else {
                    self.add_const(dst, base, offset);
                }
            }
            At::Zero => {
                let empty = self.g.empty();
                self.asm.ops(&daddr(dst, empty));
            }
            At::Regs(_) => unreachable!("a borrowed local lives in memory"),
        }
        if let Some(meta) = loc.meta {
            let words = crate::layout::meta_words(self.g.db, loc.ty) as u8;
            for word in 0..words {
                self.asm.op(copy(dst + 1 + word, meta + word));
            }
        }
    }

    /// `&place[start..end]`.
    fn sub_slice(&mut self, place: &Place, start: &Operand, end: &Operand, dst: &Loc) {
        let loc = self.place(place);
        let reg = self.dst_reg(dst);
        let elem = match self.g.db.types.kind(loc.ty) {
            TyKind::Prim(crate::sema::ty::Prim::Str) => self.g.db.types.prim(crate::sema::ty::Prim::U8),
            _ => types::element(self.g.db, loc.ty).expect("a sliced place has elements"),
        };
        let stride = self.g.db.layout(elem).size;
        let data = self.reg();
        let mut whole = loc.clone();
        whole.meta = None;
        self.reference(&whole, data);
        let re = self.operand_reg(end);
        // A slice from the start begins where the place does and is as
        // long as its end. The length goes first: `end` may be read from
        // the destination's own first register.
        if let Operand::Const(Const::Scalar { bits: 0, .. }) = start {
            self.asm.op(copy(reg + 1, re));
            self.asm.op(copy(reg, data));
            return;
        }
        let rs = self.operand_reg(start);
        match stride {
            1 => self.add_regs(reg, data, rs),
            _ => {
                let scaled = self.reg();
                self.mul_const(scaled, rs, stride);
                self.add_regs(reg, data, scaled);
            }
        }
        self.asm.op(hex_vm::sub(reg + 1, re, rs));
    }

    fn aggregate(&mut self, ty: TyId, operands: &[Operand], dst: &Loc) {
        match self.g.db.types.kind(ty) {
            TyKind::Array(elem, _) => {
                for (index, operand) in operands.iter().enumerate() {
                    let at = self.element(dst, index as u64, elem);
                    self.operand_to(operand, &at);
                }
            }
            _ => {
                let (fields, _) = types::fields(self.g.db, ty).expect("an aggregate has fields");
                for ((index, operand), field) in operands.iter().enumerate().zip(fields) {
                    let at = self.field(dst, index, field);
                    self.operand_to(operand, &at);
                }
            }
        }
    }

    /// `[operand; count]`: the first element, then copies of it.
    fn repeat(&mut self, operand: &Operand, count: u64, dst: &Loc) {
        if count == 0 {
            return;
        }
        let TyKind::Array(elem, _) = self.g.db.types.kind(dst.ty) else { unreachable!("an array") };
        let first = self.element(dst, 0, elem);
        self.operand_to(operand, &first);
        match dst.at {
            At::Regs(_) => {
                for index in 1..count {
                    let at = self.element(dst, index, elem);
                    self.move_to(&first, &at);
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
    }

    /// The empty value of an optional.
    pub fn null(&mut self, dst: &Loc) {
        match self.g.db.layout(dst.ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => match dst.at {
                At::Regs(first) => {
                    let width = self.repr(dst.ty).width();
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
            _ => self.set_tag(dst, 0),
        }
    }

    /// Writes the tag of the union or tagged optional at `dst`.
    pub fn set_tag(&mut self, dst: &Loc, tag: u32) {
        match dst.at {
            At::Regs(first) => self.asm.konst(first, u64::from(tag)),
            At::Mem { base, offset, .. } => {
                let tag_at = self.tag_offset(dst.ty);
                let reg = self.reg();
                self.asm.konst(reg, u64::from(tag));
                let (base, off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(store32(base, off, reg));
            }
            At::Zero => {}
        }
    }

    /// Reads the tag of the union or tagged optional at `loc` into `dst`.
    pub fn read_tag(&mut self, loc: &Loc, dst: u8) {
        match loc.at {
            At::Regs(first) => self.asm.op(copy(dst, first)),
            At::Mem { base, offset, .. } => {
                let tag_at = self.tag_offset(loc.ty);
                let (base, off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(load32u(dst, base, off));
            }
            At::Zero => unreachable!("a union has bytes"),
        }
    }

    fn tag_offset(&mut self, ty: TyId) -> u64 {
        match self.g.db.layout(ty).kind.clone() {
            LayoutKind::Union(at) | LayoutKind::Optional(OptionalRepr::Tagged(at)) => at.tag,
            _ => unreachable!("a tag belongs to a union or tagged optional"),
        }
    }

    /// `dst = whether the optional at loc holds a value`.
    pub fn is_present(&mut self, loc: &Loc, dst: u8) {
        let zero = self.frame.zero;
        match self.g.db.layout(loc.ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => {
                let word = match loc.at {
                    At::Regs(first) => first,
                    At::Mem { base, offset, .. } => {
                        let reg = self.reg();
                        self.load_word(reg, base, offset);
                        reg
                    }
                    At::Zero => unreachable!("an optional reference has bytes"),
                };
                self.asm.op(ne(dst, word, zero));
            }
            _ => {
                self.read_tag(loc, dst);
                self.asm.op(ne(dst, dst, zero));
            }
        }
    }

    /// `dst = the element count of the array, slice or str at loc`.
    pub fn len(&mut self, loc: &Loc, dst: u8) {
        match self.g.db.types.kind(loc.ty) {
            TyKind::Array(_, len) => {
                let len = self
                    .g
                    .db
                    .types
                    .poly(len)
                    .as_constant()
                    .expect("array lengths are concrete") as u64;
                self.asm.konst(dst, len);
            }
            _ => {
                let meta = loc.meta.expect("an unsized place carries its length");
                self.asm.op(copy(dst, meta));
            }
        }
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

/// What the reference type `ty` points at.
fn pointee(db: &crate::db::Db, ty: TyId) -> TyId {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } | TyKind::Raw(to) => to,
        _ => unreachable!("a reference converts"),
    }
}
