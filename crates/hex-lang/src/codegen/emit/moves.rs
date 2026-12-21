//! Moving a value from one location to another: between registers, from
//! memory into registers and back one scalar at a time, or between two
//! places in memory with `MCOPY`.
//!
//! A union in registers holds only its active variant's payload, laid out
//! by that variant, so moving one to or from memory switches on the tag.
//!
//! A store into memory that may be a heap object, of a value that may hold
//! heap addresses, is preceded by the write barrier: while the collector
//! marks (the word at `ADDR_MARKING` is nonzero), `gc_barrier_range`
//! shades the words about to be overwritten.

use std::rc::Rc;

use hex_vm::{
    Opcode, copy, load, load8s, load8u, load16s, load16u, load32s, load32u, mcopy, store, store8, store16, store32,
};

use super::{
    ADDR_MARKING, Emit, FnGen, Malformed,
    loc::{Area, At, Loc},
};
use crate::{
    codegen::{
        asm::{Label, Pending},
        repr::{Form, Repr},
    },
    layout::Scalar,
};

/// What moving a value held in memory into or out of registers is: `Loc`
/// puts a value in registers only when its form is `Form::Regs`
/// (`FnGen::value_loc`, a local's `Slot::Regs`, a call's `Pass::Regs` and
/// the parts of those).
const IN_MEMORY: Malformed = Malformed("a value held in memory is moved through registers");

impl FnGen<'_, '_> {
    /// Moves the value at `from` to `to`; both have the same type.
    pub fn move_to(&mut self, from: &Loc, to: &Loc) -> Emit {
        let form = self.form(to.ty);
        match (from.at, to.at) {
            (At::Zero, _) | (_, At::Zero) => {}
            (At::Regs(src), At::Regs(dst)) => self.copy_regs(dst, src, form.width()),
            (At::Mem { base, offset, .. }, At::Regs(dst)) => {
                let Form::Regs(repr) = form else { return Err(IN_MEMORY) };
                self.load_repr(&repr, dst, base, offset);
            }
            (At::Regs(src), At::Mem { base, offset, area }) => {
                let Form::Regs(repr) = &form else { return Err(IN_MEMORY) };
                self.barrier(&form, area, base, offset, to.ty);
                self.store_repr(repr, src, base, offset);
            }
            (At::Mem { base: src, offset: src_at, .. }, At::Mem { base, offset, area }) => {
                self.barrier(&form, area, base, offset, to.ty);
                let size = self.g.db.layout(to.ty).size;
                let dst = self.address(base, offset);
                let src = self.address(src, src_at);
                let len = self.reg();
                self.asm.konst(len, size);
                self.asm.op(mcopy(dst, src, len));
            }
        }
        Ok(())
    }

    /// Copies `width` registers from `src` to `dst`, in the order that
    /// keeps overlapping runs intact.
    pub fn copy_regs(&mut self, dst: u8, src: u8, width: u8) {
        if dst == src {
            return;
        }
        let order: Vec<u8> = match dst < src {
            true => (0..width).collect(),
            false => (0..width).rev().collect(),
        };
        for i in order {
            self.asm.op(copy(dst + i, src + i));
        }
    }

    /// Loads a value laid out by `repr` from `base + offset` into registers
    /// from `dst`.
    pub fn load_repr(&mut self, repr: &Rc<Repr>, dst: u8, base: u8, offset: u64) {
        // A representation nests as deep as its type.
        crate::stack::deep(|| self.load_repr_parts(repr, dst, base, offset))
    }

    fn load_repr_parts(&mut self, repr: &Rc<Repr>, dst: u8, base: u8, offset: u64) {
        match repr.as_ref() {
            Repr::Zero => {}
            Repr::Scalar { scalar, .. } => self.load_scalar(*scalar, dst, base, offset),
            Repr::Parts { parts, .. } => {
                for part in parts.iter() {
                    self.load_repr(&part.repr, dst + part.reg, base, offset + part.offset);
                }
            }
            Repr::Union { tag_at, payload_at, variants, .. } => {
                let (tag_base, tag_off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(load32u(dst, tag_base, tag_off));
                self.switch_variants(dst, variants, |f, variant| {
                    f.load_repr(variant, dst + 1, base, offset + payload_at)
                });
            }
        }
    }

    /// Stores a value laid out by `repr` from registers at `src` to
    /// `base + offset`.
    pub fn store_repr(&mut self, repr: &Rc<Repr>, src: u8, base: u8, offset: u64) {
        // A representation nests as deep as its type.
        crate::stack::deep(|| self.store_repr_parts(repr, src, base, offset))
    }

    fn store_repr_parts(&mut self, repr: &Rc<Repr>, src: u8, base: u8, offset: u64) {
        match repr.as_ref() {
            Repr::Zero => {}
            Repr::Scalar { scalar, .. } => self.store_scalar(*scalar, src, base, offset),
            Repr::Parts { parts, .. } => {
                for part in parts.iter() {
                    self.store_repr(&part.repr, src + part.reg, base, offset + part.offset);
                }
            }
            Repr::Union { tag_at, payload_at, variants, .. } => {
                let (tag_base, tag_off) = self.reach_offset(base, offset + tag_at);
                self.asm.op(store32(tag_base, tag_off, src));
                self.switch_variants(src, variants, |f, variant| {
                    f.store_repr(variant, src + 1, base, offset + payload_at)
                });
            }
        }
    }

    /// Runs `each` for the variant whose index register `tag` holds,
    /// skipping variants with no payload.
    fn switch_variants(&mut self, tag: u8, variants: &[Rc<Repr>], mut each: impl FnMut(&mut Self, &Rc<Repr>)) {
        if variants.iter().all(|variant| variant.width() == 0) {
            return;
        }
        let (end, end_at) = self.asm.label();
        // A variant with a payload gets its own label; one without goes to
        // the end.
        let arms: Vec<Option<(Label, Pending)>> = variants
            .iter()
            .map(|variant| (variant.width() > 0).then(|| self.asm.label()))
            .collect();
        let cases: Vec<Label> = arms
            .iter()
            .map(|arm| arm.as_ref().map_or(end, |(label, _)| *label))
            .collect();
        self.jump_table(tag, end, &cases);
        for (variant, arm) in variants.iter().zip(arms) {
            let Some((_, at)) = arm else { continue };
            self.asm.bind(at);
            let mark = self.mark();
            each(self, variant);
            self.release(mark.0, mark.1);
            self.asm.jmp(end);
        }
        self.asm.bind(end_at);
    }

    pub fn load_scalar(&mut self, scalar: Scalar, dst: u8, base: u8, offset: u64) {
        let (base, off) = self.reach_offset(base, offset);
        let op = match scalar {
            Scalar::Int { bytes: 1, signed: true } => load8s(dst, base, off),
            Scalar::Int { bytes: 1, signed: false } | Scalar::Bool => load8u(dst, base, off),
            Scalar::Int { bytes: 2, signed: true } => load16s(dst, base, off),
            Scalar::Int { bytes: 2, signed: false } => load16u(dst, base, off),
            Scalar::Int { bytes: 4, signed: true } => load32s(dst, base, off),
            Scalar::Int { bytes: 4, signed: false } | Scalar::Float { bytes: 4 } | Scalar::Char => {
                load32u(dst, base, off)
            }
            _ => load(dst, base, off),
        };
        self.asm.op(op);
    }

    pub fn store_scalar(&mut self, scalar: Scalar, src: u8, base: u8, offset: u64) {
        let (base, off) = self.reach_offset(base, offset);
        let op = match scalar_bytes(scalar) {
            1 => store8(base, off, src),
            2 => store16(base, off, src),
            4 => store32(base, off, src),
            _ => store(base, off, src),
        };
        self.asm.op(op);
    }

    /// The write barrier before storing a value of type `ty` held as
    /// `form` at `base + offset`, when the memory may be the heap and the
    /// value may hold heap addresses.
    pub fn barrier(&mut self, form: &Form, area: Area, base: u8, offset: u64, ty: crate::sema::ty::TyId) {
        if (area != Area::Any) || !form.traced() {
            return;
        }
        let size = self.g.db.layout(ty).size;
        self.barrier_range(base, offset, size);
    }

    /// The write barrier before overwriting `size` bytes at `base + offset`.
    pub fn barrier_range(&mut self, base: u8, offset: u64, size: u64) {
        let zero = self.frame.zero;
        let marking = self.reg();
        self.asm.op(load(marking, zero, ADDR_MARKING));
        let (skip, skip_at) = self.asm.label();
        self.asm.branch(Opcode::JEQ, marking, zero, skip);
        let barrier = self.g.core_fn(self.g.db.lang.gc_barrier_range);
        let barrier = self.g.function(barrier);
        let window = self.regs(2);
        if offset == 0 {
            self.asm.op(copy(window, base));
        } else {
            self.add_const(window, base, offset);
        }
        self.asm.konst(window + 1, size);
        self.asm.op(hex_vm::call(window, u32::from(barrier)));
        self.reach(window, 2);
        self.asm.bind(skip_at);
    }

    /// The write barrier before overwriting `len` bytes, a count held in a
    /// register, at the address `start` holds.
    pub fn barrier_dynamic(&mut self, start: u8, len: u8) {
        let zero = self.frame.zero;
        let marking = self.reg();
        self.asm.op(load(marking, zero, ADDR_MARKING));
        let (skip, skip_at) = self.asm.label();
        self.asm.branch(Opcode::JEQ, marking, zero, skip);
        let barrier = self.g.core_fn(self.g.db.lang.gc_barrier_range);
        let barrier = self.g.function(barrier);
        let window = self.regs(2);
        self.asm.op(copy(window, start));
        self.asm.op(copy(window + 1, len));
        self.asm.op(hex_vm::call(window, u32::from(barrier)));
        self.reach(window, 2);
        self.asm.bind(skip_at);
    }
}

/// The bytes a scalar takes in memory.
pub fn scalar_bytes(scalar: Scalar) -> u8 {
    match scalar {
        Scalar::Int { bytes, .. } | Scalar::Float { bytes } => bytes,
        Scalar::Bool => 1,
        Scalar::Char => 4,
        Scalar::Address | Scalar::Function | Scalar::Type | Scalar::Module => 8,
    }
}
