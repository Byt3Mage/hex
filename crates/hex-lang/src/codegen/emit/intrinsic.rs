//! Intrinsics, one function each, named by `tables::intrinsics`. Each is
//! a few instructions; `vec`, `string` and `str` are written in `core`
//! over `allocn`, `@copy` and `read`. A `vec` is `{ buf, cap, len }`: its
//! buffer's address and length, then the number of elements in use. An
//! empty buffer is `EMPTY_BUFFER`, which is never 0, so a reference to it
//! is never `null`.

use hex_vm::{Opcode, call, copy, eq, mcopy, mulk, or, sub, ule, ult};

use super::{
    FnGen,
    loc::{Area, At, Loc},
};
use crate::{
    codegen::{RuntimeFn, helpers::Helper, tables::intrinsics},
    mir::{Operand, Trap, types},
    sema::{
        tables::intrinsics::Intrinsic,
        ty::{TyId, TyKind},
    },
};

/// The address of a buffer of no elements: never 0, and never in the
/// heap, so it keeps nothing alive.
pub const EMPTY_BUFFER: u64 = 8;

/// Where a `vec`'s words are: the buffer's address, its length (the
/// capacity), and the number of elements in use.
const VEC_CAP: u64 = 8;
const VEC_LEN: u64 = 16;

impl FnGen<'_, '_> {
    pub fn intrinsic(&mut self, which: Intrinsic, args: &[Operand], dst: &Loc) {
        let emit = intrinsics::emit(which).expect("MIR keeps only intrinsics the back end writes");
        emit(self, args, dst);
    }

    fn arg_ty(&mut self, arg: &Operand) -> TyId {
        types::operand_ty(self.g.db, &self.body, arg).expect("lowered operands are valid")
    }

    /// The element type of the slice a reference of type `ty` refers to.
    fn slice_elem(&mut self, ty: TyId) -> TyId {
        match self.g.db.types.kind(ty) {
            TyKind::Ref { to, .. } => match self.g.db.types.kind(to) {
                TyKind::Slice(elem) => elem,
                _ => unreachable!("a reference to a slice"),
            },
            _ => unreachable!("a reference to a slice"),
        }
    }

    /// Calls `helper` with the values of `args` and gives the register
    /// its result is in.
    fn call_helper(&mut self, helper: Helper, args: &[u8]) -> u8 {
        let function = self.g.helper(helper);
        let (narg, nret) = crate::codegen::helpers::words(helper);
        let size = narg.max(nret);
        let window = self.regs(size);
        for (index, &arg) in args.iter().enumerate() {
            self.asm.op(copy(window + (index as u8), arg));
        }
        self.asm.op(call(window, u32::from(function)));
        self.reach(window, size);
        window
    }

    /// A register holding the constant `value`.
    fn konst_reg(&mut self, value: u64) -> u8 {
        let reg = self.reg();
        self.asm.konst(reg, value);
        reg
    }

    /// Traps with `trap` when `op` holds between `a` and `b`.
    fn trap_when(&mut self, op: Opcode, a: u8, b: u8, trap: Trap) {
        let target = self.trap_label(trap);
        self.asm.branch(op, a, b, target);
    }

    /// Whether a value of `elem` holds heap addresses, so moving elements
    /// within a heap buffer needs the barrier.
    fn traced(&mut self, elem: TyId) -> bool {
        self.repr(elem).traced()
    }

    /// The registers of a value computed into fresh scratch registers.
    fn value_regs(&mut self, arg: &Operand) -> u8 {
        let ty = self.arg_ty(arg);
        let loc = self.value_loc(ty);
        self.operand_to(arg, &loc);
        match loc.at {
            At::Regs(first) => first,
            _ => unreachable!("a small value is held in registers"),
        }
    }
}

// -------------------------------------------------------------------------
// Builtins

pub fn alloc(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let ty = f.arg_ty(&args[0]);
    let ptr = f.dst_reg(dst);
    f.alloc_object(ty, ptr);
    f.operand_to(&args[0], &Loc::mem(ty, ptr, 0, Area::Fresh));
}

pub fn replace(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let ty = f.arg_ty(&args[1]);
    let p = f.operand_reg(&args[0]);
    let old = Loc::mem(ty, p, 0, Area::Any);
    f.move_to(&old, dst);
    f.operand_to(&args[1], &old);
}

pub fn swap(f: &mut FnGen, args: &[Operand], _: &Loc) {
    let arg = f.arg_ty(&args[0]);
    let TyKind::Ref { to: ty, .. } = f.g.db.types.kind(arg) else {
        unreachable!("swapped by reference")
    };
    let (a, b) = (f.operand_reg(&args[0]), f.operand_reg(&args[1]));
    let (at_a, at_b) = (Loc::mem(ty, a, 0, Area::Any), Loc::mem(ty, b, 0, Area::Any));
    let tmp = f.value_loc(ty);
    f.move_to(&at_a, &tmp);
    f.move_to(&at_b, &at_a);
    f.move_to(&tmp, &at_b);
}

pub fn any_type_info(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    // The bare `any` carries one vtable, and every vtable starts with the
    // header.
    let object = f.value_regs(&args[0]);
    let reg = f.dst_reg(dst);
    f.load_word(reg, object + 1, crate::mir::vtable::INFO_OFFSET);
}

/// `any_ref<T>(x)` and `any_mut<T>(x)`: the data address when the type id
/// in `x`'s vtable is `T`'s, and `null` (0) otherwise. `T` is the type the
/// result refers to.
pub fn any_cast(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let wanted = match f.g.db.types.kind(dst.ty) {
        TyKind::Optional(inner) => match f.g.db.types.kind(inner) {
            TyKind::Ref { to, .. } => to,
            _ => unreachable!("a cast gives an optional reference"),
        },
        _ => unreachable!("a cast gives an optional reference"),
    };
    let object = f.value_regs(&args[0]);
    let id = f.reg();
    f.load_word(id, object + 1, 0);
    let expected = crate::codegen::hash::type_id(f.g.db, wanted);
    let expected = f.konst_reg(expected);
    let reg = f.dst_reg(dst);
    f.asm.konst(reg, 0);
    let done = f.asm.label();
    f.asm.branch(Opcode::JNE, id, expected, done);
    f.asm.op(copy(reg, object));
    f.asm.bind(done);
}

/// A conversion that keeps the bits: the operand as the result.
pub fn same(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let ty = f.arg_ty(&args[0]);
    let loc = f.value_loc(ty);
    f.operand_to(&args[0], &loc);
    if let (At::Regs(from), At::Regs(to)) = (loc.at, dst.at) {
        let width = f.repr(dst.ty).width();
        f.copy_regs(to, from, width);
    }
}

pub fn char_from_u32(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    // A scalar value is below the surrogates, or past them up to U+10FFFF.
    let c = f.operand_reg(&args[0]);
    let (below, past) = (f.reg(), f.reg());
    let surrogates = f.konst_reg(0xD800);
    f.asm.op(ult(below, c, surrogates));
    let after = f.konst_reg(0xE000);
    f.asm.op(sub(past, c, after));
    let span = f.konst_reg(0x10FFFF - 0xE000);
    f.asm.op(ule(past, past, span));
    let value = f.regs(2);
    f.asm.op(or(value, below, past));
    f.asm.op(copy(value + 1, c));
    f.move_to(&Loc::regs(dst.ty, value), dst);
}

/// `write(b)`: the bytes, to the runtime's output.
pub fn write(f: &mut FnGen, args: &[Operand], _: &Loc) {
    let bytes = f.value_regs(&args[0]);
    let function = f.g.runtime(RuntimeFn::Write);
    let window = f.regs(2);
    f.asm.op(copy(window, bytes));
    f.asm.op(copy(window + 1, bytes + 1));
    f.asm.op(call(window, u32::from(function)));
    f.reach(window, 2);
}

/// `float_text(bits, flags, precision, out)`: the float's text written into
/// `out` by the runtime, and its whole length.
pub fn float_text(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let (bits, flags, precision) = (
        f.operand_reg(&args[0]),
        f.operand_reg(&args[1]),
        f.operand_reg(&args[2]),
    );
    let out = f.value_regs(&args[3]);
    let function = f.g.runtime(RuntimeFn::FloatText);
    let window = f.regs(5);
    f.asm.op(copy(window, bits));
    f.asm.op(copy(window + 1, flags));
    f.asm.op(copy(window + 2, precision));
    f.asm.op(copy(window + 3, out));
    f.asm.op(copy(window + 4, out + 1));
    f.asm.op(call(window, u32::from(function)));
    f.reach(window, 5);
    f.move_to(&Loc::regs(dst.ty, window), dst);
}

/// `@copy(dst, src)`: the bytes of every element, as one move that may
/// overlap, after the barrier when the elements hold heap addresses.
pub fn copy_elements(f: &mut FnGen, args: &[Operand], _: &Loc) {
    let elem = {
        let ty = f.arg_ty(&args[0]);
        f.slice_elem(ty)
    };
    let stride = f.g.db.layout(elem).size;
    let dst = f.value_regs(&args[0]);
    let src = f.value_regs(&args[1]);
    f.trap_when(Opcode::JNE, dst + 1, src + 1, Trap::OutOfBounds);
    let bytes = f.reg();
    f.asm.ops(&mulk(bytes, dst + 1, stride));
    if f.traced(elem) {
        f.barrier_dynamic(dst, bytes);
    }
    f.asm.op(mcopy(dst, src, bytes));
}

// -------------------------------------------------------------------------
// What `vec`, `string` and `str` are built on

/// `allocn(n)`: a zeroed heap array of `n` elements, or `EMPTY_BUFFER` for
/// none.
pub fn allocn(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let elem = f.slice_elem(dst.ty);
    let shape = f.g.shapes.array_of(f.g.db, elem);
    let n = f.operand_reg(&args[0]);
    let zero = f.frame.zero;
    f.trap_when(Opcode::JSLT, n, zero, Trap::OutOfBounds);
    let first = f.dst_reg(dst);
    f.asm.konst(first, EMPTY_BUFFER);
    f.asm.op(copy(first + 1, n));
    let done = f.asm.label();
    f.asm.branch(Opcode::JEQ, n, zero, done);
    let shape = f.konst_reg(u64::from(shape.0));
    let array = f.call_helper(Helper::AllocArray, &[shape, n]);
    // The elements follow the array's count word.
    f.add_const(first, array, 8);
    f.asm.bind(done);
}

/// `read(p)`: the value at `p`.
pub fn read(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let p = f.operand_reg(&args[0]);
    f.move_to(&Loc::mem(dst.ty, p, 0, Area::Any), dst);
}

pub fn vec_len(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let v = f.operand_reg(&args[0]);
    let reg = f.dst_reg(dst);
    f.load_word(reg, v, VEC_LEN);
}

pub fn vec_capacity(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let v = f.operand_reg(&args[0]);
    let reg = f.dst_reg(dst);
    f.load_word(reg, v, VEC_CAP);
}

pub fn vec_is_empty(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let v = f.operand_reg(&args[0]);
    let len = f.reg();
    f.load_word(len, v, VEC_LEN);
    let reg = f.dst_reg(dst);
    let zero = f.frame.zero;
    f.asm.op(eq(reg, len, zero));
}
