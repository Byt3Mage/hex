//! Intrinsics, one function each, named by `tables::intrinsics`. Each is
//! a few instructions; `List`, `String` and `str` are written in `core`
//! over `allocn`, `@copy`, `read` and `bitcast`. An empty buffer is
//! `EMPTY_BUFFER`, which is never 0, so a reference to it is never `null`.

use hex_vm::{Opcode, and, call, copy, eq, mcopy, mulk};

use super::{
    FnGen,
    loc::{Area, At, Loc},
};
use crate::{
    codegen::{helpers::Helper, tables::intrinsics},
    mir::{Operand, Trap, tables::intrinsic_ops::same_words, types},
    sema::{
        tables::intrinsics::Intrinsic,
        ty::{TyId, TyKind},
    },
};

/// The address of a buffer of no elements: never 0, and never in the
/// heap, so it keeps nothing alive.
pub const EMPTY_BUFFER: u64 = 8;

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
    let expected = f.g.type_id(wanted);
    let expected = f.konst_reg(expected);
    let reg = f.dst_reg(dst);
    f.asm.konst(reg, 0);
    let done = f.asm.label();
    f.asm.branch(Opcode::JNE, id, expected, done);
    f.asm.op(copy(reg, object));
    f.asm.bind(done);
}

/// `@same(a, b)`: whether the references refer to the same place, as the
/// interpreter decides (`same_words`): the address,
/// and for a slice or `str` the length too.
pub fn same_place(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let ty = f.arg_ty(&args[0]);
    let words = same_words(f.g.db, ty);
    let (a, b) = (f.value_regs(&args[0]), f.value_regs(&args[1]));
    let reg = f.dst_reg(dst);
    f.asm.op(eq(reg, a, b));
    if words == 2 {
        let len = f.reg();
        f.asm.op(eq(len, a + 1, b + 1));
        f.asm.op(and(reg, reg, len));
    }
}

/// `bitcast(x)`: the operand's bytes as the result. The two types have
/// one layout, so the operand is written straight into the result's
/// storage as its own type.
pub fn same(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let ty = f.arg_ty(&args[0]);
    f.operand_to(&args[0], &Loc { ty, ..*dst });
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
// What `List`, `String` and `str` are built on

/// `allocn(n)`: a zeroed heap array of `n` elements, or `EMPTY_BUFFER` for
/// none.
pub fn allocn(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let elem = f.slice_elem(dst.ty);
    let shape = f.g.shape(elem, true);
    let n = f.operand_reg(&args[0]);
    let zero = f.frame.zero;
    f.trap_when(Opcode::JSLT, n, zero, Trap::OutOfBounds);
    let first = f.dst_reg(dst);
    f.asm.konst(first, EMPTY_BUFFER);
    f.asm.op(copy(first + 1, n));
    let done = f.asm.label();
    f.asm.branch(Opcode::JEQ, n, zero, done);
    let shape_reg = f.reg();
    f.asm.shape(shape_reg, shape);
    let array = f.call_helper(Helper::AllocArray, &[shape_reg, n]);
    // The elements follow the array's count word.
    f.add_const(first, array, 8);
    f.asm.bind(done);
}

/// `read(p)`: the value at `p`.
pub fn read(f: &mut FnGen, args: &[Operand], dst: &Loc) {
    let p = f.operand_reg(&args[0]);
    f.move_to(&Loc::mem(dst.ty, p, 0, Area::Any), dst);
}
