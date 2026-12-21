//! Intrinsics, one function each, named by `tables::intrinsics`. Each is
//! a few instructions; `List`, `String` and `str` are written in `core`
//! over `allocn`, `@copy`, `read` and `bitcast`. An empty buffer is
//! `EMPTY_BUFFER`, which is never 0, so a reference to it is never `null`.

use hex_vm::{Opcode, and, call, copy, eq, mcopy, mulk};

use super::{
    Emit, FnGen, Malformed,
    loc::{Area, At, Loc},
};
use crate::{
    codegen::{helpers::Helper, tables::intrinsics},
    mir::{Operand, Trap, tables::intrinsic_ops::same_words},
    sema::{tables::intrinsics::Intrinsic, ty::TyId},
};

/// The address of a buffer of no elements: never 0, and never in the
/// heap, so it keeps nothing alive.
pub const EMPTY_BUFFER: u64 = 8;

/// Argument `index` of an intrinsic call: `mir::verify` checks that each
/// intrinsic is given the arguments it takes.
fn arg(args: &[Operand], index: usize) -> Emit<&Operand> {
    args.get(index)
        .ok_or(Malformed("an intrinsic is given fewer arguments than it takes"))
}

impl FnGen<'_, '_> {
    /// Writes a call of `which`. `mir::verify` keeps only intrinsics that
    /// run (`IntrinsicOp::Runtime`), each of which `tables::intrinsics`
    /// writes.
    pub fn intrinsic(&mut self, which: Intrinsic, args: &[Operand], dst: &Loc) -> Emit {
        let write = intrinsics::emit(which).ok_or(Malformed("an intrinsic left to run has no code"))?;
        write(self, args, dst)
    }

    fn arg_ty(&mut self, args: &[Operand], index: usize) -> Emit<TyId> {
        let arg = arg(args, index)?;
        self.operand_ty(arg)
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
        self.form(elem).traced()
    }

    /// The registers of argument `index`, computed into fresh scratch
    /// registers. The intrinsics take references here, held in registers
    /// (`mir::verify` checks their argument types).
    fn value_regs(&mut self, args: &[Operand], index: usize) -> Emit<u8> {
        let ty = self.arg_ty(args, index)?;
        let loc = self.value_loc(ty);
        self.operand_to(arg(args, index)?, &loc)?;
        match loc.at {
            At::Regs(first) => Ok(first),
            _ => Err(Malformed("an intrinsic's reference is not held in registers")),
        }
    }
}

// -------------------------------------------------------------------------
// Builtins

pub fn alloc(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let ty = f.arg_ty(args, 0)?;
    let ptr = f.dst_reg(dst)?;
    f.alloc_object(ty, ptr);
    f.operand_to(arg(args, 0)?, &Loc::mem(ty, ptr, 0, Area::Fresh))
}

/// `x.typeid()` on an `&any`: the type id in the first word of its vtable's
/// header. The bare `any` carries one vtable, and every vtable starts with
/// the header.
pub fn any_typeid(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let object = f.value_regs(args, 0)?;
    let reg = f.dst_reg(dst)?;
    f.load_word(reg, object + 1, 0);
    Ok(())
}

/// `any_ref<T>(x)` and `any_mut<T>(x)`: the data address when the type id
/// in `x`'s vtable is `T`'s, and `null` (0) otherwise. `T` is the type the
/// result refers to.
pub fn any_cast(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let wanted = f.optional_ref(dst.ty)?;
    let object = f.value_regs(args, 0)?;
    let id = f.reg();
    f.load_word(id, object + 1, 0);
    let expected = f.g.type_id(wanted);
    let expected = f.konst_reg(expected);
    let reg = f.dst_reg(dst)?;
    f.asm.konst(reg, 0);
    let (done, done_at) = f.asm.label();
    f.asm.branch(Opcode::JNE, id, expected, done);
    f.asm.op(copy(reg, object));
    f.asm.bind(done_at);
    Ok(())
}

/// `@same(a, b)`: whether the references refer to the same place, as the
/// interpreter decides (`same_words`): the address,
/// and for a slice or `str` the length too.
pub fn same_place(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let ty = f.arg_ty(args, 0)?;
    // The verifier checked that `@same` takes references.
    let words = same_words(f.g.db, ty).ok_or(Malformed("`@same` is given something other than a reference"))?;
    let (a, b) = (f.value_regs(args, 0)?, f.value_regs(args, 1)?);
    let reg = f.dst_reg(dst)?;
    f.asm.op(eq(reg, a, b));
    if words == 2 {
        let len = f.reg();
        f.asm.op(eq(len, a + 1, b + 1));
        f.asm.op(and(reg, reg, len));
    }
    Ok(())
}

/// `bitcast(x)`: the operand's bytes as the result. The two types have
/// one layout (`mir::bitcast::same_layout`): the same scalars, in the same
/// order, at the same offsets. So the operand is written straight into the
/// result's storage as its own type. In memory that is the whole cast; in
/// registers each scalar is then put in its new type's form, since a
/// register holds an `i32` sign-extended and a `u32` zero-extended though
/// their bytes are the same.
pub fn same(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let ty = f.arg_ty(args, 0)?;
    f.operand_to(arg(args, 0)?, &Loc { ty, ..*dst })?;
    if let At::Regs(first) = dst.at {
        let repr = f.regs_repr(dst.ty, "a value held in memory is built in registers")?;
        f.normalize_repr(&repr, first);
    }
    Ok(())
}

/// `@copy(dst, src)`: the bytes of every element, as one move that may
/// overlap, after the barrier when the elements hold heap addresses.
pub fn copy_elements(f: &mut FnGen, args: &[Operand], _: &Loc) -> Emit {
    let elem = {
        let ty = f.arg_ty(args, 0)?;
        f.slice_elem(ty)?
    };
    let stride = f.g.db.layout(elem).size;
    let dst = f.value_regs(args, 0)?;
    let src = f.value_regs(args, 1)?;
    f.trap_when(Opcode::JNE, dst + 1, src + 1, Trap::OutOfBounds);
    let bytes = f.reg();
    f.asm.ops(&mulk(bytes, dst + 1, stride));
    if f.traced(elem) {
        f.barrier_dynamic(dst, bytes);
    }
    f.asm.op(mcopy(dst, src, bytes));
    Ok(())
}

// -------------------------------------------------------------------------
// What `List`, `String` and `str` are built on

/// `allocn(n)`: a zeroed heap array of `n` elements, or `EMPTY_BUFFER` for
/// none.
pub fn allocn(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let elem = f.slice_elem(dst.ty)?;
    let shape = f.g.shape(elem, true);
    let n = f.operand_reg(arg(args, 0)?)?;
    let zero = f.frame.zero;
    f.trap_when(Opcode::JSLT, n, zero, Trap::OutOfBounds);
    let first = f.dst_reg(dst)?;
    f.asm.konst(first, EMPTY_BUFFER);
    f.asm.op(copy(first + 1, n));
    let (done, done_at) = f.asm.label();
    f.asm.branch(Opcode::JEQ, n, zero, done);
    let shape_reg = f.reg();
    f.asm.shape(shape_reg, shape);
    let array = f.call_helper(Helper::AllocArray, &[shape_reg, n]);
    // The elements follow the array's count word.
    f.add_const(first, array, 8);
    f.asm.bind(done_at);
    Ok(())
}

/// `read(p)`: the value at `p`.
pub fn read(f: &mut FnGen, args: &[Operand], dst: &Loc) -> Emit {
    let p = f.operand_reg(arg(args, 0)?)?;
    f.move_to(&Loc::mem(dst.ty, p, 0, Area::Any), dst)
}

/// `@reify(info)` takes a description, which exists only at compile time,
/// so a function that calls it runs only then (spec 5.6.5) and none
/// reaches code generation.
pub fn reify(_: &mut FnGen, _: &[Operand], _: &Loc) -> Emit {
    Err(Malformed("`@reify` reaches run-time code"))
}
