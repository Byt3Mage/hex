//! `alloc(size, shape)` and `alloc_array(shape, count)`: the runtime's
//! allocation, then a full collection and one retry when the heap is full,
//! then the `OutOfMemory` trap.

use hex_vm::{Opcode, call, copy, loadi, ret, syscall, throw};

use crate::{
    codegen::{Gen, asm::Asm},
    mir::Trap,
};

/// Writes the helper and gives its register count. Arguments arrive in r0
/// and r1; the address leaves in r0.
pub fn alloc(g: &mut Gen, asm: &mut Asm, array: bool) -> u8 {
    let alloc = match array {
        true => g.core_fn(g.db.lang.gc_alloc_array),
        false => g.core_fn(g.db.lang.gc_alloc),
    };
    let alloc = g.function(alloc);
    let collect = g.core_fn(g.db.lang.gc_collect);
    // `gc_collect` is declared `#[syscall]` in `core` (`lang`); were it
    // not, that is kept as an internal error, which stops the compile, and
    // entry 0 stands in.
    let collect = g.syscall_of(collect).unwrap_or_else(|| {
        g.internal_error("`gc_collect` is not a syscall");
        0
    });
    let (done, done_at) = asm.label();
    // r2..r4: the runtime call's window; r4 also holds 0 for comparisons.
    asm.op(copy(2, 0));
    asm.op(copy(3, 1));
    asm.op(call(2, u32::from(alloc)));
    asm.op(loadi(4, 0));
    asm.branch(Opcode::JNE, 2, 4, done);
    asm.ops(&syscall(5, 0, 0, collect));
    asm.op(copy(2, 0));
    asm.op(copy(3, 1));
    asm.op(call(2, u32::from(alloc)));
    asm.branch(Opcode::JNE, 2, 4, done);
    asm.op(loadi(4, i64::from(Trap::OutOfMemory.code())));
    asm.op(throw(4));
    asm.bind(done_at);
    asm.op(copy(0, 2));
    asm.op(ret());
    6
}
