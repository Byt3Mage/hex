//! The runtime's own functions: the natives and syscalls `core` declares in
//! `core/runtime.hxl` (spec 12.3), which every runtime that runs Hexlang
//! provides. Each is added with the Hexlang types `core` declares it with,
//! as ABI types, so its signature tag is the one the compiler gives the
//! declaration, and under its path in `core`.
//!
//! The natives are the collector's allocation and write barrier, and a
//! float's text. The syscalls are a full collection and output; they are
//! added first, so they have the first syscodes.

use hex_vm::{
    Ctx, Trap,
    abi::{Int, Ty},
    word,
};

use crate::{
    Output,
    gc::{Gc, gc_alloc, gc_alloc_array, gc_barrier_range},
    library::Builder,
    text::{self, float_text},
    types::signature,
};

const U8: Ty<'static> = Ty::Int(Int::U8);
const U64: Ty<'static> = Ty::Int(Int::U64);
const I64: Ty<'static> = Ty::Int(Int::I64);
const VOID: Ty<'static> = Ty::Struct(&[]);
/// `&[u8]` and `&mut [u8]`: the elements' address, then their count.
const BYTES: Ty<'static> = Ty::Struct(&[Ty::Addr(&Ty::Unsized(&U8)), U64]);

const NO_PARAMS: &[Ty<'static>] = &[];
const COLLECT_TAG: u64 = signature(NO_PARAMS, &VOID);
const WRITE_PARAMS: &[Ty<'static>] = &[BYTES];
const WRITE_TAG: u64 = signature(WRITE_PARAMS, &VOID);

/// Adds the runtime's own syscalls and natives to `b`.
#[rustfmt::skip]
pub(crate) fn install<S>(b: &mut Builder<S>) {
    // `fn gc_collect()`: a full collection runs before the caller goes on.
    b.push_syscall("core::runtime::gc_collect", NO_PARAMS, &VOID, COLLECT_TAG, collect::<S>);
    // `fn write(b: &[u8])`: the bytes go to the program's output.
    b.push_syscall("core::runtime::write", WRITE_PARAMS, &VOID, WRITE_TAG, write::<S>);

    const ALLOC: &[Ty<'static>] = &[U64, U64];
    const FLOAT_TEXT: &[Ty<'static>] = &[U64, U64, I64, BYTES];
    // `fn gc_alloc(size: u64, shape: u64): u64`: the object's address, or 0 when the heap is full.
    b.push_native("core::runtime::gc_alloc", gc_alloc, ALLOC, &U64, signature(ALLOC, &U64));
    // `fn gc_alloc_array(shape: u64, count: u64): u64`: the array's address, or 0.
    b.push_native("core::runtime::gc_alloc_array", gc_alloc_array, ALLOC, &U64, signature(ALLOC, &U64));
    // `fn gc_barrier_range(start: u64, len: u64)`: the write barrier for `len` bytes from `start`.
    b.push_native("core::runtime::gc_barrier_range", gc_barrier_range, ALLOC, &VOID, signature(ALLOC, &VOID));
    // `fn float_text(bits: u64, flags: u64, precision: int, out: &mut [u8]): int`.
    b.push_native("core::runtime::float_text", float_text, FLOAT_TEXT, &I64, signature(FLOAT_TEXT, &I64));
}

/// `gc_collect()`: finishes the running cycle, then runs a complete one, so
/// every object unreachable now is freed.
fn collect<S>(_: &mut S, _: &mut Output, ctx: Ctx<'_>) -> Result<Option<u64>, Trap> {
    let registers: &[word] = ctx.regs;
    let mut gc = Gc::open(ctx.mem)?;
    gc.finish()?;
    gc.begin_cycle()?;
    gc.mark_registers(registers)?;
    gc.mark_stack()?;
    gc.finish()?;
    Ok(None)
}

/// `write(b: &[u8])`: gives the bytes `b` names to the output.
fn write<S>(_: &mut S, output: &mut Output, ctx: Ctx<'_>) -> Result<Option<u64>, Trap> {
    let &[ptr, len] = ctx.args() else { return Err(Trap::Unreachable) };
    let bytes = text::range(ptr, len)
        .and_then(|range| ctx.mem.get(range))
        .ok_or(Trap::MemoryOOB)?;
    output(bytes);
    Ok(None)
}
