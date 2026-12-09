//! The runtime's own functions: the natives and syscalls `core` declares in
//! `core/runtime.hxl` (spec 12.3), which every runtime that runs Hexlang
//! provides, each under its path in `core`.
//!
//! The natives are the collector's allocation and write barrier, and a
//! float's text. The syscalls are a full collection and output; they are
//! added first, so they have the first syscodes. Each is an ordinary
//! handler, made into glue as a library's are, so its signature tag comes
//! from its Rust types as theirs does.

use crate::{
    State,
    library::{Builder, Context, Memory, Outcome},
    native_fn, syscall_fn,
    text::float,
    types::{Slice, SliceMut},
};

pub(crate) fn install<S: State>(b: &mut Builder<S>) {
    b.push_syscall_glue("core::runtime::gc_collect", syscall_fn!(gc_collect::<S>));
    b.push_syscall_glue("core::runtime::write", syscall_fn!(write::<S>));
    b.push_native_glue("core::runtime::gc_alloc", native_fn!(gc_alloc));
    b.push_native_glue("core::runtime::gc_alloc_array", native_fn!(gc_alloc_array));
    b.push_native_glue("core::runtime::gc_barrier_range", native_fn!(gc_barrier_range));
    b.push_native_glue("core::runtime::float_text", native_fn!(float_text));
}

/// `fn gc_collect()`: a full collection runs before the caller goes on.
fn gc_collect<S: State>(cx: &mut Context<S>) -> Outcome<(), S::Suspend> {
    cx.collect().into()
}

/// `fn write(b: &[u8])`: the bytes go to the program's output.
fn write<S: State>(cx: &mut Context<S>, bytes: Slice<u8>) -> Outcome<(), S::Suspend> {
    let Context { state, memory } = cx;
    let bytes = crate::hex_try!(memory.bytes(bytes));
    state.write(bytes);
    Outcome::Continue(())
}

/// `fn gc_alloc(size: u64, shape: u64): u64`: the object's address, or 0 when the heap is
/// full.
pub(crate) fn gc_alloc(memory: &mut Memory, size: u64, shape: u64) -> Outcome<u64> {
    memory.gc().and_then(|mut gc| gc.alloc(size, shape)).into()
}

/// `fn gc_alloc_array(shape: u64, count: u64): u64`: the array's address, or 0.
fn gc_alloc_array(memory: &mut Memory, shape: u64, count: u64) -> Outcome<u64> {
    memory.gc().and_then(|mut gc| gc.alloc_array(shape, count)).into()
}

/// `fn gc_barrier_range(start: u64, len: u64)`: the write barrier for `len` bytes from
/// `start`.
fn gc_barrier_range(memory: &mut Memory, start: u64, len: u64) -> Outcome<()> {
    memory.gc().and_then(|mut gc| gc.barrier_range(start, len)).into()
}

/// `fn float_text(bits: u64, flags: u64, precision: int, out: &mut [u8]): int`: the float's
/// text (`text::float`), as much as fits in `out`, and its whole length.
fn float_text(memory: &mut Memory, bits: u64, flags: u64, precision: i64, out: SliceMut<u8>) -> Outcome<i64> {
    let out = crate::hex_try!(memory.bytes_mut(out));
    // A length past `int` is one no buffer holds, so the caller's
    // allocation of it fails as `int::MAX`'s does.
    Outcome::Continue(i64::try_from(float(bits, flags, precision, out)).unwrap_or(i64::MAX))
}
