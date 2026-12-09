//! Functions the compiler writes itself, once per module and kind: the
//! allocation entry points, which collect and retry before trapping; the
//! conversion of a wide integer to `f32`; the thunk that lets a closure
//! without captures be called as a function value; and the function that
//! lets a `#[syscall]` function be one.
//!
//! Each is plain bytecode over the registers it is given, written with the
//! same assembler as compiled functions.
//!
//! - `alloc`: allocation with a retry.
//! - `convert`: integers to `f32`.

pub mod alloc;
pub mod convert;

use hex_vm::{FunctionId, copy, loadi, ret, syscall as make_syscall, tcall};

use super::{Gen, abi::Pass, asm::Asm};
use crate::mir::InstanceId;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Helper {
    /// `(size, shape) -> address`.
    Alloc,
    /// `(shape, count) -> address`.
    AllocArray,
    /// `(integer) -> f32 bits`, for a 64-bit integer.
    IntToF32 { signed: bool },
}

/// The words a helper takes and returns.
pub fn words(helper: Helper) -> (u8, u8) {
    match helper {
        Helper::Alloc | Helper::AllocArray => (2, 1),
        Helper::IntToF32 { .. } => (1, 1),
    }
}

/// Writes `helper` as function `id`.
pub fn generate(g: &mut Gen, id: FunctionId, helper: Helper) {
    let start = g.code_end();
    let mut asm = Asm::new(start);
    let nreg = match helper {
        Helper::Alloc => alloc::alloc(g, &mut asm, false),
        Helper::AllocArray => alloc::alloc(g, &mut asm, true),
        Helper::IntToF32 { signed } => convert::int_to_f32(&mut asm, signed),
    };
    g.append(asm);
    g.define(id, start, nreg);
}

/// Writes the thunk of a closure without captures: it passes a null
/// environment before the arguments it was called with, then tail-calls
/// the closure's body.
///
/// The arguments arrive in r0 on, after the result's address when there
/// is one, and the body takes the same registers with the environment
/// inserted after that address. The thunk moves each argument up by one,
/// the last first, puts the environment in the freed register and calls
/// the body from r0, so it needs no more registers than the body's window.
pub fn thunk(g: &mut Gen, id: FunctionId, closure: InstanceId) {
    let body = g.function(closure);
    // A closure whose signature passes the call window is reported, and
    // the module discarded.
    let Some(abi) = g.abi(closure) else {
        return g.placeholder(id);
    };
    let start = g.code_end();
    let mut asm = Asm::new(start);
    let hidden = u8::from(abi.ret == Pass::Address);
    // `narg` counts the environment, so the thunk's arguments end one
    // register below it.
    let incoming = abi.narg.saturating_sub(1);
    for reg in (hidden..incoming).rev() {
        asm.op(copy(reg + 1, reg));
    }
    asm.op(loadi(hidden, 0));
    asm.op(tcall(0, u32::from(body)));
    g.append(asm);
    g.define(id, start, abi.window());
}

/// Writes the function standing for the `#[syscall]` function `instance`
/// as a function value: its arguments arrive in r0 onward, where the
/// syscall reads them, and its results are written back from r0, where
/// the function returns them.
pub fn syscall(g: &mut Gen, id: FunctionId, instance: InstanceId) {
    // `Gen::function` queues this function only for an instance that
    // `syscall_of` gives an entry, which it keeps.
    let Some(index) = g.syscall_of(instance) else {
        g.internal_error("a syscall's function value has no syscall table entry");
        return g.placeholder(id);
    };
    // A signature past the call window is reported, and the module
    // discarded.
    let Some(abi) = g.abi(instance) else {
        return g.placeholder(id);
    };
    let start = g.code_end();
    let mut asm = Asm::new(start);
    asm.ops(&make_syscall(0, abi.narg, abi.nret, index));
    asm.op(ret());
    g.append(asm);
    g.define(id, start, abi.window());
}
