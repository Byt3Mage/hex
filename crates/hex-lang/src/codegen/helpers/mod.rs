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
pub fn words(helper: Helper) -> (u32, u32) {
    match helper {
        Helper::Alloc | Helper::AllocArray => (2, 1),
        Helper::IntToF32 { .. } => (1, 1),
    }
}

/// Writes `helper` as function `id`.
pub fn generate(g: &mut Gen, id: FunctionId, helper: Helper) {
    let start = g.module.instructions.len();
    let mut asm = Asm::new(start);
    let nreg = match helper {
        Helper::Alloc => alloc::alloc(g, &mut asm, false),
        Helper::AllocArray => alloc::alloc(g, &mut asm, true),
        Helper::IntToF32 { signed } => convert::int_to_f32(&mut asm, signed),
    };
    g.module.instructions.extend(asm.finish());
    g.define(id, start, nreg);
}

/// Writes the thunk of a closure without captures: it passes a null
/// environment before the arguments it was called with, then tail-calls
/// the closure's body.
pub fn thunk(g: &mut Gen, id: FunctionId, closure: InstanceId) {
    let body = g.function(closure);
    let abi = g.abi(closure);
    let start = g.module.instructions.len();
    let mut asm = Asm::new(start);
    // Incoming: [result address?] then the arguments after the
    // environment. Outgoing window from `narg - 1`: [result address?],
    // the environment, then the same arguments.
    let incoming = (abi.narg - 1) as u8;
    let window = incoming;
    let hidden = u8::from(abi.ret == Pass::Address);
    if hidden == 1 {
        asm.op(copy(window, 0));
    }
    asm.op(loadi(window + hidden, 0));
    for reg in hidden..incoming {
        asm.op(copy(window + reg + 1, reg));
    }
    asm.op(tcall(window, u32::from(body)));
    let nreg = u32::from(window) + abi.narg.max(abi.nret);
    g.module.instructions.extend(asm.finish());
    g.define(id, start, nreg.min(255) as u8);
}

/// Writes the function standing for the `#[syscall]` function `instance`
/// as a function value: its arguments arrive in r0 onward, where the
/// syscall reads them, and its results are written back from r0, where
/// the function returns them.
pub fn syscall(g: &mut Gen, id: FunctionId, instance: InstanceId) {
    let index = g.syscall_of(instance).expect("a syscall function");
    let abi = g.abi(instance);
    let (narg, nret) = (abi.narg.min(255) as u8, abi.nret.min(255) as u8);
    let start = g.module.instructions.len();
    let mut asm = Asm::new(start);
    asm.ops(&make_syscall(0, narg, nret, index));
    asm.op(ret());
    g.module.instructions.extend(asm.finish());
    g.define(id, start, narg.max(nret));
}
