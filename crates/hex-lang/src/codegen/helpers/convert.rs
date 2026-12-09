//! `int_to_f32(x)`: a 64-bit integer rounded once, to the nearest `f32`.
//!
//! An integer of at most 53 significant bits converts to `f64` exactly,
//! and from there to `f32` with one rounding. A wider one is first cut to
//! 53 bits with every dropped bit folded into the lowest kept one
//! ("round to odd"), which converts to `f64` exactly; scaling back by 2^11
//! is exact too, and the final rounding to `f32` is then the correct one,
//! because `f32` keeps fewer than 53 - 1 bits. A negative integer is
//! converted by its magnitude, and the sign put back on the `f64`.

use hex_vm::{Opcode, and, f64tof32, fmul, fneg, ineg, loadi, loadw, lshr, ne, or, ret, utof};

use crate::codegen::asm::Asm;

/// 2^53, the first integer past which `f64` loses precision.
const EXACT: u64 = 1 << 53;

/// Writes the helper and gives its register count. The integer arrives in
/// r0; the `f32` bits leave in r0.
pub fn int_to_f32(asm: &mut Asm, signed: bool) -> u8 {
    let ((wide, wide_at), (positive, positive_at)) = (asm.label(), asm.label());
    // r1: bound, r2: 0, r3: whether negative, r4..r6: scratch.
    asm.ops(&loadw(1, EXACT));
    asm.op(loadi(2, 0));
    asm.op(loadi(3, 0));
    if signed {
        // The magnitude, as an unsigned integer; `MIN` stays 2^63.
        asm.branch(Opcode::JSGE, 0, 2, positive);
        asm.op(loadi(3, 1));
        asm.op(ineg(0, 0));
    }
    asm.bind(positive_at);
    asm.branch(Opcode::JUGT, 0, 1, wide);
    asm.op(utof(0, 0));
    sign_and_round(asm);
    asm.bind(wide_at);
    asm.op(loadi(4, 11));
    asm.op(lshr(5, 0, 4));
    asm.op(loadi(4, 0x7FF));
    asm.op(and(6, 0, 4));
    asm.op(ne(6, 6, 2));
    asm.op(or(5, 5, 6));
    asm.op(utof(0, 5));
    asm.ops(&loadw(4, 2048f64.to_bits()));
    asm.op(fmul(0, 0, 4));
    sign_and_round(asm);
    7
}

/// Negates the `f64` in r0 when r3 says the integer was negative, rounds
/// it to `f32` and returns.
fn sign_and_round(asm: &mut Asm) {
    let (skip, skip_at) = asm.label();
    asm.branch(Opcode::JEQ, 3, 2, skip);
    asm.op(fneg(0, 0));
    asm.bind(skip_at);
    asm.op(f64tof32(0, 0));
    asm.op(ret());
}
