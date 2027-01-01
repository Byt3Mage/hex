//! What a C compiler calls on its own, on each target (spec 14.3.2). `core::routines` has a
//! function for each, and those that are named here are compiled into a program.
//!
//! # How to add one
//!
//! When the linker misses a function that the program does not name, write it in
//! `core::routines`, with the signature that C gives it, and name it here for the targets that
//! call it.

use crate::target::{Arch, Target};

const MEMORY: &[&str] = &["memcpy", "memmove", "memset", "memcmp"];

const BITS: &[&str] = &["__popcountdi2", "__clzdi2", "__ctzdi2", "__bswapdi2"];
const BITS_32: &[&str] = &["__popcountsi2", "__clzsi2", "__ctzsi2", "__bswapsi2"];
const SHIFTS: &[&str] = &["__ashldi3", "__lshrdi3", "__ashrdi3"];

const F64: &[&str] = &["floor", "ceil", "trunc", "round", "fmod", "fma", "fmaf"];
/// A processor that has `f32` alone has an instruction for `fmaf`, which is made of `f64` here.
const F32: &[&str] = &["floorf", "ceilf", "truncf", "roundf", "fmodf"];

/// A 32-bit processor divides only 32 bits, and makes a float only of those.
const ARM: &[&str] = &["__aeabi_uldivmod", "__aeabi_ldivmod"];
const ARM_F64: &[&str] = &["__aeabi_ul2d", "__aeabi_l2d", "__aeabi_d2ulz", "__aeabi_d2lz"];
const ARM_F32: &[&str] = &["__aeabi_ul2f", "__aeabi_l2f", "__aeabi_f2ulz", "__aeabi_f2lz"];
const RISCV: &[&str] = &[
    "__udivdi3",
    "__umoddi3",
    "__divdi3",
    "__moddi3",
    "__ucmpdi2",
    "__cmpdi2",
];
const RISCV_F64: &[&str] = &["__floatundidf", "__floatdidf", "__fixunsdfdi", "__fixdfdi"];
const RISCV_F32: &[&str] = &["__floatundisf", "__floatdisf", "__fixunssfdi", "__fixsfdi"];

/// The names of those that may be called in a program for `target`
pub fn called(target: Target) -> Vec<&'static str> {
    let own: [&[&str]; 3] = match target.arch {
        Arch::X86_64 | Arch::Aarch64 | Arch::Riscv64 | Arch::Spirv => [&[]; 3],
        Arch::Arm => [ARM, ARM_F32, ARM_F64],
        Arch::Riscv32 => [RISCV, RISCV_F32, RISCV_F64],
    };
    let [whole, f32, f64] = own;
    let mut called = [MEMORY, BITS, whole].concat();
    if !whole.is_empty() {
        called.extend([BITS_32, SHIFTS].concat());
    }
    if target.has_float(4) {
        called.extend([F32, f32].concat());
    }
    if target.has_float(8) {
        called.extend([F64, f64].concat());
    }
    called
}
