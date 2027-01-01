//! What the C compiler is told: for each file, for the whole program, and for one function.

use std::collections::BTreeSet;

use crate::target::{Arch, Features, Os, Target};

/// For any target.
///
/// There is no library of C (spec 14.3), so nothing may be left to one: no check of the stack
/// by a function of it, and no loop that becomes a call of one of its functions. Those that C
/// calls anyway are in `Written::routines`. A large frame touches each page of the stack in
/// turn, so that none is beyond the one that ends the program.
const ANY: &[&str] = &[
    "-std=gnu11",
    "-fno-strict-aliasing",
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fno-stack-protector",
    "-fstack-clash-protection",
    "-fno-builtin-bcmp",
    "-fno-builtin-strlen",
    "-fno-builtin-wcslen",
    "-fno-builtin-rawmemchr",
    "-w",
];

/// What `Written::routines` needs beside `flags`. It is always optimized.
pub const ROUTINE_FLAGS: &[&str] = &["-O2", "-ffreestanding", "-c"];

/// For each file of a program for `target`, beside how much to optimize it.
pub fn flags(target: Target) -> Vec<String> {
    let mut flags: Vec<String> = ANY.iter().map(|flag| flag.to_string()).collect();
    let features = target.features.names_in_c();
    match target.arch {
        Arch::X86_64 => {
            // gcc may keep a vector of 8 bytes in a register of MMX, which are those of x87 too,
            // and then the next `%` of floats is wrong.
            flags.push("-mno-mmx".to_string());
            flags.extend(features.map(|name| format!("-m{name}")));
        }
        Arch::Aarch64 => {
            flags.push(features.fold("-march=armv8-a".to_string(), |all, name| format!("{all}+{name}")));
            // gcc would call functions of its own for atomics.
            if target.os != Os::Windows {
                flags.push("-mno-outline-atomics".to_string());
            }
        }
        Arch::Arm => flags.extend(arm(target).iter().map(|flag| flag.to_string())),
        Arch::Riscv32 => flags.extend(riscv32(target).iter().map(|flag| flag.to_string())),
        Arch::Riscv64 | Arch::Spirv => {}
    }
    match (target.arch, target.os) {
        // An interrupt would write over what a function keeps below the stack pointer.
        (Arch::X86_64, Os::Freestanding) => flags.push("-mno-red-zone".to_string()),
        // The program may be at any address, and not only near 0.
        (Arch::Riscv64, Os::Freestanding) => flags.push("-mcmodel=medany".to_string()),
        _ => {}
    }
    flags
}

/// The least processor of the kind Cortex-M that has the features, whose code all others run
/// too, and the registers that floats are given in. The frame would have `r7`, which an assembly
/// block may use.
fn arm(target: Target) -> &'static [&'static str] {
    match (target.has_float(8), target.has_float(4)) {
        (true, _) => &[
            "-mthumb",
            "-fomit-frame-pointer",
            "-mcpu=cortex-m7",
            "-mfpu=fpv5-d16",
            "-mfloat-abi=hard",
        ],
        (_, true) => &[
            "-mthumb",
            "-fomit-frame-pointer",
            "-mcpu=cortex-m4",
            "-mfpu=fpv4-sp-d16",
            "-mfloat-abi=hard",
        ],
        _ => &["-mthumb", "-fomit-frame-pointer", "-mcpu=cortex-m3", "-mfloat-abi=soft"],
    }
}

fn riscv32(target: Target) -> &'static [&'static str] {
    match (target.has_float(8), target.has_float(4)) {
        (true, _) => &["-march=rv32imafdc_zicsr_zifencei", "-mabi=ilp32d"],
        (_, true) => &["-march=rv32imafc_zicsr_zifencei", "-mabi=ilp32f"],
        _ => &["-march=rv32imac_zicsr_zifencei", "-mabi=ilp32"],
    }
}

/// For a program that uses the libraries `links`, when its files become one.
pub fn link_flags(target: Target, links: &BTreeSet<String>) -> &'static [&'static str] {
    match (target.os, links.is_empty()) {
        // It needs nothing but the kernel, and is always at the same address.
        (Os::Linux, true) | (Os::Freestanding, _) => &["-nostdlib", "-static", "-no-pie"],
        _ => &["-nostdlib"],
    }
}

/// What clang calls `target`, to make a program for it on any machine.
pub fn triple(target: Target) -> String {
    let arch = target.arch.name();
    match (target.arch, target.os) {
        // The functions that code for it calls have the names of C's library only so.
        (Arch::Arm, _) => "thumbv7em-unknown-linux-gnueabihf".to_string(),
        // Its libraries are those of Microsoft on Windows itself, and of mingw elsewhere.
        (_, Os::Windows) if Target::HOST.os == Os::Windows => format!("{arch}-pc-windows-msvc"),
        (_, Os::Windows) => format!("{arch}-w64-windows-gnu"),
        (_, Os::Macos) => format!("{arch}-apple-macos"),
        (_, Os::Openbsd) => format!("{arch}-unknown-openbsd"),
        // Without a system it is a file of the same kind. For `none` clang would leave some to
        // the linker of gcc.
        (_, Os::Linux | Os::Freestanding) => format!("{arch}-unknown-linux-gnu"),
    }
}

/// The symbol that a program for `target` begins at.
pub fn entry(target: Target) -> &'static str {
    if target.os == Os::Windows { "mainCRTStartup" } else { "_start" }
}

/// What marks a function that is for processors of `arch` with `features` too.
pub(super) fn for_features(arch: Arch, features: Features) -> String {
    let names: Vec<&str> = features.names_in_c().collect();
    let names = match arch {
        Arch::Aarch64 => format!("+{}", names.join("+")),
        _ => names.join(","),
    };
    format!("__attribute__((target(\"{names}\"))) ")
}
