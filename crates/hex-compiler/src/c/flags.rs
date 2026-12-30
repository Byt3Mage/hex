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
        Arch::X86_64 => flags.extend(features.map(|name| format!("-m{name}"))),
        Arch::Aarch64 => {
            flags.push(features.fold("-march=armv8-a".to_string(), |all, name| format!("{all}+{name}")));
            // gcc would call functions of its own for atomics.
            if target.os != Os::Windows {
                flags.push("-mno-outline-atomics".to_string());
            }
        }
        Arch::Arm | Arch::Riscv32 | Arch::Riscv64 => {}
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
        // These processors have a name of their own for their only instruction set.
        (Arch::Arm, _) => "thumbv7em-none-eabihf".to_string(),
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
