//! The library `time`, which `hex` installs for every program it runs: a
//! package of the same name, which every package can name, and the
//! syscalls it declares.
//!
//! ```text
//! use time::sleep;
//! sleep(100);
//! ```
//!
//! Syscalls do not run at compile time, so `hex --comptime` cannot run a
//! program that calls one.
//!
//! # How to add a function
//!
//! Write it as `fn name(cx: &mut Context<()>, ...) -> Result<R, Trap>` with
//! Rust types that are Hexlang types, declare it in `FILES` as
//! `#[syscall] pub fn name(...)` with the same types, and add it in
//! `install` under its path, `time::name`.

use std::{thread, time::Duration};

use hex_runtime::{
    library::{Builder, Context, Library},
    syscall_fn,
    vm::Trap,
};

/// The library `time`.
pub struct Time;

/// The package `time`: its root file.
const FILES: &[(&str, &str)] = &[(
    "time.hxl",
    "/// Waits `ms` milliseconds; a negative wait is none.
#[syscall] pub fn sleep(ms: int);
",
)];

impl Library<()> for Time {
    fn install(b: &mut Builder<()>) {
        b.package("time", FILES).syscall("time::sleep", syscall_fn!(sleep));
    }
}

/// `time::sleep(ms: int)`: waits `ms` milliseconds; a negative wait is none.
fn sleep(_: &mut Context<()>, ms: i64) -> Result<(), Trap> {
    thread::sleep(Duration::from_millis(ms.max(0) as u64));
    Ok(())
}
