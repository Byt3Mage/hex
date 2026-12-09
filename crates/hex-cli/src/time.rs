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
//! Write it as `fn name<S: State>(cx: &mut Context<S>, ...) -> Outcome<R, S::Suspend>` with
//! Rust types that are Hexlang types, declare it in `FILES` as
//! `#[syscall] pub fn name(...)` with the same types, and add it in
//! `bind` under its path, `time::name`, as `name::<S>`. Its functions
//! touch no state, so the library works with any.

use std::{thread, time::Duration};

use hex_runtime::{
    State,
    library::{Binder, Context, Library, Outcome, Source},
    syscall_fn,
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

impl<S: State> Library<S> for Time {
    const PACKAGE: Source = Source { name: "time", files: FILES };

    fn bind(b: &mut Binder<S>) {
        b.syscall("time::sleep", syscall_fn!(sleep::<S>));
    }
}

/// `time::sleep(ms: int)`: waits `ms` milliseconds; a negative wait is none.
fn sleep<S: State>(_: &mut Context<S>, ms: i64) -> Outcome<(), S::Suspend> {
    thread::sleep(Duration::from_millis(ms.max(0) as u64));
    Outcome::Continue(())
}
