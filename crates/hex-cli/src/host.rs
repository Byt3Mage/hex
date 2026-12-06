//! The host functions `hex` gives every program it runs, linked as the
//! module `host`. A program uses one by declaring it with its signature:
//!
//! ```text
//! #[host] fn sleep(ms: int);
//! ```
//!
//! A program that declares none links the same way, and one that declares
//! a function not listed here fails to link, naming it. Host functions do
//! not exist at compile time, so `hex --comptime` cannot run a program that
//! calls one.
//!
//! # How to add a host function
//!
//! Write it as `fn name(cx: &mut Context<()>, ...) -> Result<R, Trap>` with
//! Rust types that are Hexlang types, and add it to `module` under the name
//! programs declare.

use std::{thread, time::Duration};

use hex_runtime::{
    host::{Context, HostModule},
    host_fn,
    vm::Trap,
};

/// The host module every program is linked with.
pub fn module() -> HostModule<()> {
    let mut host = HostModule::new();
    host.add("sleep", host_fn!(sleep));
    host
}

/// `sleep(ms: int)`: waits `ms` milliseconds; a negative wait is none.
fn sleep(_: &mut Context<()>, ms: i64) -> Result<(), Trap> {
    thread::sleep(Duration::from_millis(ms.max(0) as u64));
    Ok(())
}
