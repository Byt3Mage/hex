//! Compiler crashes reported as such. A panic anywhere in compiling or
//! running is a bug in `hex`, not in the program, so it is printed as an
//! internal compiler error naming the file it happened on, with the Rust
//! backtrace only when `HEX_BACKTRACE` is set.

use std::{
    backtrace::Backtrace,
    panic::{self, AssertUnwindSafe},
    path::Path,
};

/// Runs `work` on the program at `path`, giving `None` after reporting a
/// panic in it.
pub fn guard<T>(path: &Path, work: impl FnOnce() -> T) -> Option<T> {
    let file = path.display().to_string();
    panic::set_hook(Box::new(move |info| {
        eprintln!("internal compiler error while running `{file}`: {info}");
        eprintln!("this is a bug in hex, not in the program; please report it with the file");
        if std::env::var_os("HEX_BACKTRACE").is_some() {
            eprintln!("{}", Backtrace::force_capture());
        }
    }));
    // The program's state is dropped with the panic, so nothing broken is
    // used again.
    let result = panic::catch_unwind(AssertUnwindSafe(work)).ok();
    let _ = panic::take_hook();
    result
}
