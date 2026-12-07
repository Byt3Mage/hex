//! `hex`: compiles and runs a Hexlang program from the command line.
//!
//! ```text
//! hex game.hxl     compiles the package `game` and its dependencies, then runs `main`
//! hex game.toml    the same, named by the package's manifest
//! hex --comptime game.hxl
//!                  runs `main` in the compiler's compile-time interpreter
//!                  instead of the VM; the two must agree
//! ```
//!
//! A package is a root file and the directory of modules beside it, named
//! after the file. Its manifest, `game.toml` beside `game.hxl`, lists its
//! dependencies, and a package without one depends only on `core`
//! (section 4.1 of the language definition). The program's `pub fn
//! main()` takes nothing and returns `void` or `int`; what it prints goes
//! to standard output, followed by an `int` result.
//!
//! `hex` exits with 0 when the program ran, 1 when it did not compile or
//! stopped with an error, 2 when it was called wrongly, and 3 when `hex`
//! itself crashed.
//!
//! - `manifest`: reading a package's manifest.
//! - `load`: finding every package of the program and registering it.
//! - `run`: compiling, linking and running `main`.
//! - `time`: the library `time`, which every program can use, such as
//!   `time::sleep`.
//! - `crash`: panics in `hex` reported as internal compiler errors.

mod crash;
mod load;
mod manifest;
mod run;
#[cfg(test)]
mod tests;
mod time;

use std::{
    io::Write,
    path::{Path, PathBuf},
    process::ExitCode,
};

use hex_runtime::Output;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();

    let (run, path): (fn(&Path, Output) -> _, &String) = match args.as_slice() {
        [path] => (run::program, path),
        [flag, path] if flag == "--comptime" => (run::at_compile_time, path),
        _ => {
            eprintln!("usage: hex [--comptime] <package.hxl | package.toml>");
            return ExitCode::from(2);
        }
    };
    let path = PathBuf::from(path);
    // A program whose output cannot be written, such as into a closed pipe,
    // keeps running; there is nowhere to report it.
    let stdout: Output = Box::new(|bytes| {
        let _ = std::io::stdout().write_all(bytes);
    });
    let Some(outcome) = crash::guard(&path, || run(&path, stdout)) else {
        return ExitCode::from(3);
    };
    match outcome {
        Ok(Some(result)) => {
            println!("{result}");
            ExitCode::SUCCESS
        }
        Ok(None) => ExitCode::SUCCESS,
        Err(failure) => {
            eprintln!("{failure}");
            ExitCode::FAILURE
        }
    }
}
