//! `hex`: compiles and runs a Hexlang program from the command line.
//!
//! ```text
//! hex game.hxl     compiles the package `game` and its dependencies, then runs `main`
//! hex game.toml    the same, named by the package's manifest
//! hex --comptime game.hxl
//!                  runs `main` in the compiler's compile-time interpreter
//!                  instead of the VM; the two must agree
//! hex build --lib game.hxl
//!                  compiles the package `game` and writes its library file,
//!                  `game.hxlib`, beside its root file
//! hex --no-cache game.hxl
//!                  compiles every package, neither reading nor writing the
//!                  build cache; also for `--comptime` and `build --lib`
//! ```
//!
//! A package is a root file and the directory of modules beside it, named
//! after the file. Its manifest, `game.toml` beside `game.hxl`, lists its
//! dependencies, by root file or library file, and a package without one
//! depends only on `core` (section 4.1 of the language definition). `hex`
//! keeps each package's unit in `.hex` beside the root file and compiles
//! again only the packages whose sources or dependencies changed (section
//! 12.2). The program's `pub fn
//! main()` takes nothing and returns `void` or `int`; what it prints goes
//! to standard output, followed by an `int` result.
//!
//! `hex` exits with 0 when the program ran, 1 when it did not compile or
//! stopped with an error, 2 when it was called wrongly, and 3 when `hex`
//! itself crashed.
//!
//! - `manifest`: reading a package's manifest.
//! - `load`: finding every package of the program and registering it.
//! - `run`: compiling, linking and running `main`, and writing library
//!   files.
//! - `cache`: the units kept between builds.
//! - `time`: the library `time`, which every program can use, such as
//!   `time::sleep`.
//! - `crash`: panics in `hex` reported as internal compiler errors.

mod cache;
mod crash;
mod load;
mod manifest;
mod run;
#[cfg(test)]
mod tests;
mod time;

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use cache::Cache;
use hex_runtime::Stdout;

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let cache = match args.iter().position(|arg| arg == "--no-cache") {
        Some(at) => {
            args.remove(at);
            Cache::Off
        }
        None => Cache::Beside,
    };

    let (run, path): (fn(&Path, &mut Stdout, Cache) -> _, &String) = match args.as_slice() {
        [path] => (run::program, path),
        [flag, path] if flag == "--comptime" => (run::at_compile_time, path),
        [build, flag, path] if (build == "build") && (flag == "--lib") => {
            return build_library(&PathBuf::from(path), cache);
        }
        _ => {
            eprintln!(
                "usage: hex [--no-cache] [--comptime] <package.hxl | package.toml>\n       hex [--no-cache] build --lib <package.hxl>"
            );
            return ExitCode::from(2);
        }
    };
    let path = PathBuf::from(path);
    let Some(outcome) = crash::guard(&path, || run(&path, &mut Stdout, cache)) else {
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

/// `hex build --lib path`: writes the package's library file and says where.
fn build_library(path: &Path, cache: Cache) -> ExitCode {
    let Some(outcome) = crash::guard(path, || run::library(path, cache)) else {
        return ExitCode::from(3);
    };
    match outcome {
        Ok(written) => {
            println!("wrote {}", written.display());
            ExitCode::SUCCESS
        }
        Err(failure) => {
            eprintln!("{failure}");
            ExitCode::FAILURE
        }
    }
}
