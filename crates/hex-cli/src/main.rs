//! `hex`: the Hexlang compiler's command line.
//!
//! ```text
//! hex new game          makes the package `game` in the directory `game`
//! hex run               compiles the package of the current directory and
//!                       its dependencies, then runs `main`
//! hex run --comptime    runs `main` in the compiler's compile-time
//!                       interpreter instead of the VM; the two must agree
//! hex check             compiles the package and reports its errors
//! hex build             compiles and links the package
//! hex build --lib       compiles the package and writes its library file,
//!                       `game.hxlib`, beside its root file
//! hex game.hxl          `hex run game.hxl`
//! ```
//!
//! Every command but `new` takes `--no-cache`, which compiles every
//! package, neither reading nor writing the build cache, and a path: a root
//! file, a manifest, or a directory. Without one, the package is the one
//! whose manifest is in the current directory or the nearest directory
//! above it (`discover`). `hex help` and `--help` after a command print
//! what each does (`args`).
//!
//! A package is a root file and the directory of modules beside it, named
//! after the file. Its manifest, `game.toml` beside `game.hxl`, lists its
//! dependencies, by root file or library file, and a package without one
//! depends only on `core` (section 4.1 of the language definition). `hex`
//! keeps each package's unit in `.hex` beside the root file and compiles
//! again only the packages whose sources or dependencies changed (section
//! 12.2). The program's `pub fn main()` takes nothing and returns `void` or
//! `int`; what it prints goes to standard output, followed by an `int`
//! result.
//!
//! `hex` exits with 0 when it did what it was asked, 1 when the program did
//! not compile or stopped with an error, 2 when it was called wrongly, and
//! 3 when `hex` itself crashed.
//!
//! - `args`: reading the command line, and each command's help.
//! - `discover`: finding the package a command works on.
//! - `new`: making a new package.
//! - `manifest`: reading a package's manifest.
//! - `load`: finding every package of the program and registering it.
//! - `run`: compiling, checking, linking and running `main`, and writing
//!   library files.
//! - `cache`: the units kept between builds.
//! - `time`: the library `time`, which every program can use, such as
//!   `time::sleep`.
//! - `crash`: panics in `hex` reported as internal compiler errors.

mod args;
mod cache;
mod crash;
mod discover;
mod load;
mod manifest;
mod new;
mod run;
#[cfg(test)]
mod tests;
mod time;

use std::{path::Path, process::ExitCode};

use args::Command;
use hex_runtime::Stdout;
use run::Failure;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let command = match args::parse(&args) {
        Ok(command) => command,
        Err(misuse) => {
            eprintln!("hex: {misuse}\nrun `hex help` for how to use it");
            return ExitCode::from(2);
        }
    };
    match command {
        Command::Help { topic } => {
            println!("{}", topic.map_or(args::HELP, args::Topic::help));
            ExitCode::SUCCESS
        }
        Command::Version => {
            println!("hex {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Command::New { path } => finish(new::package(&path).map(|root| {
            println!("made the package `{}`", root.display());
        })),
        Command::Run { path, comptime, cache } => on_package(path.as_deref(), |root| {
            let outcome = match comptime {
                true => run::at_compile_time(root, &mut Stdout, cache),
                false => run::program(root, &mut Stdout, cache),
            };
            outcome.map(|result| {
                if let Some(result) = result {
                    println!("{result}");
                }
            })
        }),
        Command::Check { path, cache } => on_package(path.as_deref(), |root| {
            run::check(root, cache).map(|name| println!("checked `{name}`"))
        }),
        Command::Build { path, lib: true, cache } => on_package(path.as_deref(), |root| {
            run::library(root, cache).map(|written| println!("wrote `{}`", written.display()))
        }),
        Command::Build { path, lib: false, cache } => on_package(path.as_deref(), |root| {
            run::build(root, cache).map(|name| println!("built `{name}`"))
        }),
    }
}

/// Finds the package `path` names (`discover::root`) and does `work` on
/// its root file, reporting a panic in it as a crash.
fn on_package(path: Option<&Path>, work: impl FnOnce(&Path) -> Result<(), Failure>) -> ExitCode {
    let root = match discover::root(path) {
        Ok(root) => root,
        Err(failure) => return finish(Err(failure)),
    };
    match crash::guard(&root, || work(&root)) {
        Some(outcome) => finish(outcome),
        None => ExitCode::from(3),
    }
}

/// The exit code for `outcome`, reporting a failure.
fn finish(outcome: Result<(), Failure>) -> ExitCode {
    match outcome {
        Ok(()) => ExitCode::SUCCESS,
        Err(failure) => {
            eprintln!("{failure}");
            ExitCode::FAILURE
        }
    }
}
