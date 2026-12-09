//! `hex-fuzz`: finds compiler bugs by compiling mutated programs.
//!
//! ```text
//! hex-fuzz [cases] [seed]    mutates the examples `cases` times (default
//!                            1000), starting from `seed` (default 1)
//! hex-fuzz --program <seed>  prints the program generated from `seed`
//! hex-fuzz --deep [cases] [seed]
//!                            breaks MIR bodies and calls the host with
//!                            bad arguments, `cases` times (default 1000)
//! ```
//!
//! Half the cases are an example with a few tokens or lines deleted,
//! repeated, swapped or replaced; such a program is allowed to be wrong,
//! and the compiler must answer it with errors. The other half are
//! generated valid programs, which must compile and run. Each case is
//! compiled in a child process, so a crash, a stack overflow or a hang
//! stops only that case. What counts as a bug:
//!
//! - **crash:** the compiler panicked or the process died;
//! - **hang:** a case took longer than `drive::TIMEOUT`;
//! - **disagree:** a program that compiled ended one way at compile time
//!   and another on the VM: a different value or trap;
//! - **rejected:** a generated program did not compile, or stopped at
//!   compile time for a reason that is not a trap or a limit;
//! - **length:** an array of a computed length in a generated program
//!   had another length when it ran.
//!
//! `--deep` checks what no program reaches: each case is a generated
//! program, and either its MIR bodies are broken in one place and given
//! to the verifier and code generation (`bodies`), or the host's syscalls,
//! natives and types are called with arguments and memory no compiled
//! program gives them (`host`). What counts as a bug:
//!
//! - **crash:** the verifier, code generation or the host panicked;
//! - **unverified:** a broken body passed the verifier, and code
//!   generation reported an internal error for it.
//!
//! Build it with `cargo build --profile fuzz -p hex-fuzz`, which checks
//! integer overflow as a debug build does: a release build wraps an
//! overflow silently, and the fuzzer would miss it.
//!
//! Each distinct bug is saved once, as the case's source and what the
//! child printed, under `target/fuzz-bugs/`. `hex-fuzz` exits with 1 when it
//! found any.
//!
//! - `mutate`: the random source and the mutations.
//! - `generate`: valid programs.
//! - `lengths`: the generic functions of computed lengths in them.
//! - `case`: one case, compiled and run, in the child process.
//! - `drive`: the cases, the child processes and the bugs they find.
//! - `bodies`: broken MIR bodies.
//! - `host`: host calls with bad arguments.

mod bodies;
mod case;
mod drive;
mod generate;
mod host;
mod lengths;
mod mutate;

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [flag, seed] = args.as_slice()
        && flag == "--program"
        && let Ok(seed) = seed.parse()
    {
        print!("{}", generate::program(&mut mutate::Rng::new(seed)));
        return ExitCode::SUCCESS;
    }
    if args.first().map(String::as_str) == Some(case::FLAG) {
        let seed = args.get(2).and_then(|seed| seed.parse().ok()).unwrap_or(1);
        return match args.get(1).map(String::as_str) {
            Some(mode) if mode == case::BODY => case::run_body(seed),
            Some(mode) if mode == case::HOST => case::run_host(seed),
            mode => case::run(mode == Some(case::VALID)),
        };
    }
    let deep = args.first().map(String::as_str) == Some("--deep");
    let args = &args[usize::from(deep)..];
    let number = |at: usize, default: u64| -> Option<u64> {
        match args.get(at) {
            Some(text) => text.parse().ok(),
            None => Some(default),
        }
    };
    let (Some(cases), Some(seed)) = (number(0, 1000), number(1, 1)) else {
        eprintln!("usage: hex-fuzz [--deep] [cases] [seed]");
        return ExitCode::from(2);
    };
    let bugs = match deep {
        true => drive::fuzz_deep(cases, seed),
        false => drive::fuzz(cases, seed),
    };
    match bugs {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
