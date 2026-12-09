//! `hex-fuzz`: finds compiler bugs by compiling mutated programs.
//!
//! ```text
//! hex-fuzz [cases] [seed]    mutates the examples `cases` times (default
//!                            1000), starting from `seed` (default 1)
//! hex-fuzz --program <seed>  prints the program generated from `seed`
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
//! Each distinct bug is saved once, as the case's source and what the
//! child printed, under `target/fuzz/`. `hex-fuzz` exits with 1 when it
//! found any.
//!
//! - `mutate`: the random source and the mutations.
//! - `generate`: valid programs.
//! - `lengths`: the generic functions of computed lengths in them.
//! - `case`: one case, compiled and run, in the child process.
//! - `drive`: the cases, the child processes and the bugs they find.

mod case;
mod drive;
mod generate;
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
        return case::run(args.get(1).map(String::as_str) == Some(case::VALID));
    }
    let number = |at: usize, default: u64| -> Option<u64> {
        match args.get(at) {
            Some(text) => text.parse().ok(),
            None => Some(default),
        }
    };
    let (Some(cases), Some(seed)) = (number(0, 1000), number(1, 1)) else {
        eprintln!("usage: hex-fuzz [cases] [seed]");
        return ExitCode::from(2);
    };
    match drive::fuzz(cases, seed) {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
