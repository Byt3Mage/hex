//! `hex-bench`: compiles, links, and runs a fixed set of Hexlang programs,
//! timing each stage, and checks every program still returns its known
//! result, so a change that speeds something up cannot also change what
//! it computes.
//!
//! ```text
//! hex-bench                 every benchmark, 10 runs each
//! hex-bench life fib        only the benchmarks whose names contain `life` or `fib`
//! hex-bench --runs 30       30 runs each
//! hex-bench --once life     one run, for a profiler
//! ```
//!
//! Each stage reports its median and fastest time over the runs:
//!
//! - `compile`: from source to bytecode, `core` included, as `hex` does.
//! - `link`: linking the modules and setting up the runtime.
//! - `run`: calling `main` until it returns.
//!
//! Wall time varies between machines and runs. For a count that does not,
//! run one benchmark once under callgrind and compare instruction counts:
//!
//! ```text
//! valgrind --tool=callgrind target/release/hex-bench --once life
//! ```
//!
//! What a program prints is counted and dropped, so printing measures the
//! formatting and the `write` syscall, not the terminal.
//!
//! - `generate`: the programs too large to keep as files.

mod generate;

use std::{process::ExitCode, time::Instant};

use hex_lang::{
    db::Db,
    driver::{self, render},
    source::MemoryFileSystem,
};
use hex_link::Image;
use hex_runtime::{Config, Runtime, State, library::Libraries};

/// Where a benchmark's source comes from.
enum Source {
    File(&'static str),
    Generated(fn() -> String),
}

/// A run's state: the count of bytes it printed, so printing is not
/// optimized away and costs no more than counting.
#[derive(Default)]
struct Printed(usize);

impl State for Printed {
    type Suspend = !;

    fn write(&mut self, bytes: &[u8]) {
        self.0 += bytes.len();
    }
}

/// One benchmark: a single-file package whose `main` returns `result`.
struct Bench {
    name: &'static str,
    source: Source,
    result: i64,
}

/// Every benchmark, compile-heavy first, then run-heavy.
const BENCHES: &[Bench] = &[
    Bench {
        name: "empty",
        source: Source::File("pub fn main(): int { 0 }\n"),
        result: 0,
    },
    Bench {
        name: "functions",
        source: Source::Generated(generate::functions),
        result: 0,
    },
    Bench {
        name: "generics",
        source: Source::Generated(generate::generics),
        result: 134100,
    },
    Bench {
        name: "life",
        source: Source::File(include_str!("../programs/life.hxl")),
        result: 15,
    },
    Bench {
        name: "fib",
        source: Source::File(include_str!("../programs/fib.hxl")),
        result: 75025,
    },
    Bench {
        name: "sieve",
        source: Source::File(include_str!("../programs/sieve.hxl")),
        result: 78498,
    },
    Bench {
        name: "sort",
        source: Source::File(include_str!("../programs/sort.hxl")),
        result: 13899273886,
    },
    Bench {
        name: "alloc",
        source: Source::File(include_str!("../programs/alloc.hxl")),
        result: 2080000,
    },
    Bench {
        name: "dispatch",
        source: Source::File(include_str!("../programs/dispatch.hxl")),
        result: 1550000,
    },
    Bench {
        name: "print",
        source: Source::File(include_str!("../programs/print.hxl")),
        result: 199990000,
    },
];

/// The runs of each benchmark when none are asked for.
const DEFAULT_RUNS: usize = 10;

/// The name every benchmark's package has.
const PACKAGE: &str = "bench";

/// The seconds each stage took in one run.
#[derive(Clone, Copy)]
struct Times {
    compile: f64,
    link: f64,
    run: f64,
}

/// What the command line asks for.
struct Args {
    runs: usize,
    filters: Vec<String>,
}

fn main() -> ExitCode {
    let Some(args) = parse(std::env::args().skip(1).collect()) else {
        eprintln!("usage: hex-bench [--runs N | --once] [name...]");
        return ExitCode::from(2);
    };
    let chosen: Vec<&Bench> = BENCHES
        .iter()
        .filter(|b| args.filters.is_empty() || args.filters.iter().any(|f| b.name.contains(f.as_str())))
        .collect();
    if chosen.is_empty() {
        eprintln!("no benchmark matches");
        return ExitCode::from(2);
    }
    println!("{:<10} {:>21} {:>21} {:>21}", "", "compile", "link", "run");
    println!(
        "{:<10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "ms", "median", "min", "median", "min", "median", "min"
    );
    for bench in chosen {
        let source = match bench.source {
            Source::File(text) => text.to_string(),
            Source::Generated(make) => make(),
        };
        let mut runs = Vec::with_capacity(args.runs);
        for _ in 0..args.runs {
            match measure(&source, bench.result) {
                Ok(times) => runs.push(times),
                Err(message) => {
                    eprintln!("{}: {message}", bench.name);
                    return ExitCode::FAILURE;
                }
            }
        }
        let stage = |pick: fn(&Times) -> f64| summary(runs.iter().map(pick).collect());
        let (compile, link, run) = (stage(|t| t.compile), stage(|t| t.link), stage(|t| t.run));
        println!(
            "{:<10} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}",
            bench.name, compile.0, compile.1, link.0, link.1, run.0, run.1,
        );
    }
    ExitCode::SUCCESS
}

/// The command line `words` as `Args`, or `None` when it is malformed.
fn parse(words: Vec<String>) -> Option<Args> {
    let mut args = Args { runs: DEFAULT_RUNS, filters: Vec::new() };
    let mut words = words.into_iter();
    while let Some(word) = words.next() {
        match word.as_str() {
            "--once" => args.runs = 1,
            "--runs" => args.runs = words.next()?.parse().ok().filter(|&n| n > 0)?,
            flag if flag.starts_with("--") => return None,
            _ => args.filters.push(word),
        }
    }
    Some(args)
}

/// The median and fastest of `seconds`, in milliseconds.
fn summary(mut seconds: Vec<f64>) -> (f64, f64) {
    seconds.sort_by(f64::total_cmp);
    let median = seconds[seconds.len() / 2];
    (median * 1000.0, seconds[0] * 1000.0)
}

/// Compiles, links, and runs `source` once, checking `main` returns
/// `expected`.
fn measure(source: &str, expected: i64) -> Result<Times, String> {
    let start = Instant::now();
    let mut fs = MemoryFileSystem::new();
    fs.insert(format!("{PACKAGE}.hxl"), source);
    let mut db = Db::new(Box::new(fs)).map_err(|errors| {
        let messages: Vec<String> = errors.iter().map(|error| error.kind.to_string()).collect();
        messages.join("\n")
    })?;
    db.add_file(PACKAGE, format!("{PACKAGE}.hxl"));
    let units = driver::compile(&mut db).map_err(|diagnostics| {
        let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
        messages.join("\n")
    })?;
    let compiled = Instant::now();

    let libraries = Libraries::<Printed>::runtime().map_err(|err| err.to_string())?;
    let image = Image::new(units).map_err(|err| err.to_string())?;
    let program = image.program();
    let modules = program.link(&libraries).map_err(|err| err.to_string())?;
    let mut runtime =
        Runtime::new(modules.view(), Config::default(), image.shapes(), &libraries).map_err(|err| err.to_string())?;
    let main = runtime
        .function::<(), i64>(PACKAGE, "main")
        .map_err(|err| err.to_string())?;
    let linked = Instant::now();

    let mut printed = Printed::default();
    let result = runtime
        .call(&mut printed, main, ())
        .map_err(|err| err.to_string())?
        .value();
    let ran = Instant::now();
    if result != expected {
        return Err(format!("`main` returned {result}, not {expected}"));
    }
    std::hint::black_box(printed.0);
    Ok(Times {
        compile: (compiled - start).as_secs_f64(),
        link: (linked - compiled).as_secs_f64(),
        run: (ran - linked).as_secs_f64(),
    })
}
