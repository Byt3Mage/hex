//! The cases, the child processes that run them, and the bugs they find.

use std::{
    collections::HashSet,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use crate::{
    case, generate,
    mutate::{self, Rng},
};

/// How long one case may take before it counts as a hang.
pub const TIMEOUT: Duration = Duration::from_secs(10);

/// The folder of examples the cases start from.
fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// Where bugs are saved.
fn out_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/fuzz-bugs")
}

/// How a case ended.
enum Outcome {
    Fine,
    /// A bug: its kind, a key telling one bug from another, and what the
    /// child printed.
    Bug {
        kind: &'static str,
        key: String,
        output: String,
    },
}

/// Runs `cases` cases from `seed`, giving the number of distinct bugs.
pub fn fuzz(cases: u64, seed: u64) -> usize {
    let corpus = corpus();
    if corpus.is_empty() {
        eprintln!("no examples to start from in {}", examples().display());
        return 1;
    }
    let dictionary: Vec<&str> = corpus
        .iter()
        .flat_map(|text| mutate::tokens(text))
        .filter(|tok| !tok.trim().is_empty())
        .collect();
    let lines: Vec<&str> = corpus.iter().flat_map(|text| text.lines()).collect();
    let mut rng = Rng::new(seed);
    let mut seen: HashSet<String> = HashSet::new();
    for n in 0..cases {
        // Even cases are mutated examples, odd ones generated programs.
        let valid = (n % 2) == 1;
        let source = match valid {
            true => generate::program(&mut rng),
            false => {
                let base = rng.pick(&corpus).clone();
                mutate::mutate(&mut rng, &base, &dictionary, &lines)
            }
        };
        let args: &[&str] = if valid { &[case::VALID] } else { &[] };
        if let Outcome::Bug { kind, key, output } = run_case(&source, args)
            && seen.insert(key.clone())
        {
            let path = save(seen.len(), kind, &source, &output);
            println!("case {n}: {kind}: {key}\n  saved as {}", path.display());
        }
        if (n + 1) % 100 == 0 {
            println!("{} cases, {} bugs", n + 1, seen.len());
        }
    }
    println!("done: {cases} cases from seed {seed}, {} bugs", seen.len());
    seen.len()
}

/// Runs `cases` cases of broken bodies and host calls from `seed`, giving
/// the number of distinct bugs. Each case is a generated program; even
/// cases change its bodies (`case::run_body`), odd ones call the host
/// under it (`case::run_host`). A saved bug's output starts with the
/// command that runs its case again.
pub fn fuzz_deep(cases: u64, seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let mut seen: HashSet<String> = HashSet::new();
    for n in 0..cases {
        let source = generate::program(&mut rng);
        let mode = match n % 2 {
            0 => case::BODY,
            _ => case::HOST,
        };
        let case_seed = rng.next().to_string();
        if let Outcome::Bug { kind, key, output } = run_case(&source, &[mode, &case_seed])
            && seen.insert(key.clone())
        {
            let replay = format!("hex-fuzz {} {mode} {case_seed} < this case's .hxl\n", case::FLAG);
            let path = save(seen.len(), kind, &source, &(replay + &output));
            println!("case {n}: {kind}: {key}\n  saved as {}", path.display());
        }
        if (n + 1) % 100 == 0 {
            println!("{} cases, {} bugs", n + 1, seen.len());
        }
    }
    println!("done: {cases} deep cases from seed {seed}, {} bugs", seen.len());
    seen.len()
}

/// The text of every example, the cases' starting points.
fn corpus() -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(examples()) else { return Vec::new() };
    let mut paths: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.extension().and_then(|e| e.to_str()) == Some("hxl"))
        .collect();
    // Sorted, so a seed gives the same cases wherever it runs.
    paths.sort();
    paths
        .iter()
        .filter_map(|path| std::fs::read_to_string(path).ok())
        .collect()
}

/// Runs one case in a child process, `args` following `case::FLAG`, and
/// classifies how it ended.
fn run_case(source: &str, args: &[&str]) -> Outcome {
    let exe = std::env::current_exe().expect("the running program has a path");
    let mut command = Command::new(exe);
    command.arg(case::FLAG).args(args);
    let child = command
        .env("RUST_BACKTRACE", "0")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn();
    let Ok(mut child) = child else {
        return Outcome::Bug {
            kind: "crash",
            key: "the case could not start".to_string(),
            output: String::new(),
        };
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(source.as_bytes());
    }
    // Read while the child runs: one that prints more than a pipe holds
    // would otherwise wait for room forever.
    let stderr = child.stderr.take().map(|mut stderr| {
        std::thread::spawn(move || {
            let mut output = String::new();
            let _ = stderr.read_to_string(&mut output);
            output
        })
    });
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if start.elapsed() > TIMEOUT => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(2)),
            Err(_) => break None,
        }
    };
    let output = stderr.and_then(|reader| reader.join().ok()).unwrap_or_default();
    let Some(status) = status else {
        return Outcome::Bug { kind: "hang", key: "hang".to_string(), output };
    };
    match status.code() {
        Some(0) => Outcome::Fine,
        Some(code) if code == i32::from(case::DISAGREE) => Outcome::Bug {
            kind: "disagree",
            key: format!("disagree: {}", first_line(&output)),
            output,
        },
        Some(code) if code == i32::from(case::WRONG_LENGTH) => Outcome::Bug {
            kind: "length",
            key: format!("length: {}", first_line(&output)),
            output,
        },
        Some(code) if code == i32::from(case::UNVERIFIED) => Outcome::Bug {
            kind: "unverified",
            key: format!("unverified: {}", output.lines().last().unwrap_or("no output")),
            output,
        },
        Some(code) if code == i32::from(case::REJECTED) => Outcome::Bug {
            kind: "rejected",
            key: format!("rejected: {}", error_text(&output)),
            output,
        },
        _ => Outcome::Bug { kind: "crash", key: panic_place(&output), output },
    }
}

/// What tells one crash from another: where it panicked, or else the first
/// line printed, such as a stack overflow's.
fn panic_place(output: &str) -> String {
    output
        .lines()
        .find_map(|line| {
            line.split_once("panicked at ")
                .map(|(_, at)| at.trim_end_matches(':').to_string())
        })
        .unwrap_or_else(|| first_line(output))
}

/// The first message printed, without its place, so one error found in
/// many programs is one bug.
fn error_text(output: &str) -> String {
    let line = first_line(output);
    line.rsplit_once(": ")
        .map_or(line.clone(), |(_, message)| message.to_string())
}

fn first_line(output: &str) -> String {
    output.lines().next().unwrap_or("no output").to_string()
}

/// Saves a bug's case and output as `<kind>_<n>.hxl` and `.txt`, giving
/// the case's path. The name is a package name, so `hex` runs the case as
/// it is.
fn save(n: usize, kind: &str, source: &str, output: &str) -> PathBuf {
    let dir = out_dir();
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join(format!("{kind}_{n}.hxl"));
    let _ = std::fs::write(&path, source);
    let _ = std::fs::write(path.with_extension("txt"), output);
    path
}
