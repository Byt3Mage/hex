//! The conformance suite: the language definition's rules, each checked by
//! the cases in one file.
//!
//! Every rule of the spec has an id, such as `9.3.4`, and the file
//! `conformance/<NN-chapter>/<id>.hxl` holds its cases. `rules.txt` lists
//! the ids the suite covers. A case is a whole program under a header:
//!
//! ```text
//! //# case: i8 addition overflows
//! //# expect: trap 1
//! //> printed before the trap
//! pub fn main() { … }
//! ```
//!
//! What a case expects, after `//# expect:`:
//!
//! - `output`: the program compiles and runs, and prints exactly the `//>`
//!   lines, each ended by a newline. A `main` returning `int` prints its
//!   result last, on a line of its own, as `hex` does.
//! - `error <line>:<column> <words>`: compiling fails, and the first error
//!   in the source is at that place and its message contains the words.
//!   Lines count from the first line after the header.
//! - `trap <code>`: the program compiles and stops with that language trap
//!   (spec 12.1), after printing the `//>` lines.
//! - `vm-trap <name>`: the same for a VM trap: `division-by-zero`,
//!   `memory-out-of-bounds`, `stack-overflow`, `unreachable`, `host-2` or
//!   `host-3`.
//!
//! A case whose program uses what compile time lacks (spec 7.6.3), such
//! as a raw pointer, says so with `//# comptime: unavailable`; it runs on
//! the VM as expected, and at compile time must stop on what is missing.
//!
//! A case whose program needs more than one file names the others with
//! `//# file: <path>` lines inside it; the text up to the next such line
//! or the next case is that file. The first part is the root file, `t.hxl`.
//! Other packages are declared in the header with `//# depends: <name>`,
//! which makes `t` depend on the package `<name>`, or with
//! `//# depends: <from> -> <name>`; a package's root file is `<name>.hxl`.
//!
//! Every case that runs runs twice, on the VM and in the compile-time
//! interpreter, and both must give what the case expects. The two share
//! only the front of the compiler, so each checks the other's back end.
//!
//! Coverage: every id in `rules.txt` has a file, every file is named for
//! an id there, and a rule checked by Rust tests instead is named in a
//! `// rule: <id>` comment in a crate's sources, which counts as its file.
//!
//! Setting `HEX_CONFORMANCE_ONLY` to the start of a rule id runs only the
//! cases of the files whose id starts with it.

use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
};

use hex_lang::{
    comptime::errors::ComptimeErrorKind,
    db::Db,
    driver::{self, evaluate, render},
    source::MemoryFileSystem,
};
use hex_link::{Image, Unit};
use hex_runtime::{Config, Error, Runtime, library::Libraries, vm};

/// The name of every case's package, whose root file is `t.hxl`.
const PACKAGE: &str = "t";

/// The steps a case may take at compile time, as `hex --comptime` allows.
const COMPTIME_STEPS: u64 = 1_000_000_000;

/// The suite's directory, beside this crate's sources.
fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("conformance")
}

// -------------------------------------------------------------------------
// Cases

/// What a case expects of its program.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Expect {
    Output,
    Error { line: usize, column: usize, words: String },
    Trap(u64),
    VmTrap(String),
}

/// One case of a rule's file.
#[derive(Debug)]
struct Case {
    /// The rule's file, for messages.
    path: PathBuf,
    name: String,
    expect: Expect,
    /// Whether the program uses what compile time lacks.
    unavailable: bool,
    /// The dependencies between packages, as names: `t` is the case's own.
    depends: Vec<(String, String)>,
    /// The lines it must print, without their newlines.
    output: Vec<String>,
    /// Its files: the root file `t.hxl` first, then any others.
    files: Vec<(String, String)>,
}

impl Case {
    /// Where the case is, for messages.
    fn place(&self) -> String {
        format!("{}: case `{}`", self.path.display(), self.name)
    }

    /// The text the case must print.
    fn expected_output(&self) -> String {
        self.output.iter().map(|line| format!("{line}\n")).collect()
    }
}

/// The cases of the rule file at `path`, whose text is `text`.
fn parse(path: &Path, text: &str) -> Result<Vec<Case>, String> {
    let mut cases = Vec::new();
    let mut lines = text.lines().peekable();
    // Anything before the first case is a comment about the rule.
    while lines.peek().is_some_and(|line| !line.starts_with("//# case:")) {
        lines.next();
    }
    while let Some(header) = lines.next() {
        let name = header
            .strip_prefix("//# case:")
            .ok_or_else(|| format!("{}: expected `//# case:`, found `{header}`", path.display()))?
            .trim()
            .to_string();
        let mut expect = None;
        let mut unavailable = false;
        let mut depends = Vec::new();
        let mut output = Vec::new();
        while let Some(line) = lines.peek().copied() {
            if line.trim() == "//# comptime: unavailable" {
                unavailable = true;
            } else if let Some(rest) = line.strip_prefix("//# depends:") {
                let (from, to) = rest.split_once("->").unwrap_or((PACKAGE, rest));
                depends.push((from.trim().to_string(), to.trim().to_string()));
            } else if let Some(rest) = line.strip_prefix("//# expect:") {
                expect =
                    Some(parse_expect(rest.trim()).map_err(|e| format!("{}: case `{name}`: {e}", path.display()))?);
            } else if let Some(rest) = line.strip_prefix("//>") {
                output.push(rest.strip_prefix(' ').unwrap_or(rest).to_string());
            } else {
                break;
            }
            lines.next();
        }
        let expect = expect.ok_or_else(|| format!("{}: case `{name}` has no `//# expect:`", path.display()))?;
        let mut files = vec![(format!("{PACKAGE}.hxl"), String::new())];
        while let Some(line) = lines.peek().copied() {
            if line.starts_with("//# case:") {
                break;
            }
            match line.strip_prefix("//# file:") {
                Some(file) => files.push((file.trim().to_string(), String::new())),
                None => {
                    let text = &mut files.last_mut().expect("the root file comes first").1;
                    text.push_str(line);
                    text.push('\n');
                }
            }
            lines.next();
        }
        cases.push(Case {
            path: path.to_path_buf(),
            name,
            expect,
            unavailable,
            depends,
            output,
            files,
        });
    }
    match cases.is_empty() {
        true => Err(format!("{}: no cases", path.display())),
        false => Ok(cases),
    }
}

/// The expectation written after `//# expect:`.
fn parse_expect(text: &str) -> Result<Expect, String> {
    let (word, rest) = text.split_once(' ').unwrap_or((text, ""));
    match word {
        "output" if rest.is_empty() => Ok(Expect::Output),
        "trap" => rest
            .trim()
            .parse()
            .map(Expect::Trap)
            .map_err(|_| format!("`{text}`: a trap names its code")),
        "vm-trap" if !rest.trim().is_empty() => Ok(Expect::VmTrap(rest.trim().to_string())),
        "error" => {
            let (place, words) = rest.trim().split_once(' ').unwrap_or((rest.trim(), ""));
            let (line, column) = place
                .split_once(':')
                .and_then(|(l, c)| Some((l.parse().ok()?, c.parse().ok()?)))
                .ok_or_else(|| format!("`{text}`: an error names its place as line:column"))?;
            Ok(Expect::Error { line, column, words: words.trim().to_string() })
        }
        _ => Err(format!("`{text}` is not an expectation")),
    }
}

// -------------------------------------------------------------------------
// Running a case

/// How a program ended.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ending {
    /// It ran to the end.
    Finished,
    Trap(u64),
    VmTrap(String),
    /// Compile-time evaluation met something it does not have.
    Unavailable,
    /// Something the case cannot expect, as a message.
    Other(String),
}

/// What running a program gave: what it printed, and how it ended.
#[derive(Debug, PartialEq, Eq)]
struct Run {
    output: String,
    ending: Ending,
}

/// A database holding the case's files as the package `t` and the
/// packages it depends on.
fn database(case: &Case) -> Db {
    let mut fs = MemoryFileSystem::new();
    for (path, text) in &case.files {
        fs.insert(path.clone(), text.clone());
    }
    let mut db = Db::new(Box::new(fs)).expect("core declares what the compiler names");
    db.add_file(PACKAGE, format!("{PACKAGE}.hxl"));
    for (from, to) in &case.depends {
        let from = db.add_file(from, format!("{from}.hxl"));
        let to = db.add_file(to, format!("{to}.hxl"));
        db.add_dependency(from, to).expect("a case's packages form no cycle");
    }
    db
}

/// The first error in the source, as line, column and message, from
/// rendered diagnostics, which read `path:line:column: message`.
fn first_error(messages: &[String]) -> Option<(usize, usize, String)> {
    messages
        .iter()
        .filter_map(|message| {
            let mut parts = message.splitn(4, ':');
            let (_, line, column, rest) = (parts.next()?, parts.next()?, parts.next()?, parts.next()?);
            Some((line.parse().ok()?, column.parse().ok()?, rest.trim().to_string()))
        })
        .min_by_key(|(line, column, _)| (*line, *column))
}

/// The name a case uses for a VM trap.
fn vm_trap_name(trap: vm::Trap) -> String {
    match trap {
        vm::Trap::DivisionByZero => "division-by-zero".to_string(),
        vm::Trap::MemoryOOB => "memory-out-of-bounds".to_string(),
        vm::Trap::StackOverflow => "stack-overflow".to_string(),
        vm::Trap::Unreachable => "unreachable".to_string(),
        vm::Trap::Host(code) => format!("host-{code}"),
        vm::Trap::UncaughtThrow(code) => format!("throw-{code}"),
    }
}

/// Links the program's units and runs the package's `main` on the VM.
fn on_vm(units: Vec<Unit>) -> Run {
    let libraries = Libraries::<Vec<u8>>::runtime().expect("the runtime's own functions install");
    let image = match Image::new(units) {
        Ok(image) => image,
        Err(error) => {
            return Run {
                output: String::new(),
                ending: Ending::Other(error.to_string()),
            };
        }
    };
    let program = image.program();
    let modules = match program.link(&libraries) {
        Ok(modules) => modules,
        Err(error) => {
            return Run {
                output: String::new(),
                ending: Ending::Other(error.to_string()),
            };
        }
    };
    let mut printed = Vec::new();
    let mut runtime = match Runtime::new(modules.view(), Config::default(), image.shapes(), &libraries) {
        Ok(runtime) => runtime,
        Err(error) => {
            return Run {
                output: String::new(),
                ending: Ending::Other(error.to_string()),
            };
        }
    };
    let result = match runtime.function::<(), i64>(PACKAGE, "main") {
        Ok(main) => runtime.call(&mut printed, main, ()).map(|run| Some(run.value())),
        Err(_) => match runtime.function::<(), ()>(PACKAGE, "main") {
            Ok(main) => runtime.call(&mut printed, main, ()).map(|run| {
                run.value();
                None
            }),
            Err(error) => Err(error),
        },
    };
    let mut output = String::from_utf8_lossy(&printed).into_owned();
    let ending = match result {
        Ok(value) => {
            if let Some(value) = value {
                output.push_str(&format!("{value}\n"));
            }
            Ending::Finished
        }
        Err(Error::Trapped(vm::Trap::UncaughtThrow(code))) => Ending::Trap(code),
        Err(Error::Trapped(trap)) => Ending::VmTrap(vm_trap_name(trap)),
        Err(error) => Ending::Other(error.to_string()),
    };
    Run { output, ending }
}

/// Runs the package's `main` in the compile-time interpreter.
fn at_compile_time(db: &mut Db) -> Run {
    let symbol = db.interner.intern(PACKAGE);
    let package = db.package_by_name(symbol).expect("the case's package is added");
    match evaluate::at_compile_time(db, package, "main", &[], COMPTIME_STEPS) {
        Ok(finished) => {
            let mut output = String::from_utf8_lossy(&finished.output).into_owned();
            if let Some(value) = finished.value {
                output.push_str(&format!("{value}\n"));
            }
            Run { output, ending: Ending::Finished }
        }
        Err(stopped) => {
            let ending = match stopped.kind {
                Some(ComptimeErrorKind::Trap(trap)) => Ending::Trap(u64::from(trap.code())),
                Some(ComptimeErrorKind::DivideByZero) => Ending::VmTrap("division-by-zero".to_string()),
                Some(ComptimeErrorKind::Unreachable) => Ending::VmTrap("unreachable".to_string()),
                Some(ComptimeErrorKind::DepthLimit { .. }) => Ending::VmTrap("stack-overflow".to_string()),
                Some(ComptimeErrorKind::NotAtCompileTime { .. }) => Ending::Unavailable,
                _ => Ending::Other(stopped.message),
            };
            let output = String::from_utf8_lossy(&stopped.output).into_owned();
            Run { output, ending }
        }
    }
}

/// Checks one case, giving what went wrong.
fn check(case: &Case) -> Result<(), String> {
    let mut db = database(case);
    let compiled = driver::compile(&mut db);
    if let Expect::Error { line, column, words } = &case.expect {
        let diagnostics = match compiled {
            Ok(_) => return Err(format!("{}: compiled, but an error was expected", case.place())),
            Err(diagnostics) => diagnostics,
        };
        let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
        let Some((at_line, at_column, message)) = first_error(&messages) else {
            return Err(format!("{}: no error has a place: {messages:?}", case.place()));
        };
        if (at_line, at_column) != (*line, *column) || !message.contains(words.as_str()) {
            return Err(format!(
                "{}: expected an error at {line}:{column} containing `{words}`, the first is at {at_line}:{at_column}: {message}",
                case.place()
            ));
        }
        return Ok(());
    }
    let units = match compiled {
        Ok(units) => units,
        Err(diagnostics) => {
            let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
            return Err(format!("{}: did not compile:\n{}", case.place(), messages.join("\n")));
        }
    };
    let wanted = Run {
        output: case.expected_output(),
        ending: match &case.expect {
            Expect::Output => Ending::Finished,
            Expect::Trap(code) => Ending::Trap(*code),
            Expect::VmTrap(name) => Ending::VmTrap(name.clone()),
            Expect::Error { .. } => unreachable!("handled above"),
        },
    };
    let vm = on_vm(units);
    if vm != wanted {
        return Err(format!(
            "{}: on the VM\n  wanted {wanted:?}\n  got    {vm:?}",
            case.place()
        ));
    }
    let comptime = at_compile_time(&mut db);
    if case.unavailable {
        return match comptime.ending {
            Ending::Unavailable => Ok(()),
            _ => Err(format!(
                "{}: at compile time, expected to stop on what is not available, got {comptime:?}",
                case.place()
            )),
        };
    }
    if comptime != wanted {
        return Err(format!(
            "{}: at compile time\n  wanted {wanted:?}\n  got    {comptime:?}",
            case.place()
        ));
    }
    Ok(())
}

// -------------------------------------------------------------------------
// The suite

/// Every rule file under the suite's directory, in order.
fn rule_files() -> Vec<PathBuf> {
    let mut files = Vec::new();
    let chapters = std::fs::read_dir(suite_dir()).expect("the suite's directory exists");
    for chapter in chapters {
        let chapter = chapter.expect("the suite's directory is readable").path();
        if !chapter.is_dir() {
            continue;
        }
        for file in std::fs::read_dir(&chapter).expect("a chapter's directory is readable") {
            let file = file.expect("a chapter's directory is readable").path();
            if file.extension().and_then(|e| e.to_str()) == Some("hxl") {
                files.push(file);
            }
        }
    }
    files.sort();
    files
}

/// The rule id a file is named for.
fn rule_of(file: &Path) -> String {
    file.file_stem()
        .and_then(|s| s.to_str())
        .expect("rule files have names")
        .to_string()
}

/// Runs `check` over `cases` on every core the machine has, giving the
/// failures in the order of the cases.
fn check_all(cases: Vec<Case>) -> Vec<String> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let chunk = cases.len().div_ceil(threads).max(1);
    let cases: Vec<&[Case]> = cases.chunks(chunk).collect();
    std::thread::scope(|scope| {
        let workers: Vec<_> = cases
            .into_iter()
            .map(|part| {
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(scope, move || {
                        part.iter().filter_map(|case| check(case).err()).collect::<Vec<_>>()
                    })
                    .expect("a worker thread starts")
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().expect("a worker does not panic"))
            .collect()
    })
}

/// Every case of every rule gives what it expects, on both back ends.
#[test]
fn every_case_holds() {
    let mut cases = Vec::new();
    let mut failures = Vec::new();
    // `HEX_CONFORMANCE_ONLY=11.1` runs only the files whose rule id starts
    // with that text; unset, every file runs.
    let only = std::env::var("HEX_CONFORMANCE_ONLY").unwrap_or_default();
    for file in rule_files().into_iter().filter(|file| rule_of(file).starts_with(&only)) {
        let text = std::fs::read_to_string(&file).expect("rule files are text");
        match parse(&file, &text) {
            Ok(found) => cases.extend(found),
            Err(error) => failures.push(error),
        }
    }
    assert!(!cases.is_empty(), "the suite has no cases");
    failures.extend(check_all(cases));
    assert!(
        failures.is_empty(),
        "{} failures:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

/// The ids in `rules.txt`: one per line, ignoring blank lines and `#`
/// comments.
fn listed_rules() -> BTreeSet<String> {
    let text = std::fs::read_to_string(suite_dir().join("rules.txt")).expect("rules.txt lists the rules");
    text.lines()
        .map(|line| line.split('#').next().unwrap_or("").trim())
        .filter(|line| !line.is_empty())
        .map(str::to_string)
        .collect()
}

/// The ids named in `// rule: <id>` comments in the crates' Rust sources.
fn rules_in_rust() -> BTreeSet<String> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut found = BTreeSet::new();
    let mut dirs = vec![crates];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).expect("the crates are readable") {
            let path = entry.expect("the crates are readable").path();
            if path.is_dir() {
                if path.file_name().and_then(|n| n.to_str()) != Some("target") {
                    dirs.push(path);
                }
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                let text = std::fs::read_to_string(&path).expect("sources are text");
                for line in text.lines() {
                    if let Some(rest) = line.trim().strip_prefix("// rule:") {
                        found.extend(rest.split(',').map(|id| id.trim().to_string()));
                    }
                }
            }
        }
    }
    found
}

/// Every listed rule has a case file or a Rust test, and every case file
/// and Rust test names a listed rule.
#[test]
fn every_rule_is_covered() {
    let listed = listed_rules();
    let files: BTreeSet<String> = rule_files().iter().map(|f| rule_of(f)).collect();
    let rust = rules_in_rust();
    let covered: BTreeSet<String> = files.union(&rust).cloned().collect();
    let missing: Vec<&String> = listed.difference(&covered).collect();
    let unknown: Vec<&String> = covered.difference(&listed).collect();
    assert!(missing.is_empty(), "rules with no case: {missing:?}");
    assert!(unknown.is_empty(), "cases for rules not in rules.txt: {unknown:?}");
}
