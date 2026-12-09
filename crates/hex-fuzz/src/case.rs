//! One case, in the child process: the source comes on standard input, is
//! compiled as the root file of a package, and, when it compiles and its
//! `main` finishes at compile time within `STEPS`, is run on the VM too,
//! which must end the same way: the same value, or the same trap, after
//! printing the same text. A panic ends the process with Rust's code 101.
//!
//! A generated case (`VALID`) must also compile, and its `main` must run
//! to an end at compile time that the VM can match, without printing
//! `lengths::MISMATCH`.

use std::{io::Read, process::ExitCode};

use hex_lang::driver::evaluate::Stopped;
use hex_lang::{
    comptime::errors::ComptimeErrorKind,
    db::Db,
    driver::{
        self, evaluate,
        main::{MainError, run_main},
        render,
    },
    sema::tables::traps::Trap as LanguageTrap,
    source::MemoryFileSystem,
};
use hex_link::Image;

use crate::{bodies, host, lengths::MISMATCH, mutate::Rng};
use hex_lang::{
    codegen::probe,
    diagnostics::DiagnosticKind,
    mir::{instance, mono, verify},
};
use hex_runtime::{Error as RunError, library::Libraries, vm::Trap as VmTrap};

/// The argument that makes `hex-fuzz` run one case.
pub const FLAG: &str = "--case";

/// The argument after `FLAG` for a generated case, which must be valid.
pub const VALID: &str = "--valid";

/// The argument after `FLAG` for a case of broken MIR bodies (`bodies`),
/// followed by the seed of the changes.
pub const BODY: &str = "--body";

/// The argument after `FLAG` for a case of host calls (`host`), followed
/// by the seed of the calls.
pub const HOST: &str = "--host";

/// The code a case exits with when compile time and the VM disagree.
pub const DISAGREE: u8 = 2;

/// The code a generated case exits with when it does not compile, or
/// stops at compile time for a reason no run on the VM shares.
pub const REJECTED: u8 = 3;

/// The code a generated case exits with when a run printed
/// `lengths::MISMATCH`: an array of a computed length that is not the
/// length its type says.
pub const WRONG_LENGTH: u8 = 4;

/// The code a body case exits with when a changed body passes the
/// verifier and code generation still reports an internal error: the
/// verifier misses a rule code generation relies on.
pub const UNVERIFIED: u8 = 5;

/// Instances whose bodies a body case changes, and changes made to each.
const BODIES: usize = 24;
const CHANGES: usize = 8;

/// The steps `main` may take at compile time. A program that needs more is
/// not run on the VM either, since it may never end.
const STEPS: u64 = 100_000;

/// How `main` ended, in terms both ways of running share.
#[derive(Debug, PartialEq)]
enum Ending {
    Value(Option<i64>),
    Trap(LanguageTrap),
    DivideByZero,
}

pub fn run(valid: bool) -> ExitCode {
    let mut source = String::new();
    if std::io::stdin().read_to_string(&mut source).is_err() {
        return ExitCode::SUCCESS;
    }
    let mut fs = MemoryFileSystem::new();
    fs.insert("fuzz.hxl", &source);
    let mut db = match Db::new(Box::new(fs)) {
        Ok(db) => db,
        Err(errors) => {
            for error in &errors {
                eprintln!("{}", error.kind);
            }
            return ExitCode::FAILURE;
        }
    };
    let package = db.add_file("fuzz", "fuzz.hxl");
    let compiled = match driver::compile(&mut db) {
        Ok(compiled) => compiled,
        // A broken program is answered with errors; that is all a mutated
        // case asks. A generated one is valid and must compile.
        Err(diagnostics) if valid => {
            for diagnostic in &diagnostics {
                eprintln!("{}", render(&db, diagnostic));
            }
            return ExitCode::from(REJECTED);
        }
        Err(_) => return ExitCode::SUCCESS,
    };
    // The fuzzer installs no library, so a program that calls a native or
    // syscall other than the runtime's does not link, cannot run on the VM,
    // and has nothing to be compared with.
    let libraries = match Libraries::<Vec<u8>>::runtime() {
        Ok(libraries) => libraries,
        Err(error) => {
            eprintln!("installing the runtime's functions: {error}");
            return ExitCode::from(REJECTED);
        }
    };
    let image = match Image::new(compiled) {
        Ok(image) => image,
        Err(error) => {
            eprintln!("linking: {error}");
            return ExitCode::from(REJECTED);
        }
    };
    if image.program().link(&libraries).is_err() {
        return ExitCode::SUCCESS;
    }
    let (at_compile_time, comptime_text) = match evaluate::at_compile_time(&mut db, package, "main", &[], STEPS) {
        Ok(finished) => (Ending::Value(finished.value), finished.output),
        Err(Stopped {
            kind: Some(ComptimeErrorKind::Trap(trap)), output, ..
        }) => (Ending::Trap(trap), output),
        Err(Stopped {
            kind: Some(ComptimeErrorKind::DivideByZero),
            output,
            ..
        }) => (Ending::DivideByZero, output),
        // Too long to compare, or nothing the VM would do the same.
        Err(Stopped {
            kind: Some(ComptimeErrorKind::StepLimit { .. } | ComptimeErrorKind::DepthLimit { .. }),
            ..
        }) => {
            return ExitCode::SUCCESS;
        }
        Err(stopped) if valid => {
            eprintln!("at compile time: {}", stopped.message);
            return ExitCode::from(REJECTED);
        }
        Err(_) => return ExitCode::SUCCESS,
    };
    let mut vm_text = Vec::new();
    let on_vm = match run_main(&image, "fuzz", &libraries, &mut vm_text) {
        Ok(value) => Ok(Ending::Value(value)),
        // The interpreter runs any `main`; the VM only one that is exported.
        Err(MainError::NoMain(_)) => return ExitCode::SUCCESS,
        Err(MainError::Run(RunError::Trapped(VmTrap::UncaughtThrow(code)))) => match LanguageTrap::from_code(code) {
            Some(trap) => Ok(Ending::Trap(trap)),
            None => Err(format!("an unknown trap code {code}")),
        },
        Err(MainError::Run(RunError::Trapped(VmTrap::DivisionByZero))) => Ok(Ending::DivideByZero),
        Err(MainError::Run(RunError::Trapped(VmTrap::StackOverflow))) => Ok(Ending::Trap(LanguageTrap::StackOverflow)),
        Err(error) => Err(error.to_string()),
    };
    // The VM's memory and stack and the interpreter's limits are not the
    // same sizes, so running out of one is not a disagreement.
    let out_of_room = |ending: &Ending| {
        matches!(
            ending,
            Ending::Trap(LanguageTrap::OutOfMemory | LanguageTrap::StackOverflow)
        )
    };
    if out_of_room(&at_compile_time) || on_vm.as_ref().is_ok_and(out_of_room) {
        return ExitCode::SUCCESS;
    }
    if on_vm.as_ref() != Ok(&at_compile_time) {
        eprintln!("at compile time: {at_compile_time:?}\non the VM: {on_vm:?}");
        return ExitCode::from(DISAGREE);
    }
    if vm_text != comptime_text {
        eprintln!(
            "printed at compile time: {:?}\nprinted on the VM: {:?}",
            String::from_utf8_lossy(&comptime_text),
            String::from_utf8_lossy(&vm_text)
        );
        return ExitCode::from(DISAGREE);
    }
    let printed = String::from_utf8_lossy(&vm_text);
    if let Some(line) = printed.lines().find(|line| line.starts_with(MISMATCH)) {
        eprintln!("{line}");
        return ExitCode::from(WRONG_LENGTH);
    }
    ExitCode::SUCCESS
}

/// The generated program on standard input, compiled: the database, its
/// package and the linked image. `None` when it does not compile or link,
/// which only a plain generated case (`run`) counts as a bug.
fn compiled_input() -> Option<(Db, hex_lang::resolve::PackageId, Image)> {
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source).ok()?;
    let mut fs = MemoryFileSystem::new();
    fs.insert("fuzz.hxl", &source);
    let mut db = Db::new(Box::new(fs)).ok()?;
    let package = db.add_file("fuzz", "fuzz.hxl");
    let compiled = driver::compile(&mut db).ok()?;
    let image = Image::new(compiled).ok()?;
    Some((db, package, image))
}

/// A body case: bodies of the program on standard input, each changed in
/// one place (`bodies::mutate`), checked by the verifier and written as
/// code. Either may refuse a change; neither may panic, and code generation
/// may report an internal error only for a body the verifier refuses.
pub fn run_body(seed: u64) -> ExitCode {
    let Some((mut db, package, _)) = compiled_input() else { return ExitCode::SUCCESS };
    let roots = mono::roots(&mut db, package);
    let instances = mono::collect(&mut db, &roots).instances;
    if instances.is_empty() {
        return ExitCode::SUCCESS;
    }
    let mut rng = Rng::new(seed);
    for _ in 0..BODIES {
        let instance = *rng.pick(&instances);
        let body = db.inlined_body(instance);
        if body.broken.is_some() {
            continue;
        }
        let name = instance::show(&mut db, instance);
        for _ in 0..CHANGES {
            let mut changed = (*body).clone();
            let Some(change) = bodies::mutate(&mut rng, &mut db, &mut changed) else { continue };
            eprintln!("{name}: {change}");
            let refused = verify::verify(&mut db, &changed);
            let reported = probe::write_body(&mut db, package, instance, changed);
            let internal = reported.iter().find_map(|diagnostic| match diagnostic.kind {
                DiagnosticKind::Internal { what, .. } => Some(what),
                _ => None,
            });
            if let (true, Some(what)) = (refused.is_empty(), internal) {
                eprintln!("the verifier passes it, and code generation reports: {what}");
                return ExitCode::from(UNVERIFIED);
            }
        }
    }
    ExitCode::SUCCESS
}

/// A host case: the program on standard input runs its `main`, then the
/// host is called with arguments and memory no compiled program gives it
/// (`host::fuzz`). Nothing it does may panic.
pub fn run_host(seed: u64) -> ExitCode {
    let Some((_, _, image)) = compiled_input() else { return ExitCode::SUCCESS };
    let Ok(libraries) = Libraries::<host::State>::runtime() else { return ExitCode::SUCCESS };
    let program = image.program();
    let Ok(modules) = program.link(&libraries) else { return ExitCode::SUCCESS };
    let Some(mut runtime) = host::runtime(&modules, &image, &libraries, "fuzz") else {
        return ExitCode::SUCCESS;
    };
    host::fuzz(&mut Rng::new(seed), &mut runtime, &libraries);
    ExitCode::SUCCESS
}
