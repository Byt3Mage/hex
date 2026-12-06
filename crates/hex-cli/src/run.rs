//! Compiling, linking and running a program's `main`, on the VM or, to
//! compare, at compile time.

use std::path::{Path, PathBuf};

use hex_lang::{
    comptime::errors::ComptimeErrorKind,
    db::Db,
    driver::{self, evaluate, render},
    resolve::PackageId,
    sema::tables::traps::Trap as LanguageTrap,
    source::OsFileSystem,
};
use hex_runtime::{Config, Output, Runtime, vm};

use crate::{host, load, manifest};

/// Why `hex` stopped.
#[derive(Debug, thiserror::Error)]
pub enum Failure {
    #[error("no root file at `{}`", path.display())]
    NoRoot { path: PathBuf },
    #[error("`{}` cannot be a package: a root file is named `name.hxl`, where `name` is an identifier that is not a keyword", path.display())]
    BadName { path: PathBuf },
    #[error("`{}` is a second package named `{name}`", path.display())]
    SameName { name: String, path: PathBuf },
    #[error("`{from}` depends on `{}`, which depends on `{from}`", to.display())]
    Cycle { from: String, to: PathBuf },
    #[error("manifest `{}`: {reason}", path.display())]
    Manifest { path: PathBuf, reason: String },
    /// Compile errors, already rendered.
    #[error("{}", .0.join("\n"))]
    Compile(Vec<String>),
    #[error(transparent)]
    Link(#[from] driver::Error),
    #[error("`{package}` has no `pub fn main()` returning `void` or `int`")]
    NoMain { package: String },
    #[error(transparent)]
    Run(hex_runtime::Error),
    /// One of the language's own run-time checks failed.
    #[error("the program stopped: {0}")]
    Trap(&'static str),
    /// `main` could not run at compile time, or stopped there.
    #[error("at compile time: {0}")]
    Comptime(String),
    /// A `#[host]` function `hex` does not provide (`host`).
    #[error("`{name}` is declared `#[host]`, but `hex` has no host function of that name")]
    NoHostFunction { name: String },
    /// A `#[host]` function declared with other types than `hex`'s.
    #[error("`{name}` is declared `#[host]` with different parameter or result types than `hex`'s host function")]
    HostSignature { name: String },
}

/// Compiles the package named by `path`, its root file or its manifest,
/// with its dependencies, links it with `hex`'s host functions (`host`),
/// and runs its `main`, giving the result when `main` returns an `int`.
/// What it prints goes to `output` as it runs.
pub fn program(path: &Path, output: Output) -> Result<Option<i64>, Failure> {
    let Compiled { db: _, package: _, name, compiled } = compile(path)?;
    let host = host::module();
    check_host_imports(&compiled, &host)?;
    let host_module = host.module().expect("`hex`'s host module verifies");
    let program = compiled.program();
    let modules = program.link(&[host_module])?;
    let mut runtime = Runtime::new(modules.view(), Config::default(), &compiled.shapes, &host)?;
    runtime.set_output(output);
    // `main` returns an `int` or nothing.
    if let Ok(main) = runtime.function::<(), i64>(&name, "main") {
        return Ok(Some(runtime.call(&mut (), main, ())?));
    }
    match runtime.function::<(), ()>(&name, "main") {
        Ok(main) => {
            runtime.call(&mut (), main, ())?;
            Ok(None)
        }
        Err(_) => Err(Failure::NoMain { package: name }),
    }
}

/// Checks that every `#[host]` function the program declares is one of
/// `host`'s, with the same signature, so a missing one is reported by name
/// rather than by the linker's import number.
fn check_host_imports(compiled: &driver::Package, host: &hex_runtime::host::HostModule<()>) -> Result<(), Failure> {
    let exports = host.raw().exports;
    let imports = compiled.modules.iter().flat_map(|module| &module.imports);
    for import in imports.filter(|import| import.module == hex_runtime::host::NAME) {
        let name = import.name.clone();
        match exports.iter().find(|export| export.name == import.name) {
            None => return Err(Failure::NoHostFunction { name }),
            Some(export) if export.sig != import.sig => return Err(Failure::HostSignature { name }),
            Some(_) => {}
        }
    }
    Ok(())
}

/// The steps the compile-time interpreter may take running `main`, enough
/// for the examples and far more than any constant needs.
const COMPTIME_STEPS: u64 = 1_000_000_000;

/// `program`, with `main` run by the compiler's compile-time interpreter
/// in place of the VM. The two must agree; tests compare them. What it
/// prints goes to `output` once it stops.
pub fn at_compile_time(path: &Path, mut output: Output) -> Result<Option<i64>, Failure> {
    let Compiled { mut db, package, .. } = compile(path)?;
    match evaluate::at_compile_time(&mut db, package, "main", COMPTIME_STEPS) {
        Ok(finished) => {
            output(&finished.output);
            Ok(finished.value)
        }
        Err(stopped) => {
            output(&stopped.output);
            Err(match stopped.kind {
                // A language trap reads as it does on the VM.
                Some(ComptimeErrorKind::Trap(trap)) => Failure::Trap(trap.message()),
                _ => Failure::Comptime(stopped.message),
            })
        }
    }
}

impl From<hex_runtime::Error> for Failure {
    /// A language trap, raised as a `THROW` no handler caught, by its
    /// message; anything else as the runtime says it.
    fn from(error: hex_runtime::Error) -> Failure {
        if let hex_runtime::Error::Trapped(vm::Trap::UncaughtThrow(code)) = error
            && let Some(trap) = LanguageTrap::from_code(code)
        {
            return Failure::Trap(trap.message());
        }
        Failure::Run(error)
    }
}

/// A program compiled: its database, the package named on the command line
/// and that package's name, and the compiled modules.
struct Compiled {
    db: Db,
    package: PackageId,
    name: String,
    compiled: driver::Package,
}

/// Loads and compiles the package named by `path`, its root file or its
/// manifest, with its dependencies.
fn compile(path: &Path) -> Result<Compiled, Failure> {
    let root = match path.extension().and_then(|e| e.to_str()) {
        Some("toml") => path.with_extension("hxl"),
        _ => path.to_path_buf(),
    };
    // The manifest named on the command line must exist.
    if (path != root) && !manifest::of(&root).exists() {
        return Err(Failure::Manifest {
            path: path.to_path_buf(),
            reason: "not found".to_string(),
        });
    }
    let mut db = Db::new(Box::new(OsFileSystem));
    let package = load::package(&mut db, &root)?;
    let name = db.name(db.package(package).name).to_string();
    let compiled = driver::compile(&mut db)
        .map_err(|diagnostics| Failure::Compile(diagnostics.iter().map(|d| render(&db, d)).collect()))?;
    Ok(Compiled { db, package, name, compiled })
}
