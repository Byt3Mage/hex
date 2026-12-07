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
use hex_runtime::{
    Config, Output, Runtime,
    library::{Builder, Libraries},
    vm,
};

use crate::{load, manifest, time::Time};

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
}

/// The libraries `hex` installs for every program: `time`.
fn libraries() -> Libraries<()> {
    Builder::new()
        .with::<Time>()
        .build()
        .expect("`hex`'s libraries have names of their own")
}

/// Compiles the package named by `path`, its root file or its manifest,
/// with its dependencies, links it with `hex`'s libraries (`libraries`),
/// and runs its `main`, giving the result when `main` returns an `int`.
/// What it prints goes to `output` as it runs.
pub fn program(path: &Path, output: Output) -> Result<Option<i64>, Failure> {
    let libraries = libraries();
    let Compiled { db: _, package: _, name, compiled } = compile(path, &libraries)?;
    let program = compiled.program();
    let modules = program.link(&libraries)?;
    let mut runtime = Runtime::new(modules.view(), Config::default(), &compiled.shapes, &libraries)?;
    runtime.set_output(output);
    // `entry` returns an `int` or nothing.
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

/// The steps the compile-time interpreter may take running `main`, enough
/// for the examples and far more than any constant needs.
const COMPTIME_STEPS: u64 = 1_000_000_000;

/// `program`, with `main` run by the compiler's compile-time interpreter
/// in place of the VM. The two must agree; tests compare them. What it
/// prints goes to `output` once it stops.
pub fn at_compile_time(path: &Path, mut output: Output) -> Result<Option<i64>, Failure> {
    let Compiled { mut db, package, .. } = compile(path, &libraries())?;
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
/// manifest, with its dependencies and the packages of `libraries`, which
/// every package can name.
fn compile(path: &Path, libraries: &Libraries<()>) -> Result<Compiled, Failure> {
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
    // Added first, so a program's package of the same name is a second
    // package of that name (`load`).
    for library in libraries.packages() {
        db.add_library(library.name, library.files)
            .expect("`hex`'s libraries have names of their own");
    }
    let package = load::package(&mut db, &root)?;
    let name = db.name(db.package(package).name).to_string();
    let compiled = driver::compile(&mut db)
        .map_err(|diagnostics| Failure::Compile(diagnostics.iter().map(|d| render(&db, d)).collect()))?;
    Ok(Compiled { db, package, name, compiled })
}
