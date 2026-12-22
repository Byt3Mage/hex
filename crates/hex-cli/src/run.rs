//! Compiling, linking and running a program's `main`, on the VM or, to
//! compare, at compile time.

use std::path::{Path, PathBuf};

use hex_lang::{
    comptime::errors::ComptimeErrorKind,
    db::Db,
    driver::{self, evaluate, render},
    fx::HashMap,
    resolve::PackageId,
    sema::tables::traps::Trap as LanguageTrap,
    source::OsFileSystem,
};
use hex_link::{Image, LinkError, Unit};
use hex_runtime::{
    Config, Runtime, State,
    library::{Builder, Libraries, LibraryError},
    vm,
};

use crate::{
    cache::{self, Cache},
    load, manifest,
    time::Time,
};

/// Why `hex` stopped.
#[derive(Debug, thiserror::Error)]
pub enum Failure {
    #[error("no root file at `{}`", path.display())]
    NoRoot { path: PathBuf },
    #[error("`{}` is not a root file, a manifest or a directory", path.display())]
    NotAPackage { path: PathBuf },
    #[error("no package found from `{}`: {reason}", start.display())]
    NoPackage { start: PathBuf, reason: String },
    #[error("`{}` holds two packages, `{}` and `{}`; name the one to use", dir.display(), first.display(), second.display())]
    TwoPackages {
        dir: PathBuf,
        first: PathBuf,
        second: PathBuf,
    },
    #[error("`{name}` cannot name a package: a package's name is an identifier that is not a keyword")]
    BadPackageName { name: String },
    #[error("`{}` already exists", path.display())]
    Exists { path: PathBuf },
    #[error("writing `{}`: {reason}", path.display())]
    Write { path: PathBuf, reason: String },
    #[error("`{}` cannot be a package: a root file is named `name.hxl`, where `name` is an identifier that is not a keyword", path.display())]
    BadName { path: PathBuf },
    #[error("`{}` is a second package named `{name}`", path.display())]
    SameName { name: String, path: PathBuf },
    #[error("`{from}` depends on `{}`, which depends on `{from}`", to.display())]
    Cycle { from: String, to: PathBuf },
    #[error("manifest `{}`: {reason}", path.display())]
    Manifest { path: PathBuf, reason: String },
    #[error("library file `{}`: {reason}", path.display())]
    LibraryFile { path: PathBuf, reason: String },
    /// Compile errors, already rendered.
    #[error("{}", .0.join("\n"))]
    Compile(Vec<String>),
    #[error(transparent)]
    Link(#[from] LinkError),
    /// `hex`'s own libraries could not be installed.
    #[error("installing `hex`'s libraries: {0}")]
    Libraries(String),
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
fn libraries<S: State + 'static>() -> Result<Libraries<S>, Failure> {
    Builder::new()
        .with::<Time>()
        .build()
        .map_err(|error: LibraryError| Failure::Libraries(error.to_string()))
}

/// Compiles the package named by `path`, its root file or its manifest,
/// with its dependencies, links it with `hex`'s libraries (`libraries`),
/// and runs its `main`, giving the result when `main` returns an `int`.
/// What it prints goes to `output` as it runs.
pub fn program<S: State<Suspend = !> + 'static>(
    path: &Path,
    output: &mut S,
    cache: Cache,
) -> Result<Option<i64>, Failure> {
    let libraries = libraries::<S>()?;
    let Compiled { name, units, .. } = compile(path, &libraries, cache)?;
    let image = Image::new(units)?;
    let program = image.program();
    let modules = program.link(&libraries)?;
    let mut runtime = Runtime::new(modules.view(), Config::default(), image.shapes(), &libraries)?;
    // `main` returns an `int` or nothing.
    if let Ok(main) = runtime.function::<(), i64>(&name, "main") {
        return Ok(Some(runtime.call(output, main, ())?.value()));
    }
    match runtime.function::<(), ()>(&name, "main") {
        Ok(main) => {
            runtime.call(output, main, ())?.value();
            Ok(None)
        }
        Err(_) => Err(Failure::NoMain { package: name }),
    }
}

/// Compiles the package named by `path`, its root file or its manifest,
/// with its dependencies, giving its name. Every error is reported,
/// including those found only once the instances of generic code are
/// made, so the code of each package is generated too, and kept in the
/// cache with `cache` on.
pub fn check(path: &Path, cache: Cache) -> Result<String, Failure> {
    let Compiled { name, .. } = compile(path, &libraries::<()>()?, cache)?;
    Ok(name)
}

/// `check`, then links the program with `hex`'s libraries, as `program`
/// does before running it, giving the package's name.
pub fn build(path: &Path, cache: Cache) -> Result<String, Failure> {
    let libraries = libraries::<()>()?;
    let Compiled { name, units, .. } = compile(path, &libraries, cache)?;
    let image = Image::new(units)?;
    image.program().link(&libraries)?;
    Ok(name)
}

/// The steps the compile-time interpreter may take running `main`, enough
/// for the examples and far more than any constant needs.
const COMPTIME_STEPS: u64 = 1_000_000_000;

/// `program`, with `main` run by the compiler's compile-time interpreter
/// in place of the VM. The two must agree; tests compare them. What it
/// prints goes to `output` once it stops.
pub fn at_compile_time<S: State + 'static>(path: &Path, output: &mut S, cache: Cache) -> Result<Option<i64>, Failure> {
    let Compiled { mut db, package, .. } = compile(path, &libraries::<S>()?, cache)?;
    match evaluate::at_compile_time(&mut db, package, "main", &[], COMPTIME_STEPS) {
        Ok(finished) => {
            output.write(&finished.output);
            Ok(finished.value)
        }
        Err(stopped) => {
            output.write(&stopped.output);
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

/// Compiles the package whose root file is `path`, with its dependencies,
/// and writes its library file beside the root file (spec 12.2.5), giving
/// the file's path.
pub fn library(path: &Path, cache: Cache) -> Result<PathBuf, Failure> {
    let Compiled { mut db, package, units, packages, .. } = compile(path, &libraries::<()>()?, cache)?;
    let unit = packages
        .iter()
        .zip(units)
        .find_map(|(&compiled, unit)| (compiled == package).then_some(unit))
        .expect("the root package is compiled");
    let file = driver::library::library_file(&mut db, package, unit);
    let out = db.package(package).root.with_extension(driver::library::EXTENSION);
    let failed = |reason: String| Failure::LibraryFile { path: out.clone(), reason };
    let bytes = file.encode().map_err(|error| failed(error.to_string()))?;
    std::fs::write(&out, bytes).map_err(|error| failed(error.to_string()))?;
    Ok(out)
}

/// A program compiled: its database, the package named on the command line
/// and that package's name, and the units of its packages, each beside the
/// package it is the unit of.
struct Compiled {
    db: Db,
    package: PackageId,
    name: String,
    packages: Vec<PackageId>,
    units: Vec<Unit>,
}

/// Loads and compiles the package named by `path`, its root file or its
/// manifest, with its dependencies and the packages of `libraries`, which
/// every package can name. A package from a library file whose unit still
/// fits is linked from it; with `cache` on, so is any package whose unit
/// the cache keeps and still fits, and every package compiled is kept
/// there (spec 12.2.6 to 12.2.8).
fn compile<S: State>(path: &Path, libraries: &Libraries<S>, cache: Cache) -> Result<Compiled, Failure> {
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
    let mut db = Db::new(Box::new(OsFileSystem))
        .map_err(|errors| Failure::Compile(errors.iter().map(|error| error.kind.to_string()).collect()))?;
    // Added first, so a program's package of the same name is a second
    // package of that name (`load`).
    for library in libraries.packages() {
        db.add_library(library.name, library.files)
            .map_err(|error| Failure::Libraries(error.to_string()))?;
    }
    let loaded = load::package(&mut db, &root)?;
    let package = loaded.package;
    let name = db.name(db.package(package).name).to_string();

    let mut prebuilt = HashMap::default();
    for (library, file) in loaded.libraries {
        if driver::library::fits(&mut db, library, &file) {
            prebuilt.insert(library, file.unit);
        }
    }
    let core = db.core_package();
    let packages: Vec<PackageId> = db.packages().filter(|&p| p != core).collect();
    let dir = (cache == Cache::Beside).then(|| cache::Dir::beside(&root));
    if let Some(dir) = &dir {
        for &p in &packages {
            if prebuilt.contains_key(&p) {
                continue;
            }
            if let Some(file) = dir.read(db.name(db.package(p).name))
                && driver::library::fits(&mut db, p, &file)
            {
                prebuilt.insert(p, file.unit);
            }
        }
    }
    let built: Vec<bool> = packages.iter().map(|p| !prebuilt.contains_key(p)).collect();
    let units = driver::compile_with(&mut db, prebuilt)
        .map_err(|diagnostics| Failure::Compile(diagnostics.iter().map(|d| render(&db, d)).collect()))?;
    if let Some(dir) = &dir {
        for ((&p, unit), built) in packages.iter().zip(&units).zip(built) {
            if built {
                dir.write(&driver::library::library_file(&mut db, p, unit.clone()));
            }
        }
    }
    Ok(Compiled { db, package, name, packages, units })
}
