//! `hexc`: the command line of the compiler that writes C. It takes the name
//! `hex` once nothing needs the one for hex-vm.
//!
//! - `args`: what was asked for.
//! - `discover`: the package that a command works on.
//! - `load`: that package and all it depends on, by their manifests (`manifest`).
//! - `build`: from the checked program to a file that runs, through a C compiler.
//! - `report`: errors as the terminal shows them.
//!
//! It exits with 1 when the program has an error, and with 2 when it was called
//! wrongly. `hexc run` exits with what the program gives.

mod args;
mod build;
mod discover;
mod load;
mod manifest;
mod new;
mod report;
#[cfg(test)]
mod tests;

use std::{path::PathBuf, process::ExitCode};

use args::Command;

/// Why `hexc` stopped.
#[derive(Debug, thiserror::Error)]
pub enum Failure {
    #[error("there is no file `{}`", .0.display())]
    NoFile(PathBuf),
    #[error("`{}` is not a root file, a manifest, or a directory", .0.display())]
    NotAPackage(PathBuf),
    #[error("neither `{}` nor a directory above it has a manifest `name.toml` beside a root file `name.hxl`", .0.display())]
    NoPackage(PathBuf),
    #[error("`{}` has two packages, `{}` and `{}`; name the one to use", dir.display(), first.display(), second.display())]
    TwoPackages {
        dir: PathBuf,
        first: PathBuf,
        second: PathBuf,
    },
    #[error("`{}` cannot be a package, whose root file is `name.hxl` for a name that is no keyword", .0.display())]
    BadName(PathBuf),
    #[error("`{}` is there already", .0.display())]
    Exists(PathBuf),
    #[error("the manifest `{}`: {reason}", path.display())]
    Manifest { path: PathBuf, reason: String },
    #[error("`{}`: {reason}", path.display())]
    File { path: PathBuf, reason: String },
    #[error("`{}` has no `pub fn main`, so it is a library: `hexc check` checks it, and a program lists it as a dependency", .0.display())]
    Library(PathBuf),
    /// Errors in the program, as they are shown
    #[error("{0}")]
    Program(String),
    #[error("the package has no declaration `{0}`")]
    NoDeclaration(String),
    #[error("there is no C compiler: install clang or gcc, or name one in the variable `CC`")]
    NoCompiler,
    /// An error of the back end, or in what the program says of C
    #[error("the C compiler `{compiler}` refused `{}`:\n{output}", file.display())]
    Refused {
        compiler: String,
        file: PathBuf,
        output: String,
    },
}

fn main() -> ExitCode {
    let given: Vec<String> = std::env::args().skip(1).collect();
    let command = match args::parse(&given) {
        Ok(command) => command,
        Err(wrong) => {
            eprintln!("hexc: {wrong}\n\n{}", args::HELP);
            return ExitCode::from(2);
        }
    };
    match done(command) {
        Ok(code) => code,
        Err(failure) => {
            eprintln!("{failure}");
            ExitCode::FAILURE
        }
    }
}

/// The files of the package that call macros, after these ran, or only the declaration `only`.
fn expand(loaded: &mut load::Loaded, only: Option<String>) -> Result<String, Failure> {
    if let Some(name) = only {
        let found = loaded.db.expanded_item(loaded.package, &name);
        return found.map(|text| text + "\n").ok_or(Failure::NoDeclaration(name));
    }
    let files = loaded.db.expanded_files(loaded.package);
    let shown = files
        .iter()
        .map(|(path, text)| format!("// {}\n{}\n", path.display(), text.trim_end()));
    Ok(shown.collect::<Vec<_>>().join("\n"))
}

fn done(command: Command) -> Result<ExitCode, Failure> {
    match command {
        Command::Help => print!("{}", args::HELP),
        Command::New { path } => println!("made `{}`", new::package(&path)?.display()),
        Command::Check { path } => {
            let mut loaded = load::program(&discover::root(path.as_deref())?)?;
            eprint!("{}", report::checked(&mut loaded)?);
        }
        Command::Expand { path, only } => {
            let mut loaded = load::program(&discover::root(path.as_deref())?)?;
            print!("{}", expand(&mut loaded, only)?);
            // Errors are shown after it, since they may be in what was made.
            eprint!("{}", report::checked(&mut loaded)?);
        }
        Command::Build { path, release } => {
            println!(
                "built `{}`",
                build::program(&discover::root(path.as_deref())?, release)?.display()
            );
        }
        Command::Run { path, release, args } => {
            let built = build::program(&discover::root(path.as_deref())?, release)?;
            let status = std::process::Command::new(&built).args(args).status();
            let status = status.map_err(|error| Failure::File { path: built, reason: error.to_string() })?;
            // A program that a trap ended has no status of its own.
            return Ok(ExitCode::from(status.code().map_or(101, |code| code as u8)));
        }
    }
    Ok(ExitCode::SUCCESS)
}
