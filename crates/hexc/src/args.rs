//! What `hexc` was asked to do.

use std::path::PathBuf;

pub const HELP: &str = "\
hexc run [path] [--release] [-- arguments]   builds a program and runs it
hexc build [path] [--release]                builds a program
hexc check [path]                            only shows the errors of one
hexc expand [path] [--only name]             shows a package with its macros run
hexc new <path>                              makes a new package
hexc <file.hxl>                              `hexc run` on the file

A path is a root file, a manifest, or a directory. Without one, the package is
that of the current directory, or of the nearest one above it. `--release` has the
C compiler optimize, which takes longer. The program is put in the directory
`.hex` beside its root file.

`hexc expand` prints each file of the package that calls a macro, with what the calls gave
in their place. With `--only game::Health` it is that declaration alone, with what was made
for it. It is to be read: macros may use names that the package cannot.
";

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    Help,
    New {
        path: PathBuf,
    },
    Check {
        path: Option<PathBuf>,
    },
    Expand {
        path: Option<PathBuf>,
        /// The one declaration to print
        only: Option<String>,
    },
    Build {
        path: Option<PathBuf>,
        release: bool,
    },
    Run {
        path: Option<PathBuf>,
        release: bool,
        /// Those of the program
        args: Vec<String>,
    },
}

/// The command that `given` says, or what is wrong with it.
pub fn parse(given: &[String]) -> Result<Command, String> {
    let (own, args) = match given.iter().position(|arg| arg == "--") {
        Some(at) => (&given[..at], given[(at + 1)..].to_vec()),
        None => (given, Vec::new()),
    };
    let release = own.iter().any(|arg| arg == "--release");
    let mut own: Vec<&String> = own.iter().filter(|arg| *arg != "--release").collect();
    let is_empty = own.is_empty() && !release;
    let mut only = None;
    if let Some(at) = own.iter().position(|arg| *arg == "--only") {
        if at + 1 == own.len() {
            return Err("`--only` needs the name of a declaration, as `game::Health`".to_string());
        }
        only = Some(own.remove(at + 1).clone());
        own.remove(at);
    }
    let mut words = own.into_iter().peekable();
    let is_command = |word: &&String| !word.ends_with(".hxl") && !word.ends_with(".toml");
    let name = words.next_if(|word| is_command(word)).map_or("run", String::as_str);
    if is_empty || matches!(name, "help" | "--help" | "-h") {
        return Ok(Command::Help);
    }
    let path = words.next().map(PathBuf::from);
    if let Some(more) = words.next() {
        return Err(format!("`{more}` is one argument too many"));
    }
    if let Some(flag) = path
        .as_ref()
        .and_then(|path| path.to_str())
        .filter(|path| path.starts_with('-'))
    {
        return Err(format!("there is no `{flag}`"));
    }
    if !args.is_empty() && (name != "run") {
        return Err("only `run` has arguments for the program".to_string());
    }
    if release && !matches!(name, "run" | "build") {
        return Err(format!("`{name}` has no `--release`"));
    }
    if only.is_some() && (name != "expand") {
        return Err(format!("`{name}` has no `--only`"));
    }
    match (name, path) {
        ("run", path) => Ok(Command::Run { path, release, args }),
        ("build", path) => Ok(Command::Build { path, release }),
        ("check", path) => Ok(Command::Check { path }),
        ("expand", path) => Ok(Command::Expand { path, only }),
        ("new", Some(path)) => Ok(Command::New { path }),
        ("new", None) => Err("`new` needs the path of the new package".to_string()),
        (other, _) => Err(format!("there is no command `{other}`")),
    }
}
