//! The command line: what `hex` was asked to do, read from its arguments,
//! and the help text for each command.
//!
//! ```text
//! hex new <path>                     a new package at <path>
//! hex run [path] [--comptime] [--no-cache]
//! hex check [path] [--no-cache]
//! hex build [path] [--lib] [--no-cache]
//! hex help [command]
//! hex --version
//! hex <file.hxl | file.toml> [--comptime] [--no-cache]
//!                                    `hex run` on that file
//! ```
//!
//! Flags may come before or after the path, and `--no-cache` before the
//! command too. `--help` or `-h` after a command asks for that command's
//! help.

use std::path::PathBuf;

use crate::cache::Cache;

/// What `hex` was asked to do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// `hex new path`: a new package whose root file is `path/name.hxl`,
    /// where `name` is the last part of `path`.
    New { path: PathBuf },
    /// `hex run`: compiles the package and runs its `main`, on the VM or,
    /// with `--comptime`, in the compile-time interpreter.
    Run {
        path: Option<PathBuf>,
        comptime: bool,
        cache: Cache,
    },
    /// `hex check`: compiles the package and reports its errors.
    Check { path: Option<PathBuf>, cache: Cache },
    /// `hex build`: compiles and links the package, or with `--lib` writes
    /// its library file instead.
    Build {
        path: Option<PathBuf>,
        lib: bool,
        cache: Cache,
    },
    /// `hex help`, `hex --help`, or `--help` after a command.
    Help { topic: Option<Topic> },
    /// `hex --version`.
    Version,
}

/// A command with help of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Topic {
    New,
    Run,
    Check,
    Build,
}

impl Topic {
    fn named(name: &str) -> Option<Topic> {
        Some(match name {
            "new" => Topic::New,
            "run" => Topic::Run,
            "check" => Topic::Check,
            "build" => Topic::Build,
            _ => return None,
        })
    }

    fn name(self) -> &'static str {
        match self {
            Topic::New => "new",
            Topic::Run => "run",
            Topic::Check => "check",
            Topic::Build => "build",
        }
    }

    /// The help text of the command.
    pub fn help(self) -> &'static str {
        match self {
            Topic::New => NEW_HELP,
            Topic::Run => RUN_HELP,
            Topic::Check => CHECK_HELP,
            Topic::Build => BUILD_HELP,
        }
    }
}

/// Arguments `hex` cannot act on, and why.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("{0}")]
pub struct Misuse(pub String);

/// The flags a command takes.
#[derive(Clone, Copy, Default)]
struct Flags {
    comptime: bool,
    no_cache: bool,
    lib: bool,
}

/// What `args`, the arguments after the program's name, ask for.
pub fn parse(args: &[String]) -> Result<Command, Misuse> {
    let Some((first, rest)) = args.split_first() else {
        return Err(Misuse("no command given".to_string()));
    };
    match first.as_str() {
        "--help" | "-h" => no_more(rest, "--help").map(|()| Command::Help { topic: None }),
        "--version" | "-V" => no_more(rest, "--version").map(|()| Command::Version),
        "help" => match rest {
            [] => Ok(Command::Help { topic: None }),
            [name] => match Topic::named(name) {
                Some(topic) => Ok(Command::Help { topic: Some(topic) }),
                None => Err(Misuse(format!("there is no command `{name}`"))),
            },
            _ => Err(Misuse("`help` takes at most one command".to_string())),
        },
        // `hex --no-cache build` is `hex build --no-cache`.
        "--no-cache" if rest.first().is_some_and(|next| Topic::named(next).is_some()) => {
            let mut moved = rest.to_vec();
            moved.push(first.clone());
            parse(&moved)
        }
        "new" => command(Topic::New, rest),
        "run" => command(Topic::Run, rest),
        "check" => command(Topic::Check, rest),
        "build" => command(Topic::Build, rest),
        // `hex game.hxl` and `hex --comptime game.hxl` are `hex run`.
        other if names_file(other) || matches!(other, "--comptime" | "--no-cache") => command(Topic::Run, args),
        other if other.starts_with('-') => Err(Misuse(format!("`hex` takes no flag `{other}` before a command"))),
        other => Err(Misuse(format!("there is no command `{other}`"))),
    }
}

/// Whether `arg` names a root file or a manifest by its extension.
fn names_file(arg: &str) -> bool {
    arg.ends_with(".hxl") || arg.ends_with(".toml")
}

/// Refuses anything in `rest` after `flag`, which stands alone.
fn no_more(rest: &[String], flag: &str) -> Result<(), Misuse> {
    match rest.first() {
        None => Ok(()),
        Some(extra) => Err(Misuse(format!("`{flag}` takes nothing after it, not `{extra}`"))),
    }
}

/// The command `topic` with the arguments after its name.
fn command(topic: Topic, args: &[String]) -> Result<Command, Misuse> {
    let name = topic.name();
    let mut flags = Flags::default();
    let mut path: Option<PathBuf> = None;
    for arg in args {
        match arg.as_str() {
            "--help" | "-h" => return Ok(Command::Help { topic: Some(topic) }),
            "--comptime" if topic == Topic::Run => flags.comptime = true,
            "--no-cache" if topic != Topic::New => flags.no_cache = true,
            "--lib" if topic == Topic::Build => flags.lib = true,
            flag if flag.starts_with('-') => return Err(Misuse(format!("`{name}` takes no flag `{flag}`"))),
            given => match path {
                None => path = Some(PathBuf::from(given)),
                Some(_) => {
                    return Err(Misuse(format!(
                        "`{name}` takes at most one path, and `{given}` is a second"
                    )));
                }
            },
        }
    }
    let cache = match flags.no_cache {
        true => Cache::Off,
        false => Cache::Beside,
    };
    Ok(match topic {
        Topic::New => match path {
            Some(path) => Command::New { path },
            None => return Err(Misuse("`new` needs the path of the package to make".to_string())),
        },
        Topic::Run => Command::Run { path, comptime: flags.comptime, cache },
        Topic::Check => Command::Check { path, cache },
        Topic::Build => Command::Build { path, lib: flags.lib, cache },
    })
}

/// What `hex help` prints.
pub const HELP: &str = "\
hex: the Hexlang compiler

usage: hex <command> [arguments]

commands:
  new <path>      make a new package at <path>
  run [path]      compile the package and run its `main`
  check [path]    compile the package and report its errors
  build [path]    compile and link the package, or with --lib write its library file
  help [command]  show this help, or a command's

`hex <file.hxl>` is `hex run <file.hxl>`.

Without a path, a command works on the package of the current directory:
the directory, or the nearest directory above it, that holds a manifest
`name.toml` beside a root file `name.hxl`. A path may name a root file, a
manifest, or a directory to start that search from.

exit codes: 0 done, 1 the program did not compile or stopped with an
error, 2 hex was called wrongly, 3 hex itself crashed";

const NEW_HELP: &str = "\
usage: hex new <path>

Makes the directory <path> holding a new package named after its last
part: the root file `name.hxl`, with a `main` that prints a greeting, the
manifest `name.toml`, with no dependencies, and a `.gitignore` that leaves
out the build cache `.hex`. The directory must not exist, and the name
must be an identifier that is not a keyword.";

const RUN_HELP: &str = "\
usage: hex run [path] [--comptime] [--no-cache]

Compiles the package and its dependencies, links them, and runs the
package's `pub fn main()`, which returns `void` or `int`. What `main`
prints goes to standard output, followed by its `int` result.

  --comptime  run `main` in the compiler's compile-time interpreter
              instead of the VM; the two give the same result
  --no-cache  compile every package, neither reading nor writing the build
              cache `.hex` beside the root file";

const CHECK_HELP: &str = "\
usage: hex check [path] [--no-cache]

Compiles the package and its dependencies and reports every error, without
linking or running anything. Packages whose sources and dependencies have
not changed since they were kept in the build cache are not compiled again.

  --no-cache  compile every package, neither reading nor writing the build
              cache";

const BUILD_HELP: &str = "\
usage: hex build [path] [--lib] [--no-cache]

Compiles the package and its dependencies, keeps every package's unit in
the build cache, and links the program with hex's libraries, reporting
what does not link.

  --lib       write the package's library file, `name.hxlib`, beside its
              root file, for other programs to depend on, in place of
              linking: a library may need natives or syscalls that only the
              program using it supplies
  --no-cache  compile every package, neither reading nor writing the build
              cache";
