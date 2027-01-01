//! What `hexc` was asked to do.

use std::path::PathBuf;

use hex_compiler::config::Settings;

pub const HELP: &str = "\
hexc run [path] [--release] [-- arguments]   builds a program and runs it
hexc build [path] [--release]                builds a program
hexc check [path]                            only shows the errors of one
hexc expand [path] [--only name]             shows a package with its macros run
hexc shaders [path]                          writes the shaders of one as SPIR-V
hexc new <path>                              makes a new package
hexc <file.hxl>                              `hexc run` on the file

A path is a root file, a manifest, or a directory. Without one, the package is
that of the current directory, or of the nearest one above it. `--release` has the
C compiler optimize, which takes longer, and leaves out the shaders that report a check
that fails. The program is put in the directory `.hex` beside its root file.

Each command but `new` takes `--target name`, for the machine that the program is to run on:
`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `x86_64-windows`, `aarch64-windows`, or the
three instruction sets, `arm`, or `riscv32` with `none`, for a program without a system.
Without it, that is this machine. For any other, clang and lld are needed, and for Windows the library `kernel32` as
mingw-w64 has it. Such a program is put in a directory of the target's name in `.hex`. `run` is
only for this machine.

They also take `--cpu name`, for what every processor has that the program is to run on.
`--cpu native` is for this machine, and `--cpu x86-64-v3` for any with AVX2 and FMA.
Without it, a program runs on every processor with the instruction set. With it, one that lacks
something may end it at any point. For `arm` and `riscv32` it also says which floats there are:
`cortex-m3` has none, `cortex-m4` has `f32`, and `cortex-m7` has `f64` too.

And they take `--set game::NUM_THREADS=8`, any number of times. It gives a value to a constant
that is marked `#[config]`, before what the manifest of the package gives it.

`hexc expand` prints each file of the package that calls a macro, with what the calls gave
in their place. With `--only game::Health` it is that declaration alone, with what was made
for it. It is to be read: macros may use names that the package cannot.

`hexc shaders` writes a file for each shader that a constant of the package has, as
`.hex/shaders/game.BLUR.spv` for the constant `game::BLUR`, for the tools that Vulkan has. A
program needs none of them: its shaders are in it.
";

/// A package, and what it is for
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Package {
    pub path: Option<PathBuf>,
    /// The name of a target
    pub target: Option<String>,
    /// The name of a processor
    pub cpu: Option<String>,
    /// What each constant is to be
    pub settings: Settings,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    Help,
    New {
        path: PathBuf,
    },
    Check(Package),
    Expand {
        package: Package,
        /// The one declaration to print
        only: Option<String>,
    },
    Shaders(Package),
    Build {
        package: Package,
        release: bool,
    },
    Run {
        package: Package,
        release: bool,
        /// Those of the program
        args: Vec<String>,
    },
}

struct Flag {
    name: &'static str,
    /// Whether it may be there again, with another value.
    repeats: bool,
    /// What comes after it, for a message
    value: Option<&'static str>,
    commands: &'static [&'static str],
}

const FLAGS: &[Flag] = &[
    Flag {
        name: "--release",
        repeats: false,
        value: None,
        commands: &["run", "build"],
    },
    Flag {
        name: "--only",
        repeats: false,
        value: Some("the name of a declaration, as `game::Health`"),
        commands: &["expand"],
    },
    Flag {
        name: "--target",
        repeats: false,
        value: Some("the name of a target, as `x86_64-linux`"),
        commands: &["run", "build", "check", "expand", "shaders"],
    },
    Flag {
        name: "--cpu",
        repeats: false,
        value: Some("the name of a processor, as `native`"),
        commands: &["run", "build", "check", "expand", "shaders"],
    },
    Flag {
        name: "--set",
        repeats: true,
        value: Some("a constant and its value, as `game::NUM_THREADS=8`"),
        commands: &["run", "build", "check", "expand", "shaders"],
    },
];

/// The command that `given` says, or what is wrong with it.
pub fn parse(given: &[String]) -> Result<Command, String> {
    let (own, args) = match given.iter().position(|arg| arg == "--") {
        Some(at) => (&given[..at], given[(at + 1)..].to_vec()),
        None => (given, Vec::new()),
    };
    if own.is_empty() || own.iter().any(|arg| arg == "--help" || arg == "-h") {
        return Ok(Command::Help);
    }

    let mut words = Vec::new();
    let mut flags: Vec<(&Flag, Option<String>)> = Vec::new();
    let mut rest = own.iter();
    while let Some(word) = rest.next() {
        if !word.starts_with('-') {
            words.push(word.as_str());
            continue;
        }
        let flag = FLAGS.iter().find(|flag| flag.name == word);
        let flag = flag.ok_or_else(|| format!("there is no `{word}`"))?;
        if !flag.repeats && flags.iter().any(|(other, _)| other.name == flag.name) {
            return Err(format!("`{word}` is there twice"));
        }
        let value = match flag.value {
            Some(what) => Some(rest.next().ok_or_else(|| format!("`{word}` needs {what}"))?.clone()),
            None => None,
        };
        flags.push((flag, value));
    }

    let mut words = words.into_iter().peekable();
    let is_command = |word: &&str| !word.ends_with(".hxl") && !word.ends_with(".toml");
    let name = words.next_if(is_command).unwrap_or("run");
    let path = words.next().map(PathBuf::from);
    if let Some(more) = words.next() {
        return Err(format!("`{more}` is one argument too many"));
    }
    if !args.is_empty() && (name != "run") {
        return Err("only `run` has arguments for the program".to_string());
    }
    let is_known = matches!(name, "help" | "new" | "check" | "expand" | "shaders" | "build" | "run");
    if !is_known {
        return Err(format!("there is no command `{name}`"));
    }
    if let Some((flag, _)) = flags.iter().find(|(flag, _)| !flag.commands.contains(&name)) {
        return Err(format!("`{name}` has no `{}`", flag.name));
    }

    let mut settings = Settings::new();
    for (flag, value) in &flags {
        if let ("--set", Some(value)) = (flag.name, value) {
            let set = value.split_once('=').filter(|(name, _)| !name.is_empty());
            let (name, value) =
                set.ok_or_else(|| format!("`{value}` is no constant and its value, as `game::NUM_THREADS=8` is"))?;
            settings.insert(name.to_string(), value.to_string());
        }
    }
    let release = flags.iter().any(|(flag, _)| flag.name == "--release");
    let mut value = |name: &str| {
        let (_, value) = flags.iter_mut().find(|(flag, _)| flag.name == name)?;
        value.take()
    };
    let only = value("--only");
    let package = Package {
        path,
        target: value("--target"),
        cpu: value("--cpu"),
        settings,
    };
    Ok(match name {
        "check" => Command::Check(package),
        "expand" => Command::Expand { package, only },
        "shaders" => Command::Shaders(package),
        "build" => Command::Build { package, release },
        "run" => Command::Run { package, release, args },
        "new" => {
            let path = package.path.ok_or("`new` needs the path of the new package")?;
            Command::New { path }
        }
        _ => Command::Help,
    })
}
