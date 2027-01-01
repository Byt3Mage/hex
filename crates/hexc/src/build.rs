//! Building a program: C from the compiler, and from that a file that runs, through
//! a C compiler on this machine. What C calls on its own (`Written::routines`) is always
//! optimized, so it is a file for itself, and is there for builds of both kinds.

use std::{
    collections::{BTreeSet, HashMap},
    ffi::OsString,
    fs, io,
    path::{Path, PathBuf},
    process::Command,
};

use hex_compiler::{
    c::{self, Fault, FaultKind, Written},
    db::Db,
    target::{Os, Target},
};

use crate::{
    Failure,
    load::{self, Loaded},
    report,
};

/// Clang comes first: it makes more of the code that checks indexes and sums. It is also the only
/// one that makes programs for other machines.
const COMPILERS: &[&str] = &["clang", "gcc", "cc"];

/// Builds the program `loaded`, whose root file is `root`, and gives the file to run. Its
/// warnings and notes are shown.
pub fn program(root: &Path, mut loaded: Loaded, release: bool) -> Result<PathBuf, Failure> {
    loaded.db.is_debug = !release;
    eprint!("{}", report::checked(&mut loaded)?);
    let program = loaded
        .db
        .program(loaded.package)
        .map_err(|errors| Failure::Program(report::shown(&loaded.db, &errors)))?;
    let target = loaded.db.target();
    if program.start.is_none() && !exports(&mut loaded, c::entry(target)) {
        return Err(Failure::Library(root.to_path_buf()));
    }
    let Written { text, links, routines } = c::write(&mut loaded.db, &program).map_err(|faults| {
        let lines: Vec<String> = faults.iter().map(shown).collect();
        Failure::Program(lines.join("\n"))
    })?;

    let name = load::name(root)?;
    let all = root.with_file_name("").join(".hex");
    let all = if target.is_host() { all } else { all.join(target.name()) };
    let dir = all.join(if release { "release" } else { "debug" });
    fs::create_dir_all(&dir).map_err(|error| failed(&dir, &error))?;
    let compiler = compiler(target)?;

    let object = all.join("routines.o");
    let is_new = compiler.made(
        &loaded.db,
        &Made {
            text: &routines,
            source: &all.join("routines.c"),
            built: &object,
            flags: c::ROUTINE_FLAGS,
            others: &[],
        },
    )?;
    let built = dir.join(if target.os == Os::Windows { format!("{name}.exe") } else { name });
    if is_new {
        let _ = fs::remove_file(&built);
    }
    let level = if release { "-O3" } else { "-O0" };
    let mut others = vec![object.into_os_string()];
    others.extend(self::links(&links, &loaded.links).into_iter().map(OsString::from));
    compiler.made(
        &loaded.db,
        &Made {
            text: &text,
            source: &built.with_extension("c"),
            built: &built,
            flags: &[c::link_flags(target, &links), compiler.link_flags, &[level]].concat(),
            others: &others,
        },
    )?;
    Ok(built)
}

/// Writes a file for each shader that a constant of the package `root` has, and gives their paths.
pub fn shaders(root: &Path, loaded: &Loaded) -> Result<Vec<PathBuf>, Failure> {
    let dir = root.with_file_name("").join(".hex").join("shaders");
    fs::create_dir_all(&dir).map_err(|error| failed(&dir, &error))?;
    let own = format!("{}::", load::name(root)?);
    let mut paths: Vec<PathBuf> = Vec::new();
    for shader in loaded
        .db
        .shaders()
        .iter()
        .filter(|shader| shader.name.starts_with(&own))
    {
        let name = shader.name.replace("::", ".");
        let mut path = dir.join(format!("{name}.spv"));
        // A constant may have several, as an array of them does.
        let mut number = 1;
        while paths.contains(&path) {
            number += 1;
            path = dir.join(format!("{name}.{number}.spv"));
        }
        let bytes: Vec<u8> = shader.words.iter().flat_map(|word| word.to_le_bytes()).collect();
        fs::write(&path, bytes).map_err(|error| failed(&path, &error))?;
        paths.push(path);
    }
    Ok(paths)
}

struct Compiler {
    path: PathBuf,
    /// What it is told for every file
    flags: Vec<String>,
    /// What it is told too when it links, beside what every compiler is
    link_flags: &'static [&'static str],
}

/// One file of C, and what is made from it
struct Made<'a> {
    text: &'a str,
    /// Where the text goes.
    source: &'a Path,
    built: &'a Path,
    flags: &'a [&'a str],
    /// What is after the source on the command line
    others: &'a [OsString],
}

impl Compiler {
    /// Makes `made`. When it is from the same already, it stays, and this gives `false`. The first
    /// line of the source says how it was made.
    fn made(&self, db: &Db, made: &Made) -> Result<bool, Failure> {
        let mut command = Command::new(&self.path);
        command.args(&self.flags).args(made.flags).arg(made.source);
        command.arg("-o").arg(made.built).args(made.others);
        let whole = format!("// {}\n{}", format!("{command:?}").replace('\n', " "), made.text);
        if made.built.exists() && fs::read_to_string(made.source).is_ok_and(|old| old == whole) {
            return Ok(false);
        }
        let _ = fs::remove_file(made.built);
        fs::write(made.source, whole).map_err(|error| failed(made.source, &error))?;
        let output = command.output().map_err(|error| match error.kind() {
            io::ErrorKind::NotFound => Failure::NoCompiler,
            _ => failed(&self.path, &error),
        })?;
        if output.status.success() {
            return Ok(true);
        }
        let output = String::from_utf8_lossy(&output.stderr).into_owned();
        Err(match report::of_assembler(db, &output) {
            Some(shown) => Failure::Program(shown),
            None => Failure::Refused {
                compiler: self.path.display().to_string(),
                file: made.source.to_path_buf(),
                output,
            },
        })
    }
}

/// The compiler that `CC` names, or the first of `COMPILERS` that is there and makes programs for
/// `target`.
fn compiler(target: Target) -> Result<Compiler, Failure> {
    let named = std::env::var_os("CC").filter(|name| !name.is_empty());
    let path = match named {
        Some(named) => PathBuf::from(named),
        None if target.is_host() => found(COMPILERS).ok_or(Failure::NoCompiler)?,
        None => found(&["clang"]).ok_or_else(|| Failure::NoClang(target.name()))?,
    };
    let mut flags = c::flags(target);
    // A gcc is made for one target, which nothing has to tell it.
    let is_clang = path
        .file_name()
        .is_some_and(|name| name.to_string_lossy().contains("clang"));
    let is_told = is_clang && !target.is_host();
    if is_told {
        flags.push(format!("--target={}", c::triple(target)));
    }
    let link_flags: &[&str] = if is_told { &["-fuse-ld=lld"] } else { &[] };
    Ok(Compiler { path, flags, link_flags })
}

/// The first of the programs `names` that is there
fn found(names: &[&str]) -> Option<PathBuf> {
    let folders = std::env::var_os("PATH").unwrap_or_default();
    let folders: Vec<PathBuf> = std::env::split_paths(&folders).collect();
    let of_name = |name: &&str| {
        let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
        folders
            .iter()
            .map(|folder| folder.join(&file))
            .find(|path| path.is_file())
    };
    names.iter().find_map(of_name)
}

fn shown(Fault { kind, what, within }: &Fault) -> String {
    match kind {
        FaultKind::Wrong => format!("error: {what}, in {within}"),
        FaultKind::Missing => format!("error: {what} is not supported yet, in {within}"),
        FaultKind::Mistake => format!(
            "compiler bug: {what}, in {within}\n\
             The last check found this, and the program is not built. Your code may be right."
        ),
    }
}

/// Whether the root package gives something the symbol `name`, as one that begins without a
/// library does.
fn exports(loaded: &mut Loaded, name: &str) -> bool {
    let items = loaded.db.package_items(loaded.package);
    let mut names = items.defs.iter().map(|&def| loaded.db.attr_text(def, "export_name"));
    names.any(|own| own.as_deref() == Some(name))
}

/// The libraries `used`, as the names that they have on this system.
fn links(used: &BTreeSet<String>, names: &HashMap<String, String>) -> Vec<String> {
    used.iter()
        .map(|name| format!("-l{}", names.get(name).unwrap_or(name)))
        .collect()
}

fn failed(path: &Path, error: &io::Error) -> Failure {
    Failure::File {
        path: path.to_path_buf(),
        reason: error.to_string(),
    }
}
