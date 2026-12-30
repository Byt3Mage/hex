//! Building a program: C from the compiler, and from that a file that runs, through
//! the C compiler of this machine.

use std::{
    collections::{BTreeSet, HashMap},
    fs, io,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use hex_compiler::c::{self, Fault, FaultKind, Written};

use crate::{
    Failure,
    load::{self, Loaded},
    report,
};

/// Clang comes first: it makes more of the code that checks indexes and sums.
const COMPILERS: &[&str] = &["clang", "gcc", "cc"];

/// Builds the program whose root file is `root`, and gives the file to run. Its
/// warnings and notes are shown.
pub fn program(root: &Path, release: bool) -> Result<PathBuf, Failure> {
    let mut loaded = load::program(root)?;
    eprint!("{}", report::checked(&mut loaded)?);
    let program = loaded
        .db
        .program(loaded.package)
        .map_err(|errors| Failure::Program(report::shown(&loaded.db, &errors)))?;
    if program.start.is_none() && !exports(&mut loaded, "main") {
        return Err(Failure::Library(root.to_path_buf()));
    }
    let Written { text, links } = c::write(&mut loaded.db, &program).map_err(|faults| {
        let lines: Vec<String> = faults.iter().map(shown).collect();
        Failure::Program(lines.join("\n"))
    })?;

    let name = load::name(root)?;
    let dir = root
        .with_file_name("")
        .join(".hex")
        .join(if release { "release" } else { "debug" });
    fs::create_dir_all(&dir).map_err(|error| failed(&dir, &error))?;
    let source = dir.join(format!("{name}.c"));
    let built = dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));

    let mut flags: Vec<String> = c::FLAGS.iter().map(|flag| flag.to_string()).collect();
    flags.push(if release { "-O2" } else { "-O0" }.to_string());
    let links = self::links(&links, &loaded.links);
    // What the file was built from, to leave it when nothing changed
    let whole = format!("// {} {}\n{text}", flags.join(" "), links.join(" "));
    if built.exists() && fs::read_to_string(&source).is_ok_and(|old| old == whole) {
        return Ok(built);
    }
    let _ = fs::remove_file(&built);
    fs::write(&source, whole).map_err(|error| failed(&source, &error))?;
    let (compiler, output) = compile(&flags, &source, &built, &links)?;
    if output.status.success() {
        return Ok(built);
    }
    let output = String::from_utf8_lossy(&output.stderr).into_owned();
    match report::of_assembler(&loaded.db, &output) {
        Some(shown) => Err(Failure::Program(shown)),
        None => Err(Failure::Refused { compiler, file: source, output }),
    }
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

/// Runs the compiler that `CC` names, or the first of `COMPILERS` that is there.
fn compile(flags: &[String], source: &Path, built: &Path, links: &[String]) -> Result<(String, Output), Failure> {
    let named = std::env::var("CC").ok();
    let tried: Vec<&str> = match &named {
        Some(name) => vec![name],
        None => COMPILERS.to_vec(),
    };
    for compiler in tried {
        let output = Command::new(compiler)
            .args(flags)
            .arg(source)
            .arg("-o")
            .arg(built)
            .args(links)
            .output();
        match output {
            Ok(output) => return Ok((compiler.to_string(), output)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(failed(Path::new(compiler), &error)),
        }
    }
    Err(Failure::NoCompiler)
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
    let mut links: Vec<String> = used
        .iter()
        .map(|name| format!("-l{}", names.get(name).unwrap_or(name)))
        .collect();
    if cfg!(unix) {
        // The compiler of C may call it for `sqrt` and the like.
        links.push("-lm".to_string());
    }
    links
}

fn failed(path: &Path, error: &io::Error) -> Failure {
    Failure::File {
        path: path.to_path_buf(),
        reason: error.to_string(),
    }
}
