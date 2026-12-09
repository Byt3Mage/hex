//! Helpers shared by the tests that run compiled programs: compiling
//! packages written in strings into a linked image, and running an export
//! on the runtime.

use hex_link::Image;
use hex_runtime::{Config, Error, Runtime, library::Libraries};
use hex_vm::word;

use super::{compile, entry, render};
use crate::{db::Db, source::MemoryFileSystem};

/// The program of the packages `packages`, each a name and the text of
/// its root file `<name>.hxl`, its units joined into one image. Compiling
/// must succeed.
pub fn package(files: &[(&str, &str)]) -> Image {
    package_with(files, &[])
}

/// `package`, with each `(package, dependency)` of `deps` declared.
pub fn package_with(files: &[(&str, &str)], deps: &[(&str, &str)]) -> Image {
    let mut db = database(files);
    for (name, dep) in deps {
        let lookup = |db: &mut Db, name: &str| {
            let symbol = db.interner.intern(name);
            db.package_by_name(symbol).expect("dependencies are among the files")
        };
        let (package, dependency) = (lookup(&mut db, name), lookup(&mut db, dep));
        db.add_dependency(package, dependency)
            .expect("test dependencies form no cycle");
    }
    match compile(&mut db) {
        Ok(units) => Image::new(units).unwrap_or_else(|err| panic!("{err}")),
        Err(diagnostics) => {
            let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
            panic!("{messages:#?}")
        }
    }
}

/// A database holding the packages `files`, as for `program`.
pub fn database(files: &[(&str, &str)]) -> Db {
    let mut fs = MemoryFileSystem::new();
    for (name, src) in files {
        fs.insert(format!("{name}.hxl"), *src);
    }
    let mut db = Db::new(Box::new(fs)).expect("core declares what the compiler names");
    for (name, _) in files {
        db.add_file(name, format!("{name}.hxl"));
    }
    db
}

/// Runs the export `function` of package `package` with `args`, giving the
/// first `nret` result words or the runtime's error. Memory is small, so
/// programs that allocate run the collector many times.
pub fn run(image: &Image, module: &str, function: &str, args: &[word], nret: usize) -> Result<Vec<word>, Error> {
    let libraries = Libraries::<()>::runtime().expect("the runtime's own functions install");
    let program = image.program();
    let modules = program.link(&libraries).unwrap_or_else(|err| panic!("{err}"));
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(modules.view(), config, image.shapes(), &libraries)?;
    let (module, function) = entry(modules.view(), module, function).expect("the function is exported");
    runtime.execute(&mut (), module, function, args)?.value();
    Ok(runtime
        .results(nret)
        .expect("the register file holds the results")
        .to_vec())
}

/// The code of every module of `image`, as text for failure messages.
pub fn listing(image: &Image) -> String {
    let libraries = Libraries::<()>::runtime().expect("the runtime's own functions install");
    let tables = image.program();
    let set = tables.link(&libraries).expect("linked before running");
    let view = set.view();
    let mut out = String::new();
    for module in 0..view.len() {
        out.push_str(&hex_vm::disassemble(
            view.module(module as hex_vm::ModuleId).expect("in range"),
        ));
    }
    out
}
