//! The driver: from a database of packages to the units the linker joins
//! into a program the runtime can run.
//!
//! `compile` checks every package and compiles each one other than `core`
//! into a unit (`hex_link::Unit`): a module named after it, with its own
//! table of the shapes its code allocates with. The embedder links the
//! units against the installed libraries with `hex_link`:
//!
//! ```text
//! let libraries = Builder::new().with::<Time>().build()?;
//! for package in libraries.packages() {
//!     db.add_library(package.name, package.files)?;
//! }
//! let units = driver::compile(&mut db)?;
//! let image = Image::new(units)?;
//! let program = image.program();
//! let set = program.link(&libraries)?;
//! let mut runtime = Runtime::new(set.view(), Config::default(), image.shapes(), &libraries)?;
//! let main: HexFn<(), i64> = runtime.function("game", "main")?;
//! let result = runtime.call(&mut state, main, ())?;
//! ```
//!
//! A package may come with its unit already built, from a library file or
//! a build cache (`library`); `compile_with` links that unit as it is and
//! neither checks nor compiles the package again, beyond what other
//! packages reach of it.
//!
//! - `library`: library files, and whether one still fits a program.
//! - `evaluate`: a function run at compile time instead, to compare.
//! - `main`: a program's `main` run on the VM with the runtime's own
//!   functions only.

pub mod evaluate;
pub mod library;
pub mod main;

#[cfg(test)]
pub mod test_support;
#[cfg(test)]
mod tests;

use hex_link::Unit;
use hex_vm::{self as vm, FunctionId, ModuleId};

use crate::{codegen, db::Db, diagnostics::Diagnostic, fx::HashMap, resolve::PackageId, syntax::span::LineIndex};

/// Checks and compiles every package in `db` other than `core`, in package
/// order. Any diagnostic stops the compile, and every package's
/// diagnostics come back together, sorted by file and position.
pub fn compile(db: &mut Db) -> Result<Vec<Unit>, Vec<Diagnostic>> {
    compile_with(db, HashMap::default())
}

/// `compile`, with the units of the packages in `prebuilt` given: each is
/// linked as it is, and its package is neither checked nor compiled again
/// (spec 12.2.6). Only what the other packages reach of it is checked, as
/// part of them. The units come back in package order, the given ones
/// among them.
pub fn compile_with(db: &mut Db, mut prebuilt: HashMap<PackageId, Unit>) -> Result<Vec<Unit>, Vec<Diagnostic>> {
    let core = db.core_package();
    let packages: Vec<_> = db.packages().filter(|&package| package != core).collect();

    let mut diagnostics = Vec::new();
    for &package in &packages {
        if !prebuilt.contains_key(&package) {
            diagnostics.extend(db.diagnostics(package));
        }
    }
    // A diagnostic given a proof that no package's list holds, as one
    // found in a library's code, fails the compile all the same.
    if diagnostics.is_empty() {
        diagnostics.extend(db.reported().iter().cloned());
    }
    if !diagnostics.is_empty() {
        return Err(distinct(diagnostics));
    }

    let mut units = Vec::with_capacity(packages.len());
    for &package in &packages {
        if let Some(unit) = prebuilt.remove(&package) {
            units.push(unit);
            continue;
        }
        match codegen::compile(db, package) {
            Ok(unit) => units.push(unit),
            Err(errors) => diagnostics.extend(errors),
        }
    }
    if !diagnostics.is_empty() {
        return Err(distinct(diagnostics));
    }
    Ok(units)
}

/// `diagnostics` sorted by file and position, each once: problems found
/// outside one package, such as internal errors, are reported by every
/// package.
fn distinct(diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let mut out: Vec<Diagnostic> = Vec::with_capacity(diagnostics.len());
    for diagnostic in diagnostics {
        if !out.contains(&diagnostic) {
            out.push(diagnostic);
        }
    }
    out.sort_by_key(|d| (d.file, d.span.start));
    out
}

/// The module and function of the export `function` of the package
/// `package`.
pub fn entry(set: vm::ModuleSet, package: &str, function: &str) -> Option<(ModuleId, FunctionId)> {
    let module = set.find(package)?;
    let function = set.module(module).ok()?.find_export(function)?;
    Some((module, function))
}

/// Diagnostics as text: `path:line:column: message`, or just the message
/// for a problem that belongs to no file.
pub fn render(db: &Db, diagnostic: &Diagnostic) -> String {
    let Some(file) = diagnostic.file else {
        return format!("error: {}", diagnostic.kind);
    };
    let source = db.sources.get(file);
    let at = LineIndex::new(&source.text).line_col(diagnostic.span.start);
    format!(
        "{}:{}:{}: {}",
        source.path.display(),
        at.line,
        at.column,
        diagnostic.kind
    )
}
