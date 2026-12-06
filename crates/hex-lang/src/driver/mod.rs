//! The driver: from a database of packages to a linked program the runtime
//! can run.
//!
//! `compile` checks every package and compiles each one other than `core`
//! into a module named after it, with one `Shapes` shared by all, so a
//! shape id means the same object layout in every module. `Package::program`
//! lends the modules' import and export tables, which the VM's modules
//! borrow, and `Program::link` verifies and links them with the runtime's
//! module and any the embedder adds, such as the module `host`.
//!
//! ```text
//! let package = driver::compile(&mut db)?;
//! let program = package.program();
//! let set = program.link(&[host.module()?])?;
//! let mut runtime = Runtime::new(set.view(), Config::default(), &package.shapes, &host)?;
//! let main: HexFn<(), i64> = runtime.function("game", "main")?;
//! let result = runtime.call(&mut state, main, ())?;
//! ```
//!
//! - `shapes`: the compiler's shapes as the runtime's shape table.
//! - `evaluate`: a function run at compile time instead, to compare.
//! - `main`: a program's `main` run on the VM with no host functions.

pub mod evaluate;
pub mod main;
pub mod shapes;

#[cfg(test)]
mod format_tests;
#[cfg(test)]
mod host_tests;
#[cfg(test)]
pub mod test_support;
#[cfg(test)]
mod tests;

use hex_runtime::{gc, gc::ShapeTable};
use hex_vm::{self as vm, FunctionId, Module, ModuleId, VerifyError, word};

use crate::{
    codegen::{
        self,
        module::{ModuleBuf, Table},
    },
    db::Db,
    diagnostics::Diagnostic,
    layout::shape::Shapes,
    syntax::span::LineIndex,
};

/// Every package of a program, compiled.
pub struct Package {
    /// One module per package other than `core`, in package order, each
    /// named after its package so imports find it.
    pub modules: Vec<ModuleBuf>,
    /// The shapes every module's code allocates with.
    pub shapes: ShapeTable,
}

/// The import and export tables of a package's modules, which the VM's
/// modules borrow.
pub struct Program<'p> {
    package: &'p Package,
    tables: Box<[Table<'p>]>,
}

#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// A module the compiler built failed verification.
    #[error("module `{module}` failed verification: {error}")]
    Verify { module: String, error: VerifyError },
    /// An import has no export of its name and signature, such as a
    /// `#[host]` function the embedder did not supply.
    #[error("linking failed: {0}")]
    Link(#[from] hex_vm::Error),
}

/// Checks and compiles every package in `db`. Any diagnostic stops the
/// compile, and every package's diagnostics come back together, sorted by
/// file and position.
pub fn compile(db: &mut Db) -> Result<Package, Vec<Diagnostic>> {
    let core = db.core_package();
    let packages: Vec<_> = db.packages().filter(|&package| package != core).collect();

    let mut diagnostics = Vec::new();
    for &package in &packages {
        diagnostics.extend(db.diagnostics(package));
    }
    if !diagnostics.is_empty() {
        diagnostics.sort_by_key(|d| (d.file, d.span.start));
        return Err(diagnostics);
    }

    let mut shapes = Shapes::default();
    let mut modules = Vec::with_capacity(packages.len());
    for &package in &packages {
        match codegen::compile(db, package, &mut shapes) {
            Ok(module) => modules.push(module),
            Err(errors) => diagnostics.extend(errors),
        }
    }
    if !diagnostics.is_empty() {
        diagnostics.sort_by_key(|d| (d.file, d.span.start));
        return Err(diagnostics);
    }
    Ok(Package { modules, shapes: shapes::table(&shapes) })
}

impl Package {
    pub fn program(&self) -> Program<'_> {
        Program {
            package: self,
            tables: self.modules.iter().map(ModuleBuf::tables).collect(),
        }
    }
}

impl<'p> Program<'p> {
    /// Verifies the program's modules and links them, ordered as the
    /// runtime's module, then `extra`, then the program's. Static data is
    /// laid out from the end of the runtime's reserved words.
    pub fn link<'t>(&'t self, extra: &[Module<'t>]) -> Result<vm::ModuleSetBuf<'t>, Error> {
        let runtime = Module::verify_alloc(hex_runtime::module::raw()).map_err(|error| Error::Verify {
            module: hex_runtime::module::NAME.to_string(),
            error,
        })?;
        let mut modules = Vec::with_capacity(1 + extra.len() + self.tables.len());
        modules.push(runtime);
        modules.extend_from_slice(extra);
        for (module, table) in self.package.modules.iter().zip(&self.tables) {
            let verified = Module::verify_alloc(module.raw(&table.imports, &table.exports))
                .map_err(|error| Error::Verify { module: module.name.clone(), error })?;
            modules.push(verified);
        }
        Ok(vm::ModuleSetBuf::link(modules, gc::RESERVED as word)?)
    }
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
