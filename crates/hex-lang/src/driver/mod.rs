//! The driver: from a database of packages to a linked program the runtime
//! can run.
//!
//! `compile` checks every package and compiles each one other than `core`
//! into a module named after it, with one `Shapes` shared by all, so a
//! shape id means the same object layout in every module. `Package::program`
//! lends the modules' import, export and syscall tables, which the VM's
//! modules borrow, and `Program::link` verifies and links them with the
//! module `native` of the installed libraries, resolving each module's
//! syscalls by name against them.
//!
//! ```text
//! let libraries = Builder::new().with::<Time>().build()?;
//! db.add_library(libraries.packages());
//! let package = driver::compile(&mut db)?;
//! let program = package.program();
//! let set = program.link(&libraries)?;
//! let mut runtime = Runtime::new(set.view(), Config::default(), &package.shapes, &libraries)?;
//! let main: HexFn<(), i64> = runtime.function("game", "main")?;
//! let result = runtime.call(&mut state, main, ())?;
//! ```
//!
//! - `shapes`: the compiler's shapes as the runtime's shape table.
//! - `evaluate`: a function run at compile time instead, to compare.
//! - `main`: a program's `main` run on the VM with the runtime's own
//!   functions only.

pub mod evaluate;
pub mod main;
pub mod shapes;

#[cfg(test)]
mod defer_tests;
#[cfg(test)]
mod format_tests;
#[cfg(test)]
mod iter_tests;
#[cfg(test)]
mod library_tests;
#[cfg(test)]
pub mod test_support;
#[cfg(test)]
mod tests;

use hex_runtime::{gc, gc::ShapeTable, library::Libraries};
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
    /// The path of every `#[resource]` struct, which linking checks against
    /// the libraries' resources.
    pub resources: Vec<String>,
}

/// The import, export and syscall tables of a package's modules, which
/// the VM's modules borrow.
pub struct Program<'p> {
    package: &'p Package,
    tables: Box<[Table<'p>]>,
}

#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// A module the compiler built failed verification.
    #[error("module `{module}` failed verification: {error}")]
    Verify { module: String, error: VerifyError },
    /// No installed library provides the `#[native]` or `#[syscall]`
    /// function `path`.
    #[error("`{path}` is declared `#[{kind}]`, but no installed library provides it")]
    NotProvided { kind: &'static str, path: String },
    /// The installed library provides `path` with other types than its
    /// declaration's.
    #[error("`{path}` is declared `#[{kind}]` with other types than its library provides")]
    Mismatched { kind: &'static str, path: String },
    /// A library makes `path` a resource, but no package declares it.
    #[error("a library makes `{0}` a resource, but no package declares it `#[resource]`")]
    Undeclared(String),
    /// An import has no export of its name and signature.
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
    let resources = resources(db, &packages);
    Ok(Package { modules, shapes: shapes::table(&shapes), resources })
}

/// The path of every `#[resource]` struct of `packages`.
fn resources(db: &mut Db, packages: &[crate::resolve::PackageId]) -> Vec<String> {
    let mut out = Vec::new();
    for &package in packages {
        let defs = db.package_items(package).defs.clone();
        for def in defs {
            if (db.def(def).kind == crate::resolve::DefKind::Struct) && db.adt(def).attrs.resource {
                out.push(crate::sema::items::path(db, def));
            }
        }
    }
    out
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
    /// libraries' module `native`, then the program's, and resolves every
    /// syscall against `libraries`. Static data is laid out from the end of
    /// the runtime's reserved words.
    pub fn link<'t, S>(&'t self, libraries: &'t Libraries<S>) -> Result<vm::ModuleSetBuf<'t>, Error> {
        self.check_resources(libraries)?;
        let native = libraries.module().map_err(|error| Error::Verify {
            module: hex_runtime::library::NATIVE_MODULE.to_string(),
            error,
        })?;
        let mut modules = Vec::with_capacity(1 + self.tables.len());
        modules.push(native);
        for (module, table) in self.package.modules.iter().zip(&self.tables) {
            let verified = Module::verify_alloc(module.raw(table))
                .map_err(|error| Error::Verify { module: module.name.clone(), error })?;
            modules.push(verified);
        }
        vm::ModuleSetBuf::link(modules, libraries, gc::RESERVED as word).map_err(|error| self.named(error))
    }

    /// Checks that the libraries register every `#[resource]` struct as a
    /// resource, and nothing else (spec 12.3).
    fn check_resources<S>(&self, libraries: &Libraries<S>) -> Result<(), Error> {
        let declared = &self.package.resources;
        if let Some(path) = declared
            .iter()
            .find(|&path| !libraries.resources().any(|found| found == path))
        {
            return Err(Error::NotProvided { kind: "resource", path: path.clone() });
        }
        match libraries
            .resources()
            .find(|&path| !declared.iter().any(|declared| declared == path))
        {
            Some(path) => Err(Error::Undeclared(path.to_string())),
            None => Ok(()),
        }
    }

    /// `error`, naming the `#[native]` or `#[syscall]` function it is
    /// about when it is about one. Module 0 is `native`, and module `i + 1`
    /// is the program's module `i`.
    fn named(&self, error: hex_vm::Error) -> Error {
        use hex_vm::Error as VmError;
        let module = |id: vm::ModuleId| self.package.modules.get(usize::from(id).wrapping_sub(1));
        let native = |id: vm::ModuleId, import: vm::ImportId| {
            let import = module(id)?.imports.get(usize::from(import))?;
            (import.module == hex_runtime::library::NATIVE_MODULE).then(|| import.name.clone())
        };
        let syscall =
            |id: vm::ModuleId, entry: vm::SyscallId| Some(module(id)?.syscalls.get(entry as usize)?.name.clone());
        let found = match error {
            VmError::UnresolvedImport { module, import } => {
                native(module, import).map(|path| Error::NotProvided { kind: "native", path })
            }
            VmError::SignatureMismatch { module, import } => {
                native(module, import).map(|path| Error::Mismatched { kind: "native", path })
            }
            VmError::UnresolvedSyscall { module, syscall: entry } => {
                syscall(module, entry).map(|path| Error::NotProvided { kind: "syscall", path })
            }
            VmError::SyscallMismatch { module, syscall: entry } => {
                syscall(module, entry).map(|path| Error::Mismatched { kind: "syscall", path })
            }
            _ => None,
        };
        found.unwrap_or(Error::Link(error))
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
