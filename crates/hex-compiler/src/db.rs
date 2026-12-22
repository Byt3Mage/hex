//! Everything the compiler knows about a program: its packages, their files,
//! and the result of each stage. A result is computed the first time it is
//! asked for and kept, so callers ask for what they need in any order:
//!
//! - `file_ast`: the tokens and tree of one file.
//! - `package_items`: every definition of one package, with its imports
//!   resolved. It asks for the package's dependencies first; dependencies
//!   form no cycle, so this ends.
//! - `resolution`: what the names inside one definition refer to.

use std::{
    path::{Path, PathBuf},
    rc::Rc,
};

use hex_syntax::{
    ast::Ast,
    fx::HashMap,
    index::IdMap,
    lexer::tokenize,
    parser::parse,
    span::Span,
    symbol::{Interner, Symbol},
};
use thiserror::Error;

use crate::{
    diagnostics::{Diagnostic, DiagnosticKind},
    resolve::{self, Binding, Def, DefId, DefKind, PackageId, PackageItems, Resolution, Scope, ScopeId, Vis},
    source::{DirEntry, FileId, FileSystem, MemoryFileSystem, SourceMap},
};

pub struct Package {
    pub name: Symbol,
    /// The root file, such as `game.hxl`. The other modules are in the
    /// directory beside it named after it, `game/`.
    pub root: PathBuf,
    /// The packages it lists. `core` and the installed libraries are not
    /// listed; `Db::visible_packages` adds them.
    pub deps: Vec<PackageId>,
    /// A library the runtime installs, which every package may name (spec
    /// 4.1.8).
    pub installed: bool,
}

/// Why a package could not be added.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PackageError {
    #[error("there are two packages named `{0}`")]
    Duplicate(String),
    #[error("the dependency would make a cycle")]
    Cycle,
}

/// The syntax tree of one file, with its lexing and parsing errors.
pub struct ParsedFile {
    pub file: FileId,
    pub ast: Ast,
    pub diagnostics: Vec<Diagnostic>,
}

pub struct Db {
    pub sources: SourceMap,
    pub interner: Interner,
    /// Where files are read from, after `given`.
    fs: Box<dyn FileSystem>,
    /// The files of packages given as text, `core` among them. A package's
    /// files are under the directory `<name>`.
    given: MemoryFileSystem,
    packages: Vec<Package>,

    pub(crate) defs: Vec<Def>,
    pub(crate) scopes: Vec<Scope>,
    /// The scope of each module's items and imports.
    pub(crate) module_scopes: IdMap<DefId, ScopeId>,
    /// The functions called as `@name(...)`, which are in no scope.
    pub(crate) builtins: HashMap<Symbol, DefId>,

    asts: IdMap<FileId, Rc<ParsedFile>>,
    items: IdMap<PackageId, Rc<PackageItems>>,
    resolutions: IdMap<DefId, Rc<Resolution>>,
}

impl Db {
    /// `core` is always the first package.
    pub const CORE: PackageId = PackageId::new(0);

    /// The names of the prelude, empty until `core` is collected.
    pub(crate) const PRELUDE: ScopeId = ScopeId::new(0);

    /// A database holding only `core`, whose files are given as path and
    /// text, `core.hxl` among them.
    pub fn new(fs: Box<dyn FileSystem>, core: &[(&str, &str)]) -> Db {
        let mut db = Db {
            sources: SourceMap::default(),
            interner: Interner::new(),
            fs,
            given: MemoryFileSystem::new(),
            packages: Vec::new(),
            defs: Vec::new(),
            scopes: vec![Scope::default()],
            module_scopes: IdMap::new(),
            builtins: HashMap::default(),
            asts: IdMap::new(),
            items: IdMap::new(),
            resolutions: IdMap::new(),
        };
        let root = db.give_files("core", core);
        let name = db.interner.intern("core");
        db.packages
            .push(Package { name, root, deps: Vec::new(), installed: false });
        db
    }

    // ---------------------------------------------------------------------
    // Packages

    /// Adds the package `name`, whose root file is read from `root`.
    pub fn add_package(&mut self, name: &str, root: impl Into<PathBuf>) -> Result<PackageId, PackageError> {
        let symbol = self.interner.intern(name);
        if self.packages.iter().any(|package| package.name == symbol) {
            return Err(PackageError::Duplicate(name.to_string()));
        }
        self.packages.push(Package {
            name: symbol,
            root: root.into(),
            deps: Vec::new(),
            installed: false,
        });
        Ok(PackageId::new(self.packages.len() - 1))
    }

    /// Adds a library the runtime installs, whose files are given as path
    /// and text, `name.hxl` among them.
    pub fn add_installed(&mut self, name: &str, files: &[(&str, &str)]) -> Result<PackageId, PackageError> {
        let id = self.add_package(name, "")?;
        self.packages[id.index()].root = self.give_files(name, files);
        self.packages[id.index()].installed = true;
        Ok(id)
    }

    /// Lists `dependency` among the dependencies of `package`. This must
    /// come before anything about `package` is computed.
    pub fn add_dependency(&mut self, package: PackageId, dependency: PackageId) -> Result<(), PackageError> {
        if self.depends_on(dependency, package) {
            return Err(PackageError::Cycle);
        }
        let deps = &mut self.packages[package.index()].deps;
        if !deps.contains(&dependency) {
            deps.push(dependency);
        }
        Ok(())
    }

    /// Whether `package` is `target` or lists it, directly or not.
    fn depends_on(&self, package: PackageId, target: PackageId) -> bool {
        (package == target)
            || self.packages[package.index()]
                .deps
                .iter()
                .any(|&dep| self.depends_on(dep, target))
    }

    pub fn package(&self, id: PackageId) -> &Package {
        &self.packages[id.index()]
    }

    /// The packages `package` can name: those it lists, `core`, and, unless
    /// it is `core` or a library itself, every installed library.
    pub fn visible_packages(&self, package: PackageId) -> Vec<PackageId> {
        if package == Self::CORE {
            return Vec::new();
        }
        let mut visible = self.packages[package.index()].deps.clone();
        let sees_installed = !self.packages[package.index()].installed;
        for (index, other) in self.packages.iter().enumerate() {
            let id = PackageId::new(index);
            let added = (id == Self::CORE) || (other.installed && sees_installed);
            if added && !visible.contains(&id) {
                visible.push(id);
            }
        }
        visible
    }

    // ---------------------------------------------------------------------
    // Files

    /// Keeps `files` under the directory `<name>`, and gives the path of
    /// the root file `name.hxl` there.
    fn give_files(&mut self, name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = PathBuf::from(format!("<{name}>"));
        for (path, text) in files {
            self.given.insert(dir.join(path), *text);
        }
        dir.join(format!("{name}.hxl"))
    }

    /// Reads the file `path` once; later calls give the same file.
    pub(crate) fn load_file(&mut self, path: &Path) -> Option<FileId> {
        self.sources
            .load(&self.given, path)
            .or_else(|| self.sources.load(self.fs.as_ref(), path))
    }

    /// The files and directories directly in `dir`, sorted by name.
    pub(crate) fn dir_entries(&self, dir: &Path) -> Vec<DirEntry> {
        let given = self.given.entries(dir);
        if given.is_empty() { self.fs.entries(dir) } else { given }
    }

    pub fn file_ast(&mut self, file: FileId) -> Rc<ParsedFile> {
        if let Some(parsed) = self.asts.get(&file) {
            return parsed.clone();
        }
        let parsed = Rc::new(self.parse_file(file));
        self.asts.insert(file, parsed.clone());
        parsed
    }

    fn parse_file(&mut self, file: FileId) -> ParsedFile {
        let text = &self.sources.get(file).text;
        let at = |span: Span, kind| Diagnostic { file, span, kind };
        let Ok(lexed) = tokenize(text) else {
            return ParsedFile {
                file,
                ast: Ast::default(),
                diagnostics: vec![at(Span::default(), DiagnosticKind::SourceTooLarge)],
            };
        };
        let mut diagnostics: Vec<Diagnostic> = lexed
            .errors
            .iter()
            .map(|error| at(error.span, DiagnosticKind::Lex(error.kind)))
            .collect();
        let parsed = parse(text, lexed, &mut self.interner);
        diagnostics.extend(
            parsed
                .errors
                .iter()
                .map(|error| at(error.span, DiagnosticKind::Parse(error.kind))),
        );
        ParsedFile { file, ast: parsed.ast, diagnostics }
    }

    // ---------------------------------------------------------------------
    // Names

    pub fn package_items(&mut self, package: PackageId) -> Rc<PackageItems> {
        if let Some(items) = self.items.get(&package) {
            return items.clone();
        }
        for dependency in self.visible_packages(package) {
            self.package_items(dependency);
        }
        let items = Rc::new(resolve::package_items(self, package));
        self.items.insert(package, items.clone());
        if package == Self::CORE {
            self.fill_prelude(items.root);
        }
        items
    }

    /// The prelude: every `pub` name at the root of `core` that is not a
    /// module (spec 4.5).
    fn fill_prelude(&mut self, core: DefId) {
        let mut names: Vec<(Symbol, Binding)> = self
            .module_scope(core)
            .names
            .iter()
            .map(|(&name, &binding)| (name, binding))
            .filter(|(_, binding)| self.in_prelude(binding))
            .collect();
        names.sort_by_key(|&(_, binding)| binding.def);
        for (name, binding) in names {
            self.bind(Self::PRELUDE, name, binding);
        }
    }

    /// Whether a name bound at the root of `core` is in the prelude.
    pub(crate) fn in_prelude(&self, binding: &Binding) -> bool {
        (binding.vis == Vis::Pub) && (self.def(binding.def).kind != DefKind::Module)
    }

    pub fn resolution(&mut self, def: DefId) -> Rc<Resolution> {
        if let Some(resolution) = self.resolutions.get(&def) {
            return resolution.clone();
        }
        let resolution = Rc::new(resolve::resolution(self, def));
        self.resolutions.insert(def, resolution.clone());
        resolution
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.index()]
    }

    pub fn scope(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.index()]
    }

    /// The names of the module `module`.
    pub fn module_scope(&self, module: DefId) -> &Scope {
        self.scope(self.module_scopes[&module])
    }

    pub fn text(&self, symbol: Symbol) -> &str {
        self.interner.resolve(symbol)
    }

    pub(crate) fn add_def(&mut self, def: Def) -> DefId {
        self.defs.push(def);
        DefId::new(self.defs.len() - 1)
    }

    pub(crate) fn add_scope(&mut self, parent: Option<ScopeId>) -> ScopeId {
        self.scopes.push(Scope { parent, ..Scope::default() });
        ScopeId::new(self.scopes.len() - 1)
    }

    /// Binds `name` in `scope`, in place of any binding it has.
    pub(crate) fn bind(&mut self, scope: ScopeId, name: Symbol, binding: Binding) {
        let is_trait = self.def(binding.def).kind == DefKind::Trait;
        let scope = &mut self.scopes[scope.index()];
        scope.names.insert(name, binding);
        if is_trait && !scope.traits.contains(&binding.def) {
            scope.traits.push(binding.def);
        }
    }

    /// Whether a name of visibility `vis` can be used in the module `from`
    /// (spec 4.3).
    pub fn visible(&self, vis: Vis, from: DefId) -> bool {
        match vis {
            Vis::Pub => true,
            Vis::In(module) => self.is_within(from, module),
        }
    }

    /// Whether the module `inner` is `outer` or nested in it.
    pub(crate) fn is_within(&self, inner: DefId, outer: DefId) -> bool {
        std::iter::successors(Some(inner), |&module| self.def(module).parent).any(|module| module == outer)
    }

    /// The traits in scope where the names of `scope` are (spec 4.4.10):
    /// those of `scope`, of the blocks and the module around it, and of
    /// the prelude. A trait bound in several of them comes several times.
    pub fn traits_in_scope(&self, scope: ScopeId) -> impl Iterator<Item = DefId> + '_ {
        std::iter::successors(Some(scope), |&scope| self.scope(scope).parent)
            .chain([Self::PRELUDE])
            .flat_map(|scope| self.scope(scope).traits.iter().copied())
    }

    // ---------------------------------------------------------------------
    // Diagnostics

    /// Every error in the files of `package`, stage by stage.
    pub fn diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let items = self.package_items(package);
        let mut all = Vec::new();
        for &file in &items.files {
            all.extend_from_slice(&self.file_ast(file).diagnostics);
        }
        all.extend_from_slice(&items.diagnostics);
        for &def in &items.defs {
            all.extend_from_slice(&self.resolution(def).diagnostics);
        }
        all
    }
}
