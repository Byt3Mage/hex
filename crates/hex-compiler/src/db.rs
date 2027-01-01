//! Everything the compiler knows about a program: its packages, their files,
//! and the result of each stage. A result is computed the first time it is
//! asked for and kept, so callers ask for what they need in any order:
//!
//! - `file_ast`: the tokens and tree of one file.
//! - `package_items`: every definition of one package, with its imports
//!   resolved. It asks for the package's dependencies first; dependencies
//!   form no cycle, so this ends.
//! - `resolution`: what the names inside one definition refer to.
//! - `generics`, `signature`, `fields`, `trait_item`, `impl_header`, and
//!   `const_item`: what a declaration says, in types.
//! - `body`: the typed tree of a function, or of the value of a constant.
//! - `mir`: the same as simple statements.
//! - `impl_table`: every impl of every package.
//! - `layout`: how the values of a type are kept in memory.
//! - `instance`: a body of the MIR with the arguments for its parameters.
//! - `value_of`: the value of a constant, a static, or a `comptime` expression.

use std::{
    path::{Path, PathBuf},
    rc::Rc,
};

use hex_syntax::{
    ast::{Ast, ItemKind, Visibility},
    fx::{HashMap, HashSet},
    index::IdMap,
    lexer::tokenize,
    parser::parse,
    span::Span,
    stack,
    symbol::{Interner, Symbol},
};
use thiserror::Error;

use crate::{
    attributes::{self, Attributes},
    blocks::{Blocks, BlocksOf},
    bodies::{self, tree::Body},
    config::Settings,
    diagnostics::{Diagnostic, DiagnosticKind, Reported, Severity},
    eval::{DataId, Eval},
    hooks, last,
    macros::Macros,
    made::AllMade,
    mir::{self, Lowered, borrows::Needs, instance::Instances, reach::Reached},
    resolve::{self, Binding, Def, DefId, DefKind, PackageId, PackageItems, Resolution, Scope, ScopeId, Vis},
    source::{DirEntry, FileId, FileSystem, MemoryFileSystem, SourceMap},
    spirv::Shaders,
    target::Target,
    types::{
        Calls, TypeErrorKind, check,
        closures::Closure,
        implied,
        impls::{self, ImplTable},
        items::{
            self, ConstItem, ConstKind, Fields, Generics, ImplHeader, ParamKind, PartialGenerics, Signature, TraitItem,
        },
        layout::{self, Layout, NoLayout},
        traits::Solver,
        ty::{ClosureId, TyId, Types},
        value::Place,
    },
};

#[derive(Clone)]
pub struct Package {
    pub name: Symbol,
    /// The root file, such as `game.hxl`. The other modules are in the
    /// directory beside it named after it, `game/`.
    pub root: PathBuf,
    /// The packages it lists. `core` is not listed, and every other package has
    /// it (spec 4.1.8).
    pub deps: Vec<PackageId>,
    /// The package that it is as written, before its macros ran, when it is such a version of
    /// one (`macros::expand`).
    of: Option<PackageId>,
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
    /// What the program is for. Sizes and values depend on it, so it never changes.
    target: Target,
    /// What the build sets of it, before anything is computed (`config`).
    pub settings: Settings,
    /// Whether this is a debug build, which only shaders differ by (spec 14.9.23).
    pub is_debug: bool,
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
    /// The files that `@embed` reads. `None` for one that cannot be read.
    embedded: HashMap<PathBuf, Option<DataId>>,
    items: IdMap<PackageId, Rc<PackageItems>>,
    resolutions: IdMap<DefId, Rc<Resolution>>,

    pub types: Types,
    pub(crate) shapes: Query<Vec<ParamKind>>,
    pub(crate) generics: Query<Generics>,
    pub(crate) signatures: Query<Signature>,
    pub(crate) fields: Query<Fields>,
    pub(crate) trait_items: Query<TraitItem>,
    pub(crate) impl_headers: Query<ImplHeader>,
    pub(crate) const_items: Query<ConstItem>,
    pub(crate) bodies: Query<Body>,
    pub(crate) blocks: Query<Blocks>,
    pub(crate) attributes: Query<Attributes>,
    /// The types whose blocks are to be run.
    pub(crate) blocks_of: BlocksOf,
    pub(crate) mirs: Query<Lowered>,
    /// What each closure of those needs of its origins.
    pub(crate) closure_needs: HashMap<ClosureId, Rc<Needs>>,
    /// The parameters of the declarations whose `generics` are being worked
    /// out, innermost last.
    pub(crate) partial_generics: Vec<PartialGenerics>,
    pub(crate) impls: Option<Rc<ImplTable>>,
    /// Set while `impls` is being made.
    pub(crate) impls_running: bool,
    /// Every closure of the bodies checked so far, by id.
    pub closures: Vec<Closure>,
    /// See `types::variance`.
    pub(crate) variances: HashMap<DefId, Rc<[bool]>>,
    /// Which parameters of each type are plain (`borrows::plain`).
    pub(crate) plain: HashMap<DefId, Rc<[bool]>>,
    /// What the last check found to be right.
    pub(crate) asked: last::Asked,
    /// Whether a test wants every body as if the checks had found nothing, to see that the
    /// last check stops what they would have.
    #[cfg(test)]
    pub(crate) is_unchecked: bool,
    pub(crate) implied: HashMap<DefId, Rc<[implied::Outlives]>>,
    pub(crate) solver: Solver,
    pub(crate) layouts: Layouts,
    pub(crate) instances: Instances,
    pub(crate) eval: Eval,
    pub(crate) made: AllMade,
    /// The calls in types that were run.
    pub(crate) calls: Calls,
    pub(crate) reached: Reached,
    /// The type that each type id is of (spec 12.3.2).
    pub(crate) type_ids: HashMap<u64, TyId>,
    /// The parameters of each declaration that have a size (`types::sized`).
    pub(crate) sized_in: HashMap<DefId, Rc<[TyId]>>,
    /// What `sized::holds` said.
    pub(crate) trait_holds: HashMap<(DefId, Option<DefId>), bool>,
    /// Types without parameters that are known to hold no unsized one.
    pub(crate) sized: HashSet<TyId>,
    /// What `is_comptime_only` said, by the number of the type.
    pub(crate) comptime_only: Vec<Option<bool>>,
    pub(crate) macros: Macros,
    pub(crate) shaders: Shaders,
    /// Errors found while something else was asked, each in its own file.
    late: Vec<Diagnostic>,
    /// The declaration an instance is made of, which is where an error in its types is.
    pub(crate) making: Option<DefId>,
}

/// The layouts of types, each worked out once.
#[derive(Default)]
pub(crate) struct Layouts {
    pub done: HashMap<TyId, Result<Rc<Layout>, NoLayout>>,
    /// Those being worked out, outermost first.
    pub running: Vec<TyId>,
}

/// The results of one question about definitions, each computed once.
pub(crate) struct Query<T> {
    done: IdMap<DefId, Rc<T>>,
    running: Vec<DefId>,
}

impl<T> Default for Query<T> {
    fn default() -> Query<T> {
        Query { done: IdMap::new(), running: Vec::new() }
    }
}

impl<T> Query<T> {
    /// The result for `def`, when it is known.
    pub fn done(&self, def: DefId) -> Option<&Rc<T>> {
        self.done.get(&def)
    }

    /// Makes `result` the one for `def`, which the compiler made.
    pub fn set(&mut self, def: DefId, result: T) {
        self.done.insert(def, Rc::new(result));
    }

    /// Whether the result for `def` is known or being computed.
    pub fn is_started(&self, def: DefId) -> bool {
        self.running(def) || self.done(def).is_some()
    }

    /// Whether the result for `def` is being computed.
    pub fn running(&self, def: DefId) -> bool {
        self.running.contains(&def)
    }
}

/// Declares the questions of `Db` that are answered by a `Query`. When one
/// needs its own answer, that is an error, and `cycle` gives what stands in.
macro_rules! queries {
    ($($(#[$meta:meta])* $name:ident in $field:ident: $ty:ty = $compute:path, cycle $cycle:expr;)*) => {
        impl AsMut<Types> for Db {
    fn as_mut(&mut self) -> &mut Types {
        &mut self.types
    }
}

impl Db {
            $(
                $(#[$meta])*
                pub fn $name(&mut self, def: DefId) -> Rc<$ty> {
                    if let Some(result) = self.$field.done(def) {
                        return result.clone();
                    }
                    if self.$field.running(def) {
                        let reported = items::cycle(self, def);
                        let cycle: fn(&mut Db, Reported) -> $ty = $cycle;
                        return Rc::new(cycle(self, reported));
                    }
                    self.$field.running.push(def);
                    let result = Rc::new(stack::deep(|| $compute(self, def)));
                    self.$field.running.pop();
                    self.$field.done.insert(def, result.clone());
                    result
                }
            )*
        }
    };
}

queries! {
    /// What each parameter of `def` known at compile time is, without its bounds.
    param_shapes in shapes: Vec<ParamKind> = items::param_shapes, cycle |_, _| Vec::new();
    /// The parameters of `def` known at compile time, and its `where`.
    generics in generics: Generics = items::generics, cycle |_, _| Generics::default();
    /// The signature of the function `def`.
    signature in signatures: Signature = items::signature, cycle |db, reported| Signature::failed(db, reported);
    /// The fields or variants of the struct or union `def`.
    fields in fields: Fields = items::fields, cycle |_, _| Fields::default();
    /// What the trait `def` requires.
    trait_item in trait_items: TraitItem = items::trait_item, cycle |_, _| TraitItem::default();
    /// The type and the trait of the impl `def`.
    impl_header in impl_headers: ImplHeader = items::impl_header, cycle |db, reported| ImplHeader::failed(db, reported);
    /// The type and the value of the constant or static `def`.
    const_item in const_items: ConstItem = items::const_item, cycle |_, reported| ConstItem {
        kind: ConstKind::Failed(reported),
        ..ConstItem::default()
    };
    /// The body of the function, constant, or static `def`, with its types.
    body in bodies: Body = bodies::body, cycle bodies::failed;
    /// The `comptime` blocks of the type `def`, each as a value.
    blocks in blocks: Blocks = bodies::blocks, cycle |_, _| Blocks::default();
    /// The user attributes in the declaration `def`, each as a value.
    attributes in attributes: Attributes = attributes::attributes, cycle |_, _| Attributes::default();
    /// The body of `def` in the form that is checked, interpreted, and compiled.
    mir in mirs: Lowered = mir::checked, cycle |_, _| Lowered::default();
}

impl Db {
    /// `core` is always the first package.
    pub const CORE: PackageId = PackageId::new(0);

    /// The names of the prelude, empty until `core` is collected.
    pub(crate) const PRELUDE: ScopeId = ScopeId::new(0);

    /// A database for programs for `target` that knows of no package
    fn empty(fs: Box<dyn FileSystem>, target: Target) -> Db {
        Db {
            is_debug: false,
            sources: SourceMap::default(),
            interner: Interner::new(),
            fs,
            target,
            settings: Settings::new(),
            given: MemoryFileSystem::new(),
            packages: Vec::new(),
            defs: Vec::new(),
            scopes: vec![Scope::default()],
            module_scopes: IdMap::new(),
            builtins: HashMap::default(),
            asts: IdMap::new(),
            embedded: HashMap::default(),
            items: IdMap::new(),
            resolutions: IdMap::new(),
            types: Types::default(),
            shapes: Query::default(),
            generics: Query::default(),
            signatures: Query::default(),
            fields: Query::default(),
            trait_items: Query::default(),
            impl_headers: Query::default(),
            const_items: Query::default(),
            bodies: Query::default(),
            blocks: Query::default(),
            attributes: Query::default(),
            blocks_of: BlocksOf::default(),
            mirs: Query::default(),
            closure_needs: HashMap::default(),
            partial_generics: Vec::new(),
            impls: None,
            impls_running: false,
            closures: Vec::new(),
            variances: HashMap::default(),
            plain: HashMap::default(),
            asked: last::Asked::default(),
            #[cfg(test)]
            is_unchecked: false,
            implied: HashMap::default(),
            solver: Solver::default(),
            layouts: Layouts::default(),
            instances: Instances::default(),
            eval: Eval::for_target(target),
            made: AllMade::default(),
            calls: Calls::default(),
            reached: Reached::default(),
            type_ids: HashMap::default(),
            sized_in: HashMap::default(),
            trait_holds: HashMap::default(),
            sized: HashSet::default(),
            comptime_only: Vec::new(),
            macros: Macros::default(),
            shaders: Shaders::default(),
            late: Vec::new(),
            making: None,
        }
    }

    /// A database for programs for `target`, holding only `core`, whose files are given as path
    /// and text, `core.hxl` among them.
    pub fn new(fs: Box<dyn FileSystem>, core: &[(&str, &str)], target: Target) -> Db {
        let mut db = Db::empty(fs, target);
        let root = db.give_files("core", core);
        let name = db.interner.intern("core");
        db.packages.push(Package { name, root, deps: Vec::new(), of: None });
        db
    }

    /// What the program is for
    pub fn target(&self) -> Target {
        self.target
    }

    /// A database for the shaders of this program (`spirv`). It has the same packages, with the
    /// same definitions, and nothing else is known in it. It has none of their files until they
    /// are lent to it.
    pub(crate) fn for_shaders(&mut self) -> Db {
        for package in self.present() {
            self.package_items(package);
        }
        Db {
            packages: self.packages.clone(),
            defs: self.defs.clone(),
            scopes: self.scopes.clone(),
            module_scopes: self.module_scopes.clone(),
            builtins: self.builtins.clone(),
            items: self.items.clone(),
            resolutions: self.resolutions.clone(),
            is_debug: self.is_debug,
            ..Db::empty(Box::new(MemoryFileSystem::new()), Target::SHADERS)
        }
    }

    /// Gives `other` what is read of files, and what stands for the names in them, in exchange
    /// for its own. Only one of two databases for the same packages has these at a time.
    pub(crate) fn lend_files(&mut self, other: &mut Db) {
        std::mem::swap(&mut self.sources, &mut other.sources);
        std::mem::swap(&mut self.interner, &mut other.interner);
        std::mem::swap(&mut self.fs, &mut other.fs);
        std::mem::swap(&mut self.settings, &mut other.settings);
        std::mem::swap(&mut self.given, &mut other.given);
        std::mem::swap(&mut self.asts, &mut other.asts);
        std::mem::swap(&mut self.macros, &mut other.macros);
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
            of: None,
        });
        Ok(PackageId::new(self.packages.len() - 1))
    }

    /// The package `name`, as it is written
    pub(crate) fn package_named(&self, name: &str) -> Option<PackageId> {
        let is_it = |package: &Package| package.of.is_none() && (self.text(package.name) == name);
        self.packages.iter().position(is_it).map(PackageId::new)
    }

    /// The declaration in `package` that the names lead to from its root, one inside another.
    pub(crate) fn declared_at<'a>(
        &mut self,
        package: PackageId,
        names: impl IntoIterator<Item = &'a str>,
    ) -> Option<DefId> {
        let mut found = self.package_items(package).root;
        for name in names {
            let name = self.interner.get(name)?;
            let scope = *self.module_scopes.get(&found)?;
            found = self.scope(scope).names.get(&name)?.def;
        }
        Some(found)
    }

    /// Adds a version of `package`, to run its macros in.
    pub(crate) fn add_version(&mut self, package: PackageId) -> PackageId {
        let Package { name, root, deps, .. } = &self.packages[package.index()];
        let version = Package {
            name: *name,
            root: root.clone(),
            deps: deps.clone(),
            of: Some(package),
        };
        self.packages.push(version);
        PackageId::new(self.packages.len() - 1)
    }

    /// The package that `package` is, or is a version of.
    pub(crate) fn written_package(&self, package: PackageId) -> PackageId {
        self.packages[package.index()].of.unwrap_or(package)
    }

    /// The packages that there are for code that is checked now.
    fn present(&self) -> Vec<PackageId> {
        let all = (0..self.packages.len()).map(PackageId::new);
        match self.macros.version() {
            Some(version) => all
                .filter(|&package| self.depends_on(version, package) || (package == Self::CORE))
                .collect(),
            None => all
                .filter(|&package| self.packages[package.index()].of.is_none())
                .collect(),
        }
    }

    /// Forgets which impls there are, and what followed from that.
    pub(crate) fn forget_impls(&mut self) {
        self.impls = None;
        self.solver = Solver::default();
        self.trait_holds.clear();
    }

    /// Adds a package whose files are given as path and text, `name.hxl` among
    /// them, as those of `core` are.
    #[cfg(test)]
    pub fn add_given(&mut self, name: &str, files: &[(&str, &str)]) -> Result<PackageId, PackageError> {
        let id = self.add_package(name, "")?;
        self.packages[id.index()].root = self.give_files(name, files);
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
    pub(crate) fn depends_on(&self, package: PackageId, target: PackageId) -> bool {
        (package == target)
            || self.packages[package.index()]
                .deps
                .iter()
                .any(|&dep| self.depends_on(dep, target))
    }

    /// A package that depends on `package` itself, if any does.
    pub fn user_of(&self, package: PackageId) -> Option<PackageId> {
        self.present()
            .into_iter()
            .find(|&user| self.visible_packages(user).contains(&package))
    }

    pub fn package(&self, id: PackageId) -> &Package {
        &self.packages[id.index()]
    }

    /// The packages `package` can name: those it lists, and `core`.
    pub fn visible_packages(&self, package: PackageId) -> Vec<PackageId> {
        if package == Self::CORE {
            return Vec::new();
        }
        let mut visible = self.packages[package.index()].deps.clone();
        visible.push(Self::CORE);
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

    /// The bytes of the file at `path`, relative to the source file `from`, as the data of
    /// a `&'static [u8]` of the type `ty`. It is read once.
    pub(crate) fn embedded(&mut self, from: FileId, path: &str, ty: TyId) -> Option<DataId> {
        let path = self.sources.get(from).path.with_file_name("").join(path);
        if let Some(&known) = self.embedded.get(&path) {
            return known;
        }
        let bytes = self.given.bytes(&path).or_else(|| self.fs.bytes(&path));
        let data = bytes.map(|bytes| self.slice_data(&bytes, ty));
        self.embedded.insert(path, data);
        data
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

    /// The tree of `file`, when it is known.
    pub(crate) fn ast_done(&self, file: FileId) -> Option<&Rc<ParsedFile>> {
        self.asts.get(&file)
    }

    /// Whether anything asked for the names in `def`.
    pub(crate) fn is_resolved(&self, def: DefId) -> bool {
        self.resolutions.get(&def).is_some()
    }

    /// Makes `parsed` the tree of its file, which the compiler made.
    pub(crate) fn set_ast(&mut self, file: FileId, parsed: ParsedFile) {
        self.asts.insert(file, Rc::new(parsed));
    }

    fn parse_file(&mut self, file: FileId) -> ParsedFile {
        let text = &self.sources.get(file).text;
        let at = |span: Span, kind| Diagnostic { file, span, kind };
        let Ok(lexed) = tokenize(text, &mut self.interner) else {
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
        if (package != Self::CORE) && (self.macros.version() != Some(package)) {
            self.expand(package);
        }
        let items = Rc::new(resolve::package_items(self, package));
        self.items.insert(package, items.clone());
        if package == Self::CORE {
            self.fill_prelude(items.root);
        }
        items
    }

    /// The definitions of `package`, when they are known.
    pub(crate) fn items_done(&self, package: PackageId) -> Option<&Rc<PackageItems>> {
        self.items.get(&package)
    }

    pub(crate) fn items_root(&self, package: PackageId) -> Option<DefId> {
        self.items_done(package).map(|items| items.root)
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

    /// Makes `resolution` that of `def`, which the compiler made.
    pub(crate) fn set_resolution(&mut self, def: DefId, resolution: Rc<Resolution>) {
        self.resolutions.insert(def, resolution);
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

    /// What the mark `vis` on something declared in `module` means.
    pub(crate) fn vis_in(&self, vis: Visibility, module: DefId) -> Vis {
        let outermost = std::iter::successors(Some(module), |&module| self.def(module).parent).last();
        match vis {
            Visibility::Private => Vis::In(module),
            Visibility::PubSuper => Vis::In(self.def(module).parent.unwrap_or(module)),
            Visibility::PubPackage => Vis::In(outermost.unwrap_or(module)),
            Visibility::Pub => Vis::Pub,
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
    // Types

    /// Every impl of every package, by what it is for.
    pub fn impl_table(&mut self) -> Rc<ImplTable> {
        if let Some(table) = &self.impls {
            return table.clone();
        }
        if self.impls_running {
            return Rc::default();
        }
        // The macros of a package run as it is set up, which needs a table of its own.
        let present = self.present();
        for &package in &present {
            self.package_items(package);
        }
        self.impls_running = true;
        let mut all = Vec::new();
        for package in present {
            let items = self.package_items(package);
            for &def in &items.defs {
                if (self.def(def).kind == DefKind::Impl) && !self.is_generated(def) {
                    all.push(def);
                }
            }
        }
        all.sort();
        let table = Rc::new(impls::table(self, &all));
        self.impls_running = false;
        self.impls = Some(table.clone());
        table
    }

    /// How the values of `ty`, which has no parameters left, are kept in
    /// memory.
    pub fn layout(&mut self, ty: TyId) -> Result<Rc<Layout>, NoLayout> {
        layout::layout(self, ty)
    }

    /// The trait `name` of `core`'s prelude, if it has one.
    pub(crate) fn core_def(&mut self, name: &str) -> Option<DefId> {
        self.package_items(Self::CORE);
        let name = self.interner.intern(name);
        let def = self.scope(Self::PRELUDE).names.get(&name)?.def;
        (self.def(def).package == Self::CORE).then_some(def)
    }

    /// What the path `names` from the root of `core` names, if anything.
    pub(crate) fn core_path(&mut self, names: &[&str]) -> Option<DefId> {
        let mut def = self.package_items(Self::CORE).root;
        for name in names {
            let name = self.interner.intern(name);
            def = self.scope(*self.module_scopes.get(&def)?).names.get(&name)?.def;
        }
        Some(def)
    }

    /// The name of `def`, when it is an item of a module of `core`. A name of
    /// the prelude is that of the item there, and no other item's.
    pub(crate) fn core_name(&self, def: DefId) -> Option<&str> {
        let data = self.def(def);
        let name = data.name?.name;
        if (data.package != Self::CORE) || (self.def(data.parent?).kind != DefKind::Module) {
            return None;
        }
        let known = self.scope(Self::PRELUDE).names.get(&name);
        known.is_none_or(|binding| binding.def == def).then(|| self.text(name))
    }

    /// Whether every module sees `def` by its name.
    pub(crate) fn is_prelude(&self, def: DefId) -> bool {
        let known = self
            .def(def)
            .name
            .and_then(|name| self.scope(Self::PRELUDE).names.get(&name.name));
        (self.def(def).package == Self::CORE) && known.is_some_and(|binding| binding.def == def)
    }

    /// The name of the builtin that the function `def` of `core` declares, as
    /// `destruct` is of `@destruct`.
    pub(crate) fn builtin_name(&self, def: DefId) -> Option<&str> {
        let name = self.def(def).name?.name;
        (self.builtins.get(&name) == Some(&def)).then(|| self.text(name))
    }

    /// Where `def` is declared, for an error about it: its name, or the type
    /// an impl is for.
    pub(crate) fn def_span(&mut self, def: DefId) -> Span {
        if let Some(name) = self.def(def).name {
            return name.span;
        }
        match self.decl(def) {
            Some((parsed, ItemKind::Impl(decl))) => parsed.ast[decl.self_ty].span,
            _ => Span::default(),
        }
    }

    /// Whether `def` is a type that has `comptime` blocks.
    pub(crate) fn has_blocks(&mut self, def: DefId) -> bool {
        match self.decl(def) {
            Some((_, ItemKind::Struct(decl) | ItemKind::Union(decl))) => !decl.blocks.is_empty(),
            _ => false,
        }
    }

    /// Keeps an error that is not about what is being computed.
    pub(crate) fn late(&mut self, diagnostic: Diagnostic) -> Reported {
        Reported::report(&mut self.late, diagnostic)
    }

    /// Keeps `diagnostic`, whatever it is.
    pub(crate) fn late_any(&mut self, diagnostic: Diagnostic) {
        self.late.push(diagnostic);
    }

    /// Whether `diagnostic` was kept already.
    pub(crate) fn is_late(&self, diagnostic: &Diagnostic) -> bool {
        self.late.contains(diagnostic)
    }

    /// Whether an error was kept for this very place.
    pub(crate) fn is_late_at(&self, file: FileId, span: Span) -> bool {
        let mut errors = self.late.iter().filter(|own| own.severity() == Severity::Error);
        errors.any(|own| (own.file == file) && (own.span == span))
    }

    /// How many were kept so far.
    pub(crate) fn late_count(&self) -> usize {
        self.late.len()
    }

    /// Takes back those that were kept after the first `count`.
    pub(crate) fn take_late(&mut self, count: usize) -> Vec<Diagnostic> {
        self.late.split_off(count.min(self.late.len()))
    }

    /// Whether an error was kept after the first `count`.
    pub(crate) fn late_error_since(&self, count: usize) -> bool {
        Reported::earlier(&self.late[count..]).is_some()
    }

    /// The proof of an error that was kept, if any was.
    pub(crate) fn late_reported(&self) -> Option<Reported> {
        Reported::earlier(&self.late)
    }

    /// Keeps a note that code shows while it runs at compile time.
    pub(crate) fn note(&mut self, file: FileId, span: Span, text: String) {
        let kind = DiagnosticKind::Note(text);
        self.late.push(Diagnostic { file, span, kind });
    }

    /// Reports `kind` at the declaration `env`.
    pub(crate) fn late_error(&mut self, env: Option<DefId>, kind: TypeErrorKind) -> Reported {
        let Place(file, span) = self.place_of(env);
        self.late(Diagnostic::ty(file, span, kind))
    }

    /// Where the declaration `env` is, or with none the one an instance is made of.
    pub(crate) fn place_of(&mut self, env: Option<DefId>) -> Place {
        let def = env
            .or(self.making)
            .unwrap_or_else(|| self.package_items(Self::CORE).root);
        Place(self.def(def).file, self.def_span(def))
    }

    // ---------------------------------------------------------------------
    // Diagnostics

    /// Every error and warning in the files of `package`, stage by stage.
    #[cfg(test)]
    pub fn diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        self.found_in(&[package], true)
    }

    /// Those of each of `packages`, which are all that a program has.
    pub fn all_diagnostics(&mut self, packages: &[PackageId]) -> Vec<Diagnostic> {
        self.found_in(packages, true)
    }

    /// Those that need no look inside a body to find.
    #[cfg(test)]
    pub fn declaration_diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        self.found_in(&[package], false)
    }

    fn found_in(&mut self, packages: &[PackageId], with_bodies: bool) -> Vec<Diagnostic> {
        let before = self.late.len();
        let mut all = Vec::new();
        let mut files: HashSet<FileId> = HashSet::default();
        for &package in packages {
            let items = self.package_items(package);
            files.extend(&items.files);
            self.found_in_items(package, &items, with_bodies, &mut all);
        }
        // What these packages use may show an error in the files of another.
        let late = self.late.iter().enumerate();
        let late = late.filter(|(index, error)| (*index >= before) || files.contains(&error.file));
        all.extend(late.map(|(_, error)| error.clone()));
        let is_right = !all.iter().any(|error| error.severity() == Severity::Error);
        if cfg!(debug_assertions) && is_right {
            self.assert_right();
        }
        // Nothing without code goes by in silence.
        if is_right && let Some(code) = self.reached.without_code() {
            let what = self.show_code(code);
            let place = self.def_of(code).map(|def| (self.def(def).file, self.def_span(def)));
            let (file, span) = place.or_else(|| self.used(code)).unwrap_or_else(|| {
                let Place(file, span) = self.place_of(None);
                (file, span)
            });
            all.push(Diagnostic::mir(file, span, crate::mir::MirErrorKind::NoCode { what }));
        }
        // What is in the code of a macro is shown where that is called.
        let mut shown = Vec::with_capacity(all.len());
        for mut error in all {
            let note = self.show_written(&mut error);
            shown.push(error);
            shown.extend(note);
        }
        let mut all = shown;
        // Two parts of a declaration may both lower one type in it.
        let mut seen: HashSet<(FileId, Span, String)> = HashSet::default();
        // The notes of one go with it. A loop may show the same note each time around.
        let mut is_new = true;
        all.retain(|error| {
            if error.severity() != Severity::Note {
                is_new = seen.insert((error.file, error.span, error.kind.to_string()));
            }
            is_new
        });
        // One that was found where no place was known may have been found again where one is.
        let nowhere = self.place_of(None);
        let is_nowhere = |error: &Diagnostic| (error.file == nowhere.0) && (error.span == nowhere.1);
        let placed: HashSet<String> = all
            .iter()
            .filter(|error| !is_nowhere(error))
            .map(|error| error.kind.to_string())
            .collect();
        all.retain(|error| !is_nowhere(error) || !placed.contains(&error.kind.to_string()));
        all
    }

    /// Adds what is found in the declarations `items` of `package` to `all`.
    fn found_in_items(
        &mut self,
        package: PackageId,
        items: &PackageItems,
        with_bodies: bool,
        all: &mut Vec<Diagnostic>,
    ) {
        for &file in &items.files {
            all.extend_from_slice(&self.file_ast(file).diagnostics);
        }
        if self.macros.is_broken(package) {
            // Much else would be wrong only because of what is missing.
            return;
        }
        all.extend(self.check_missed(package));
        all.extend_from_slice(&items.diagnostics);
        for &def in &items.defs {
            all.extend_from_slice(&self.resolution(def).diagnostics);
        }
        for &def in &items.defs {
            all.extend(check::check(self, def));
        }
        all.extend(hooks::check(self, package));
        if !with_bodies {
            return;
        }
        for &def in &items.defs {
            all.extend_from_slice(&self.body(def).diagnostics);
            all.extend_from_slice(&self.mir(def).diagnostics);
            all.extend_from_slice(&self.blocks(def).diagnostics);
            if self.has_attributes(def) {
                all.extend_from_slice(&self.attributes(def).diagnostics);
            }
            self.compute_all(def);
        }
        self.reach(&items.defs);
    }
}
