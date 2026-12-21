//! The compilation database: inputs (packages and source files), interned
//! names, the definition and block-scope arenas, and one memo table per
//! query. Each query method here only routes through `query::execute` to
//! the function in the pass that computes it.

use std::{
    path::{Path, PathBuf},
    rc::Rc,
};

use crate::{
    comptime::{
        self, ConstError, ConstResult, InType, TypeValue,
        statics::{Static, Statics},
    },
    diagnostics::{Diagnostic, DiagnosticKind, Reported, Reports},
    lang::LangItems,
    layout::{self, Layout},
    mir::{
        self, Body, Instance, InstanceId, Instances,
        body::Lowering,
        instance::{ComptimeExpr, Envs},
        lower,
    },
    query::{Cycle, Memo, QueryDb, Runtime, execute},
    resolve::{
        self, BlockScope, BlockScopeId, DefData, DefId, DefKind, DefMap, DefResolution, PackageId, PackageItems,
    },
    sema::{
        alias::{self, Alias},
        check,
        impls::{self, ImplTable},
        items::{self, Adt, AdtKind, AssocTy, FnSig, Generics, ImplHeader, TraitDef},
        poly::Poly,
        predicates,
        subst::Subst,
        thir::Thir,
        ty::{Arg, List, TyId, Types},
    },
    source::{FileId, FileSystem, SourceMap},
    syntax::ast::ItemKind,
    syntax::{
        ast::Ast,
        lexer::{LexErrorKind, tokenize},
        parser::{ParseErrorKind, parse},
        span::Span,
        symbol::{Interner, Symbol},
    },
};

#[derive(Clone, Debug)]
pub struct PackageInput {
    pub name: Symbol,
    /// The package's root file, such as `game.hxl`. Its submodules are in
    /// the directory beside it named after it, `game/`.
    pub root: PathBuf,
    /// The packages it depends on, besides `core`, which every package
    /// does.
    pub deps: Vec<PackageId>,
}

/// Why a dependency could not be added.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum DependencyError {
    #[error("the dependency would make a cycle")]
    Cycle,
}

/// Why a package given by its files could not be added.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AddPackageError {
    #[error("a package named `{0}` is already added")]
    Duplicate(String),
}

/// Files the compiler holds itself rather than reading: `core`'s and each
/// library's, under a directory of their own named `<name>`, and each
/// library file's, under the library file's path.
struct Embedded {
    dir: PathBuf,
    /// Each file's path under `dir`.
    paths: Vec<String>,
}

/// One activation of a query, as reported in a cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QueryFrame {
    FileAst(FileId),
    PackageItems(PackageId),
    DefMap(PackageId),
    ResolveDef(DefId),
    Generics(DefId),
    FnSig(DefId),
    Adt(DefId),
    TraitDef(DefId),
    ImplHeader(DefId),
    AssocTy(DefId),
    Alias(DefId),
    ImplTable,
    TypedBody(DefId),
    ConstType(DefId),
    MirBody(InstanceId),
    CheckedBody(InstanceId),
    InlinedBody(InstanceId),
    ConstEval(InstanceId),
    TypedComptime(ComptimeExpr),
    TypedInstance(InstanceId),
    EscapingParams(InstanceId),
    Layout(TyId),
}

/// A body ready to run, or why it must not run: its move errors (see
/// `Db::checked_body`).
pub type Checked = Result<Rc<Body>, Unchecked>;

/// Why an instance has no checked body: the errors its move check found,
/// none when its lowering met an internal error or it holds an error, and
/// the proof that what stopped it is reported. A body whose only fault is
/// a type holding an error is kept in `erroneous`: it never runs or is
/// compiled, but what it uses is still collected, so each use that made a
/// broken instance is shown (`mono::collect`).
#[derive(Clone, Debug)]
pub struct Unchecked {
    pub errors: Rc<[Diagnostic]>,
    pub reported: Reported,
    pub erroneous: Option<Rc<Body>>,
}

/// Two answers are the same when they hold the same errors and the same
/// kept body, compared by identity: a body is made once per query.
impl PartialEq for Unchecked {
    fn eq(&self, other: &Unchecked) -> bool {
        let same_body = match (&self.erroneous, &other.erroneous) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        (self.errors == other.errors) && (self.reported == other.reported) && same_body
    }
}

impl Eq for Unchecked {}

/// The directory the embedded `core` package's files are registered under.
const CORE_DIR: &str = "<core>";
/// The path of `core`'s root file.
pub const CORE_ROOT: &str = "<core>/core.hxl";

/// The files of the embedded `core` package, by path under `CORE_DIR`:
/// the root file, then one module per file in `core/` (spec 11.5). On disk
/// they are a package like any other, in `packages/` beside this crate's
/// sources: `packages/core.hxl` and `packages/core/`.
const CORE_FILES: &[(&str, &str)] = &[
    ("core.hxl", include_str!("../packages/core.hxl")),
    ("core/builtins.hxl", include_str!("../packages/core/builtins.hxl")),
    ("core/cmp.hxl", include_str!("../packages/core/cmp.hxl")),
    ("core/debug.hxl", include_str!("../packages/core/debug.hxl")),
    ("core/fmt.hxl", include_str!("../packages/core/fmt.hxl")),
    ("core/hash.hxl", include_str!("../packages/core/hash.hxl")),
    ("core/iter.hxl", include_str!("../packages/core/iter.hxl")),
    ("core/list.hxl", include_str!("../packages/core/list.hxl")),
    ("core/map.hxl", include_str!("../packages/core/map.hxl")),
    ("core/marker.hxl", include_str!("../packages/core/marker.hxl")),
    ("core/mem.hxl", include_str!("../packages/core/mem.hxl")),
    ("core/num.hxl", include_str!("../packages/core/num.hxl")),
    ("core/ops.hxl", include_str!("../packages/core/ops.hxl")),
    ("core/reflect.hxl", include_str!("../packages/core/reflect.hxl")),
    ("core/runtime.hxl", include_str!("../packages/core/runtime.hxl")),
    ("core/slice.hxl", include_str!("../packages/core/slice.hxl")),
    ("core/text.hxl", include_str!("../packages/core/text.hxl")),
];

/// The lexed and parsed form of one file.
#[derive(Debug)]
pub struct ParsedFile {
    pub file: FileId,
    pub ast: Ast,
    pub diagnostics: Vec<Diagnostic>,
}

/// Inputs, interned data and memoized queries for one compilation.
pub struct Db {
    fs: Box<dyn FileSystem>,
    /// The items of `core` the compiler names (see `lang`).
    pub lang: LangItems,
    pub sources: SourceMap,
    pub interner: Interner,
    packages: Vec<PackageInput>,
    pub(crate) defs: Vec<DefData>,
    pub(crate) block_scopes: Vec<BlockScope>,
    /// Every type of the compilation; see `sema::ty`.
    pub types: Types,
    /// Every function, constant and closure instance; see `mir::instance`.
    pub instances: Instances,
    core_package: PackageId,
    /// The libraries' packages, which every other package can name.
    libraries: Vec<PackageId>,
    /// `core`'s files, then each library's.
    embedded: Vec<Embedded>,
    runtime: Runtime<QueryFrame>,
    file_ast: Memo<FileId, Rc<ParsedFile>>,
    package_items: Memo<PackageId, Rc<PackageItems>>,
    def_map: Memo<PackageId, Rc<DefMap>>,
    resolve_def: Memo<DefId, Rc<DefResolution>>,
    generics: Memo<DefId, Rc<Generics>>,
    fn_sig: Memo<DefId, Rc<FnSig>>,
    adt: Memo<DefId, Rc<Adt>>,
    trait_def: Memo<DefId, Rc<TraitDef>>,
    impl_header: Memo<DefId, Rc<ImplHeader>>,
    assoc_ty: Memo<DefId, Rc<AssocTy>>,
    alias: Memo<DefId, Alias>,
    impl_table: Memo<(), Rc<ImplTable>>,
    typed_body: Memo<DefId, Rc<Thir>>,
    const_type: Memo<DefId, Option<TyId>>,
    mir_body: Memo<InstanceId, Rc<Body>>,
    checked_body: Memo<InstanceId, Checked>,
    inlined_body: Memo<InstanceId, Rc<Body>>,
    const_eval: Memo<InstanceId, Rc<ConstResult>>,
    typed_comptime: Memo<ComptimeExpr, Rc<Thir>>,
    typed_instance: Memo<InstanceId, Rc<Thir>>,
    /// The environments of expressions computed at compile time on
    /// their own (see `mir::instance::ComptimeExpr`).
    pub envs: Envs,
    /// Values computed at compile time that comptime arguments hold.
    pub statics: Statics,
    /// Every diagnostic given a proof that it is reported (see
    /// `diagnostics`): those of queries that made something from an error,
    /// problems found outside any query that could hold them, such as a
    /// type function that fails once a substitution gives it concrete
    /// arguments, and internal errors. Every package reports each,
    /// whatever file it is in.
    reports: Reports,
    escaping_params: Memo<InstanceId, Rc<[bool]>>,
    /// What each struct and union holds, once worked out (see
    /// `sema::sized`).
    pub(crate) held: crate::fx::HashMap<DefId, Rc<crate::sema::sized::Held>>,
    /// Whether each type is `Copy`, for the types whose answer is settled:
    /// those with no inference variables, answered with no named type
    /// assumed `Copy` partway through.
    pub(crate) copies: crate::fx::HashMap<TyId, bool>,
    /// Whether each type asked about has each property asked about (see
    /// `items::holds`), and what each struct and union declaration says
    /// about it (see `items::holds_decl`).
    pub(crate) holds: crate::fx::HashMap<(crate::sema::items::Holds, TyId), bool>,
    pub(crate) holds_decls: crate::fx::HashMap<(crate::sema::items::Holds, DefId), crate::sema::items::DeclHolds>,
    layout: Memo<TyId, Rc<Layout>>,
}

impl QueryDb for Db {
    type Frame = QueryFrame;

    fn runtime(&mut self) -> &mut Runtime<QueryFrame> {
        &mut self.runtime
    }
}

impl Db {
    /// Creates a database whose first package is the embedded `core`, or
    /// gives the internal errors for the items the compiler names that
    /// `core` lacks (see `lang`).
    pub fn new(fs: Box<dyn FileSystem>) -> Result<Self, Vec<Diagnostic>> {
        let mut db = Self {
            fs,
            lang: LangItems::unresolved(DefId::new(0)),
            sources: SourceMap::default(),
            interner: Interner::new(),
            packages: Vec::new(),
            defs: Vec::new(),
            block_scopes: Vec::new(),
            types: Types::new(),
            instances: Instances::default(),
            core_package: PackageId::new(0),
            libraries: Vec::new(),
            embedded: vec![Embedded {
                dir: PathBuf::from(CORE_DIR),
                paths: CORE_FILES.iter().map(|&(path, _)| path.to_string()).collect(),
            }],
            runtime: Runtime::default(),
            file_ast: Memo::default(),
            package_items: Memo::default(),
            def_map: Memo::default(),
            resolve_def: Memo::default(),
            generics: Memo::default(),
            fn_sig: Memo::default(),
            adt: Memo::default(),
            trait_def: Memo::default(),
            impl_header: Memo::default(),
            assoc_ty: Memo::default(),
            alias: Memo::default(),
            impl_table: Memo::default(),
            typed_body: Memo::default(),
            const_type: Memo::default(),
            mir_body: Memo::default(),
            checked_body: Memo::default(),
            inlined_body: Memo::default(),
            const_eval: Memo::default(),
            typed_comptime: Memo::default(),
            typed_instance: Memo::default(),
            envs: Envs::default(),
            statics: Statics::default(),
            reports: Reports::default(),
            escaping_params: Memo::default(),
            held: crate::fx::HashMap::default(),
            copies: crate::fx::HashMap::default(),
            holds: crate::fx::HashMap::default(),
            holds_decls: crate::fx::HashMap::default(),
            layout: Memo::default(),
        };
        for (path, text) in CORE_FILES {
            db.sources.add_text(&Path::new(CORE_DIR).join(path), text.to_string());
        }
        db.core_package = db.add_file("core", CORE_ROOT);
        db.lang = LangItems::resolve(&mut db)?;
        // The compiler fills `TypeInfo` by core's declarations; they must
        // agree with its tables before anything is described.
        if let Err(problem) = crate::reflect::validate(&mut db) {
            let what = "core's reflection types disagree with the compiler's tables";
            return Err(vec![Diagnostic::internal_detail(None, what, problem)]);
        }
        // Lowering writes the methods of the traits the compiler implements
        // by these tables; `core` must declare no other.
        if let Err(problem) = crate::mir::builtins::validate(&mut db) {
            let what = "core's built-in traits disagree with the compiler's tables";
            return Err(vec![Diagnostic::internal_detail(None, what, problem)]);
        }
        Ok(db)
    }

    pub fn core_package(&self) -> PackageId {
        self.core_package
    }

    /// An item bound at the root of `core`, public or not, such as the
    /// private functions the compiler's own trait implementations run.
    pub fn core_root(&mut self, name: &str) -> Option<DefId> {
        let name = self.interner.intern(name);
        let core = self.core_package;
        let root = self.package_items(core).root;
        let binding = *self.def_map(core).modules.get(&root)?.names.get(&name)?;
        (self.def(binding.def).package == core).then_some(binding.def)
    }

    /// The name of `def` when it is declared at module level in `core`,
    /// public or not. The compiler recognises its own traits, such as `Eq`
    /// and the private `Int`, by this name. The root of `core` binds every
    /// such item under its name, so no two share one.
    pub fn core_name(&self, def: DefId) -> Option<&str> {
        let data = self.def(def);
        let in_module = data
            .parent
            .is_some_and(|parent| self.def(parent).kind == DefKind::Module);
        if (data.package != self.core_package) || !in_module {
            return None;
        }
        data.name.map(|name| self.name(name))
    }

    // ---------------------------------------------------------------------
    // Inputs

    /// Registers a package by name and root file. Returns the existing
    /// package if one with this name was already added.
    pub fn add_file(&mut self, name: &str, root: impl Into<PathBuf>) -> PackageId {
        let name = self.interner.intern(name);
        if let Some(existing) = self.package_by_name(name) {
            return existing;
        }
        let id = PackageId::new(self.packages.len());
        self.packages
            .push(PackageInput { name, root: root.into(), deps: Vec::new() });
        id
    }

    /// Adds a library's package (spec 12.3): `name`, with `files` by path
    /// under its own directory, the root file `name.hxl` among them. Every
    /// package other than `core` and the libraries can name it; a library
    /// names `core` only.
    pub fn add_library(
        &mut self,
        name: &str,
        files: &'static [(&'static str, &'static str)],
    ) -> Result<PackageId, AddPackageError> {
        let files = files.iter().map(|&(path, text)| (path.to_string(), text.to_string()));
        let package = self.add_files(name, PathBuf::from(format!("<{name}>")), files)?;
        self.libraries.push(package);
        Ok(package)
    }

    /// Adds the package `name`, whose files the compiler is given rather
    /// than reading: `files`, by path under the directory `dir`, the root
    /// file `name.hxl` among them. The package's paths in diagnostics are
    /// under `dir`, such as a library file's path.
    pub fn add_files(
        &mut self,
        name: &str,
        dir: PathBuf,
        files: impl IntoIterator<Item = (String, String)>,
    ) -> Result<PackageId, AddPackageError> {
        let symbol = self.interner.intern(name);
        if self.package_by_name(symbol).is_some() {
            return Err(AddPackageError::Duplicate(name.to_string()));
        }
        let mut paths = Vec::new();
        for (path, text) in files {
            self.sources.add_text(&dir.join(&path), text);
            paths.push(path);
        }
        let package = self.add_file(name, dir.join(format!("{name}.hxl")));
        self.embedded.push(Embedded { dir, paths });
        Ok(package)
    }

    /// Whether `package` is a library's.
    pub fn is_library(&self, package: PackageId) -> bool {
        self.libraries.contains(&package)
    }

    /// Makes `package` depend on `dependency`, which it can then name.
    /// Refused when `dependency` already depends on `package`, directly or
    /// not, or is `package` itself.
    pub fn add_dependency(&mut self, package: PackageId, dependency: PackageId) -> Result<(), DependencyError> {
        if self.depends_on(dependency, package) {
            return Err(DependencyError::Cycle);
        }
        let deps = &mut self.packages[package.index()].deps;
        if !deps.contains(&dependency) {
            deps.push(dependency);
        }
        Ok(())
    }

    /// Whether `package` is `target` or depends on it, directly or not.
    fn depends_on(&self, package: PackageId, target: PackageId) -> bool {
        let mut stack = vec![package];
        let mut seen = Vec::new();
        while let Some(current) = stack.pop() {
            if current == target {
                return true;
            }
            if !seen.contains(&current) {
                seen.push(current);
                stack.extend(self.packages[current.index()].deps.iter().copied());
            }
        }
        false
    }

    /// The packages `package` can name: its dependencies and `core`, and,
    /// for a package other than `core` and the libraries, every library.
    pub fn visible_packages(&self, package: PackageId) -> Vec<PackageId> {
        let mut names = self.packages[package.index()].deps.clone();
        if package != self.core_package {
            names.push(self.core_package);
        }
        if (package != self.core_package) && !self.is_library(package) {
            for &library in &self.libraries {
                if !names.contains(&library) {
                    names.push(library);
                }
            }
        }
        names
    }

    pub fn package(&self, id: PackageId) -> &PackageInput {
        &self.packages[id.index()]
    }

    pub fn package_by_name(&self, name: Symbol) -> Option<PackageId> {
        self.packages.iter().position(|p| p.name == name).map(PackageId::new)
    }

    pub fn packages(&self) -> impl Iterator<Item = PackageId> + use<> {
        (0..self.packages.len()).map(PackageId::new)
    }

    /// Reads a source file once; later calls return the same file.
    pub fn load_file(&mut self, path: &Path) -> Option<FileId> {
        self.sources.load(self.fs.as_ref(), path)
    }

    /// The files and directories in the directory `dir`, sorted by name.
    /// Under `CORE_DIR` they are `core`'s embedded files, and under a
    /// library's directory its own.
    pub fn fs_entries(&self, dir: &Path) -> Vec<crate::source::DirEntry> {
        let found = self
            .embedded
            .iter()
            .find_map(|embedded| Some((dir.strip_prefix(&embedded.dir).ok()?, &embedded.paths)));
        let Some((inside, paths)) = found else { return self.fs.entries(dir) };
        let mut entries: Vec<crate::source::DirEntry> = Vec::new();
        for path in paths {
            let Ok(rest) = Path::new(path).strip_prefix(inside) else { continue };
            let mut parts = rest.components();
            let Some(first) = parts.next() else { continue };
            let entry = crate::source::DirEntry {
                name: first.as_os_str().to_string_lossy().into_owned(),
                is_dir: parts.next().is_some(),
            };
            if !entries.contains(&entry) {
                entries.push(entry);
            }
        }
        entries.sort();
        entries
    }

    // ---------------------------------------------------------------------
    // Arenas

    /// The module, impl, trait or function that holds `def`; a package's
    /// root module, held by nothing, is its own. Every item and member has
    /// a holder, so this answers for any definition.
    pub fn container(&self, def: DefId) -> DefId {
        self.def(def).parent.unwrap_or(def)
    }

    pub fn def(&self, id: DefId) -> &DefData {
        &self.defs[id.index()]
    }

    /// The definition numbered `index` (`DefId::index`), if there is one:
    /// how a `module` value or a `Decl` computed at compile time names it.
    pub fn def_at(&self, index: u64) -> Option<DefId> {
        let index = usize::try_from(index).ok()?;
        (index < self.defs.len()).then(|| DefId::new(index))
    }

    pub(crate) fn alloc_def(&mut self, data: DefData) -> DefId {
        let id = DefId::new(self.defs.len());
        self.defs.push(data);
        id
    }

    pub fn block_scope(&self, id: BlockScopeId) -> &BlockScope {
        &self.block_scopes[id.index()]
    }

    pub(crate) fn alloc_block_scope(&mut self, scope: BlockScope) -> BlockScopeId {
        let id = BlockScopeId::new(self.block_scopes.len());
        self.block_scopes.push(scope);
        id
    }

    pub fn name(&self, symbol: Symbol) -> &str {
        self.interner.resolve(symbol)
    }

    // ---------------------------------------------------------------------
    // Queries. None of these can ask for themselves: files only parse,
    // collection reads files, import resolution reads collections and the
    // import resolution of the packages it depends on, which form no cycle,
    // and body resolution reads import resolution. A cycle here is an
    // internal error, with an empty result that carries it.

    pub fn file_ast(&mut self, file: FileId) -> Rc<ParsedFile> {
        execute(
            self,
            file,
            QueryFrame::FileAst(file),
            |db| &mut db.file_ast,
            compute_file_ast,
        )
        .unwrap_or_else(|cycle| {
            let _ = self.cycle(cycle);
            Rc::new(ParsedFile { file, ast: Ast::default(), diagnostics: Vec::new() })
        })
    }

    pub fn package_items(&mut self, package: PackageId) -> Rc<PackageItems> {
        execute(
            self,
            package,
            QueryFrame::PackageItems(package),
            |db| &mut db.package_items,
            resolve::package_items,
        )
        .unwrap_or_else(|_| {
            resolve::package_items_cycle(
                self,
                package,
                Diagnostic::internal(None, "collecting a package's items asked for itself"),
            )
        })
    }

    pub fn def_map(&mut self, package: PackageId) -> Rc<DefMap> {
        execute(
            self,
            package,
            QueryFrame::DefMap(package),
            |db| &mut db.def_map,
            resolve::def_map,
        )
        .unwrap_or_else(|_| {
            let modules = self
                .package_items(package)
                .modules
                .keys()
                .map(|&m| (m, Default::default()))
                .collect();
            let diagnostics = vec![Diagnostic::internal(
                None,
                "resolving a package's imports asked for itself",
            )];
            Rc::new(DefMap { package, modules, diagnostics })
        })
    }

    pub fn resolve_def(&mut self, def: DefId) -> Rc<DefResolution> {
        execute(
            self,
            def,
            QueryFrame::ResolveDef(def),
            |db| &mut db.resolve_def,
            resolve::resolve_def,
        )
        .unwrap_or_else(|_| {
            let diagnostics = vec![Diagnostic::internal(
                None,
                "resolving a definition's names asked for itself",
            )];
            Rc::new(DefResolution { diagnostics, ..Default::default() })
        })
    }

    // ---------------------------------------------------------------------
    // Signature queries, computed in `sema::items`. These can reach
    // themselves, as in `trait A(T: type(A))` or `const X: type = Self::X`.
    // Generic parameters, fields and trait definitions met again while
    // they are worked out are taken to be empty, so a type that names
    // itself, as `Node(T)` does inside its own fields, can be checked; the
    // check that closed the loop reports anything that then fails to fit.
    // Any other cycle is reported where it closed (`Db::cycle`), and gives
    // the error type made from that report.

    /// Reports the cycle `cycle`: a query asked for itself, so what the
    /// definition it is about needs depends on itself. That is an error
    /// in the program for a query about one definition's signature or
    /// body, and an internal error for any other, which never reaches
    /// itself. Gives the proof.
    fn cycle(&mut self, cycle: Cycle<QueryFrame>) -> Reported {
        let frame = cycle.frames.last().copied();
        let (def, what) = match frame {
            Some(QueryFrame::FnSig(def)) => (def, "the signature of"),
            Some(QueryFrame::ImplHeader(def)) => (def, "the header of"),
            Some(QueryFrame::AssocTy(def)) => (def, "the associated type"),
            Some(QueryFrame::TypedBody(def)) => (def, "the body of"),
            Some(QueryFrame::TypedComptime(key)) => (key.owner, "a value computed at compile time in"),
            Some(QueryFrame::TypedInstance(id)) if let Some(owner) = self.instances.get(id).owner() => {
                (owner, "the body, for these arguments, of")
            }
            _ => {
                let what = "a query that never reaches itself asked for itself";
                return self.internal_error(Diagnostic::internal(None, what));
            }
        };
        let name = crate::sema::display::def_name(self, def);
        let what = match name.is_empty() {
            true => format!("{what} this impl"),
            false => format!("{what} `{name}`"),
        };
        let at = (self.def(def).file, self.def(def).name_span);
        self.late_diagnostic(Diagnostic::sema(
            at.0,
            at.1,
            crate::sema::errors::SemaErrorKind::DependsOnItself { what },
        ))
    }

    pub fn generics(&mut self, def: DefId) -> Rc<Generics> {
        execute(
            self,
            def,
            QueryFrame::Generics(def),
            |db| &mut db.generics,
            items::generics,
        )
        .unwrap_or_default()
    }

    pub fn fn_sig(&mut self, def: DefId) -> Rc<FnSig> {
        execute(self, def, QueryFrame::FnSig(def), |db| &mut db.fn_sig, items::fn_sig).unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(FnSig {
                params: Vec::new(),
                ret: self.types.error(reported),
                attrs: Default::default(),
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn adt(&mut self, def: DefId) -> Rc<Adt> {
        execute(self, def, QueryFrame::Adt(def), |db| &mut db.adt, items::adt).unwrap_or_else(|_| {
            Rc::new(Adt {
                kind: AdtKind::Struct(Vec::new()),
                attrs: Default::default(),
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn trait_def(&mut self, def: DefId) -> Rc<TraitDef> {
        execute(
            self,
            def,
            QueryFrame::TraitDef(def),
            |db| &mut db.trait_def,
            items::trait_def,
        )
        .unwrap_or_default()
    }

    pub fn impl_header(&mut self, def: DefId) -> Rc<ImplHeader> {
        execute(
            self,
            def,
            QueryFrame::ImplHeader(def),
            |db| &mut db.impl_header,
            items::impl_header,
        )
        .unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(ImplHeader {
                inherent: false,
                trait_ref: None,
                self_ty: self.types.error(reported),
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn assoc_ty(&mut self, def: DefId) -> Rc<AssocTy> {
        execute(
            self,
            def,
            QueryFrame::AssocTy(def),
            |db| &mut db.assoc_ty,
            items::assoc_ty,
        )
        .unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(AssocTy {
                ty: Some(self.types.error(reported)),
                diagnostics: Vec::new(),
            })
        })
    }

    /// What the constant with parameters `def` is to the types that use
    /// it (see `sema::alias`), or `None` while it is being worked out,
    /// which means its value uses itself.
    pub fn alias(&mut self, def: DefId) -> Option<Alias> {
        execute(self, def, QueryFrame::Alias(def), |db| &mut db.alias, alias::alias).ok()
    }

    /// Every impl in the compilation, filed by trait and type constructor.
    pub fn impl_table(&mut self) -> Rc<ImplTable> {
        execute(
            self,
            (),
            QueryFrame::ImplTable,
            |db| &mut db.impl_table,
            impls::impl_table,
        )
        .unwrap_or_else(|cycle| {
            // Impl headers are lowered without asking for impls.
            let _ = self.cycle(cycle);
            Rc::default()
        })
    }

    // ---------------------------------------------------------------------
    // Body queries, computed in `sema::check`. A constant without a type
    // annotation takes the type of its value, so constants that use each
    // other's values form a cycle; `const_type` gives `None` then, and the
    // use that closed the cycle reports it.

    /// The typed body of a function or constant.
    pub fn typed_body(&mut self, def: DefId) -> Rc<Thir> {
        execute(
            self,
            def,
            QueryFrame::TypedBody(def),
            |db| &mut db.typed_body,
            check::typed_body,
        )
        .unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(Thir::with_error(reported))
        })
    }

    /// The type of a constant, or `None` when it depends on itself.
    pub fn const_type(&mut self, def: DefId) -> Option<TyId> {
        execute(
            self,
            def,
            QueryFrame::ConstType(def),
            |db| &mut db.const_type,
            check::const_type,
        )
        .ok()
        .flatten()
    }

    /// The MIR body of an instance, lowered from its checked body, before
    /// the move check: asked for only by `checked_body`, through which
    /// everything else gets a body.
    fn mir_body(&mut self, id: InstanceId) -> Rc<Body> {
        execute(
            self,
            id,
            QueryFrame::MirBody(id),
            |db| &mut db.mir_body,
            |db, id| Rc::new(lower::mir_body(db, id)),
        )
        .unwrap_or_else(|cycle| {
            // Lowering one body never needs another.
            let reported = self.cycle(cycle);
            Rc::new(Body::broken(self, id, reported))
        })
    }

    /// The MIR body of an instance once it passed the move check: the only
    /// way the comptime machine and code generation get a body, so no code
    /// that breaks a move rule ever runs (see `mir::moves`). Its move
    /// errors otherwise, which are kept with the database too (`report`),
    /// since it may be asked for where no item is being checked, as by a
    /// constant read in a type. A body that met an internal error while it
    /// was lowered gives no errors here: the database keeps that one.
    pub fn checked_body(&mut self, id: InstanceId) -> Checked {
        execute(
            self,
            id,
            QueryFrame::CheckedBody(id),
            |db| &mut db.checked_body,
            |db, id| {
                let body = db.mir_body(id);
                if let Some(reported) = body.broken {
                    return Err(Unchecked { errors: Rc::from([]), reported, erroneous: None });
                }
                // Every assumption the interpreter and the back ends make of
                // a body is checked here, once: a body that breaks one is a
                // compiler bug, and never runs or is compiled.
                if let Lowering::Instance(_) = body.source {
                    match mir::verify::check(db, &body) {
                        Ok(()) => {}
                        Err(mir::verify::Unverified::Erroneous(reported)) => {
                            return Err(Unchecked {
                                errors: Rc::from([]),
                                reported,
                                erroneous: Some(body),
                            });
                        }
                        Err(mir::verify::Unverified::Malformed(problem)) => {
                            let at = mir::instance::item_at(db, db.instances.get(id).item);
                            let what = "a lowered body breaks an invariant of MIR";
                            let reported = db.internal_error(Diagnostic::internal_detail(at, what, problem));
                            return Err(Unchecked { errors: Rc::from([]), reported, erroneous: None });
                        }
                    }
                }
                let errors = mir::moves::check(db, &body);
                let Some(&first) = errors.first().as_ref() else { return Ok(body) };
                let mut reported = db.late_diagnostic(first.clone());
                for error in &errors[1..] {
                    reported = db.late_diagnostic(error.clone());
                }
                Err(Unchecked { errors: errors.into(), reported, erroneous: None })
            },
        )
        .unwrap_or_else(|cycle| {
            // Checking one body never needs another.
            let reported = self.cycle(cycle);
            Err(Unchecked { errors: Rc::from([]), reported, erroneous: None })
        })
    }

    /// The body the VM back end compiles: the MIR body with its calls of
    /// small functions inlined (see `mir::inline`).
    pub fn inlined_body(&mut self, id: InstanceId) -> Rc<Body> {
        match self.try_inlined_body(id) {
            Some(body) => body,
            None => {
                // A body is inlined on its own before any call of it.
                let what = "a body is inlined while it is being inlined";
                let reported = self.internal_error(Diagnostic::internal(None, what));
                Rc::new(Body::broken(self, id, reported))
            }
        }
    }

    /// The inlined body, or `None` when it is already being inlined
    /// further up, as for a call that reaches itself.
    pub fn try_inlined_body(&mut self, id: InstanceId) -> Option<Rc<Body>> {
        execute(
            self,
            id,
            QueryFrame::InlinedBody(id),
            |db| &mut db.inlined_body,
            |db, id| Rc::new(mir::inline::inlined_body(db, id)),
        )
        .ok()
    }

    /// The typed form of an expression inside a body that is computed at
    /// compile time on its own, such as a comptime argument (see
    /// `sema::check::typed_comptime`).
    pub fn typed_comptime(&mut self, key: ComptimeExpr) -> Rc<Thir> {
        execute(
            self,
            key,
            QueryFrame::TypedComptime(key),
            |db| &mut db.typed_comptime,
            check::typed_comptime,
        )
        .unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(Thir::with_error(reported))
        })
    }

    /// The typed body of an instance whose body depends on its generic
    /// arguments (see `sema::check::typed_instance`).
    pub fn typed_instance(&mut self, id: InstanceId) -> Rc<Thir> {
        execute(
            self,
            id,
            QueryFrame::TypedInstance(id),
            |db| &mut db.typed_instance,
            check::typed_instance,
        )
        .unwrap_or_else(|cycle| {
            let reported = self.cycle(cycle);
            Rc::new(Thir::with_error(reported))
        })
    }

    /// The value of a `const` item instance, computed at compile time
    /// (see `comptime`). Asking for it while it is being computed means
    /// its value depends on itself.
    pub fn const_eval(&mut self, id: InstanceId) -> Rc<ConstResult> {
        execute(
            self,
            id,
            QueryFrame::ConstEval(id),
            |db| &mut db.const_eval,
            |db, id| Rc::new(comptime::const_eval(db, id)),
        )
        .unwrap_or_else(|_| Rc::new(Err(ConstError::Cycle)))
    }

    /// Reports `diagnostic`, found by the query whose list is `sink`, and
    /// gives the proof (see `diagnostics::Reports`).
    pub fn report(&mut self, sink: &mut Vec<Diagnostic>, diagnostic: Diagnostic) -> Reported {
        self.reports.report(sink, diagnostic)
    }

    /// Keeps a problem found outside any query that could hold it.
    pub fn late_diagnostic(&mut self, diagnostic: Diagnostic) -> Reported {
        self.reports.keep(diagnostic)
    }

    /// Keeps an internal error (see `diagnostics`): a state the compiler
    /// believes cannot happen. Every package reports it, so it always
    /// stops the compile.
    pub fn internal_error(&mut self, diagnostic: Diagnostic) -> Reported {
        self.reports.keep(diagnostic)
    }

    /// The declaration of `def`, an item, when `pick` accepts its kind,
    /// with the AST of its file. A query about one kind of definition is
    /// asked only for definitions of that kind, so anything else is an
    /// internal error at `def`, named by `what`, and the proof is given.
    pub fn item_kind<T>(
        &mut self,
        def: DefId,
        pick: impl FnOnce(ItemKind) -> Option<T>,
        what: &'static str,
    ) -> Result<(Rc<ParsedFile>, T), Reported> {
        let data = self.def(def).clone();
        let parsed = self.file_ast(data.file);
        match data.item.and_then(|item| pick(parsed.ast[item].kind)) {
            Some(decl) => Ok((parsed, decl)),
            None => Err(self.internal_error(Diagnostic::internal(Some((data.file, data.name_span)), what))),
        }
    }

    /// The proof that `diagnostics`, another query's list, holds an error:
    /// each is kept, so the compile fails whether or not anything collects
    /// that query's list. `None` for an empty list.
    pub fn reported_in(&mut self, diagnostics: &[Diagnostic]) -> Option<Reported> {
        let mut reported = None;
        for diagnostic in diagnostics {
            reported = Some(self.reports.vouch(diagnostic.clone()));
        }
        reported
    }

    /// The proof that an error is reported among `diagnostics`, where the
    /// compiler holds one always is when `what` happens: a parse error
    /// node, say, among its file's parse errors. If none is there, that
    /// belief is wrong, and it is kept as an internal error at `at`.
    pub fn reported_among(
        &mut self,
        diagnostics: &[Diagnostic],
        at: Option<(FileId, Span)>,
        what: &'static str,
    ) -> Reported {
        match self.reported_in(diagnostics) {
            Some(reported) => reported,
            None => self.internal_error(Diagnostic::internal(at, what)),
        }
    }

    /// The proof that the typed body `thir` has an error: one of its own
    /// diagnostics, kept, or an error node. `None` for a body without
    /// errors.
    pub fn body_errors(&mut self, thir: &Thir) -> Option<Reported> {
        self.reported_in(&thir.diagnostics).or_else(|| thir.error_node())
    }

    /// Every diagnostic given a proof so far: once one is, the compile
    /// fails, whenever it was found.
    pub fn reported(&self) -> &[Diagnostic] {
        self.reports.all()
    }

    /// How many query cycles have been met so far (see
    /// `query::Runtime::cycles`).
    pub fn cycles_seen(&mut self) -> u64 {
        self.runtime.cycles()
    }

    /// For each parameter of an instance's body, whether what is passed for
    /// it may outlive the call (see `mir::escape`). A body that reaches
    /// itself through calls is answered conservatively: every parameter.
    pub fn escaping_params(&mut self, id: InstanceId) -> Rc<[bool]> {
        let found = execute(
            self,
            id,
            QueryFrame::EscapingParams(id),
            |db| &mut db.escaping_params,
            mir::escape::escaping_params,
        );
        found.unwrap_or_else(|_| mir::escape::assume_escaping(self, id))
    }

    /// The layout of a sized, monomorphic type (see `layout`).
    pub fn layout(&mut self, ty: TyId) -> Rc<Layout> {
        execute(
            self,
            ty,
            QueryFrame::Layout(ty),
            |db| &mut db.layout,
            |db, ty| Rc::new(layout::compute(db, ty)),
        )
        .unwrap_or_else(|cycle| {
            // A layout reaches itself only through a struct or union that
            // holds itself by value, which `layout::compute` stops at.
            let _ = self.cycle(cycle);
            Rc::new(layout::zero())
        })
    }

    /// Whether the query `frame` is being computed further up the stack.
    pub fn is_active(&mut self, frame: QueryFrame) -> bool {
        self.runtime.active().contains(&frame)
    }

    /// The item whose `where` facts apply now (spec 7.4), with those of the
    /// impl or trait it is in: the one whose signature, fields or body the
    /// innermost query checks. Any other innermost query, as another
    /// item's signature, sees no facts.
    pub fn fact_scope(&mut self) -> Option<DefId> {
        let frame = *self.runtime.active().last()?;
        match frame {
            QueryFrame::FnSig(def) | QueryFrame::TypedBody(def) | QueryFrame::Adt(def) | QueryFrame::AssocTy(def) => {
                Some(def)
            }
            // A `where` predicate is a check on the arguments, so it reads
            // the associated types themselves, as `J::Item == I::Item`
            // does, which its facts would make the same.
            QueryFrame::TypedComptime(key) if self.generics(key.owner).preds.contains(&key.expr) => None,
            QueryFrame::TypedComptime(key) => Some(key.owner),
            QueryFrame::TypedInstance(id)
            | QueryFrame::MirBody(id)
            | QueryFrame::CheckedBody(id)
            | QueryFrame::InlinedBody(id)
            | QueryFrame::ConstEval(id)
            | QueryFrame::EscapingParams(id) => match self.instances.get(id).item {
                crate::mir::instance::Item::Def(def) => Some(def),
                crate::mir::instance::Item::Comptime(key) => Some(key.owner),
                crate::mir::instance::Item::Closure(closure) => Some(closure.owner),
                _ => None,
            },
            _ => None,
        }
    }

    /// The signature diagnostics of one definition.
    fn signature_diagnostics(&mut self, def: DefId) -> Vec<Diagnostic> {
        let mut out = crate::sema::attrs::diagnostics(self, def);
        let kind = self.def(def).kind;
        match kind {
            DefKind::Fn => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(predicates::diagnostics(self, def));
                out.extend(self.fn_sig(def).diagnostics.iter().cloned());
                out.extend(self.typed_body(def).diagnostics.iter().cloned());
            }
            DefKind::Struct | DefKind::Union => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(predicates::diagnostics(self, def));
                out.extend(self.adt(def).diagnostics.iter().cloned());
                if crate::sema::sized::contains_itself(self, def) {
                    out.push(crate::sema::sized::contains_itself_error(self, def));
                } else if self.adt(def).attrs.resource {
                    out.extend(items::resource_diagnostics(self, def));
                }
            }
            DefKind::Enum => out.extend(self.adt(def).diagnostics.iter().cloned()),
            DefKind::Trait => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(predicates::diagnostics(self, def));
                out.extend(self.trait_def(def).diagnostics.iter().cloned());
            }
            DefKind::Impl => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(predicates::diagnostics(self, def));
                out.extend(self.impl_header(def).diagnostics.iter().cloned());
                out.extend(impls::check_impl(self, def));
            }
            DefKind::Const if items::is_assoc_type(self, def) => {
                out.extend(self.assoc_ty(def).diagnostics.iter().cloned());
            }
            DefKind::Const => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(self.typed_body(def).diagnostics.iter().cloned());
            }
            DefKind::Module => {}
        }
        out
    }

    /// Every diagnostic for a package, in source order: lexing, parsing,
    /// collection, imports, name resolution, signatures, bodies, and MIR's
    /// checks, then every internal error, whatever file it is in, so one
    /// always stops the compile. MIR's checks run only once every package
    /// is free of earlier errors, because lowering needs checked bodies;
    /// they cover the bodies reachable from the package's roots (see
    /// `mir::mono`), each move-checked before it is used
    /// (`Db::checked_body`), and every generic function and constant of
    /// the package on its own (see `mir::moves::check_generic`). What the
    /// package's program reaches is checked whatever package holds it, so
    /// those errors, and every one the database keeps from outside any
    /// query (`late_diagnostic`, `internal_error`), are reported whatever
    /// file they are in: one in `core`, which nothing compiles on its own,
    /// still stops the compile. The driver fails the compile on anything
    /// else given a proof (`reported`).
    pub fn diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let mut out = self.package_diagnostics(package);
        for diagnostic in self.reports.outside() {
            if !out.contains(diagnostic) {
                out.push(diagnostic.clone());
            }
        }
        out.sort_by_key(|d| (d.file, d.span.start));
        out
    }

    /// `diagnostics` without those given a proof.
    fn package_diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let mut out = self.front_end_diagnostics(package);
        let packages: Vec<_> = self.packages().collect();
        let clean =
            packages.iter().all(|&p| self.front_end_diagnostics(p).is_empty()) && self.reports.outside().is_empty();
        if !clean {
            return out;
        }
        // Constants are computed before anything is lowered for the back
        // end: a constant that cannot be computed may leave a type without
        // its size.
        let constants = self.const_diagnostics(package);
        if !constants.is_empty() {
            out.extend(constants);
            return out;
        }
        // What the package's program reaches is checked whatever package
        // holds it, so an error in another package's file is the
        // package's too.
        let roots = mir::mono::roots(self, package);
        let program = mir::mono::collect(self, &roots);
        for diagnostic in program.diagnostics {
            if !out.contains(&diagnostic) {
                out.push(diagnostic);
            }
        }
        // Every generic function and constant is checked once on its own
        // too, so one that nothing instantiates is checked as well.
        let defs = self.package_items(package).defs.clone();
        for def in defs {
            // An associated type is a type, never a value with a body.
            let written = match self.def(def).kind {
                DefKind::Fn => mir::mono::has_body(self, def),
                DefKind::Const => mir::mono::has_body(self, def) && !items::is_assoc_type(self, def),
                _ => false,
            };
            if !written || items::identity_args(self, def).is_empty() {
                continue;
            }
            for diagnostic in mir::moves::check_generic(self, def) {
                if !out.contains(&diagnostic) {
                    out.push(diagnostic);
                }
            }
        }
        out
    }

    /// The errors of computing each constant of `package` that has a
    /// value of its own: one outside any impl or trait, with no generic
    /// parameters.
    fn const_diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let defs = self.package_items(package).defs.clone();
        let mut out = Vec::new();
        for def in defs {
            // An associated constant of an impl or trait is read through its
            // trait (`assoc_ty`), not computed on its own.
            let associated = items::generic_parent(self, def).is_some();
            if (self.def(def).kind != DefKind::Const) || associated || !items::identity_args(self, def).is_empty() {
                continue;
            }
            if self.const_type(def).is_none() {
                continue;
            }
            let id = self.instances.intern(Instance::plain(def));
            if let Err(ConstError::Error(diagnostic)) = &*self.const_eval(id)
                && !out.contains(diagnostic)
            {
                out.push(diagnostic.clone());
            }
        }
        out
    }

    /// The problems found before MIR: lexing, parsing, name resolution and
    /// type checking.
    fn front_end_diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let items = self.package_items(package);
        let mut out = Vec::new();
        for &file in &items.files {
            out.extend(self.file_ast(file).diagnostics.iter().cloned());
        }
        out.extend(items.diagnostics.iter().cloned());
        out.extend(self.def_map(package).diagnostics.iter().cloned());
        for &def in &items.defs {
            out.extend(self.resolve_def(def).diagnostics.iter().cloned());
            out.extend(self.signature_diagnostics(def));
        }
        out.sort_by_key(|d| (d.file, d.span.start));
        out
    }
}

fn compute_file_ast(db: &mut Db, file: FileId) -> Rc<ParsedFile> {
    let text = db.sources.get(file).text.clone();
    let mut diagnostics = Vec::new();
    let ast = match tokenize(&text) {
        Ok(lexed) => {
            for error in &lexed.errors {
                diagnostics.push(match error.kind {
                    LexErrorKind::Internal { what } => Diagnostic::internal(Some((file, error.span)), what),
                    kind => Diagnostic {
                        file: Some(file),
                        span: error.span,
                        kind: DiagnosticKind::Lex(kind),
                    },
                });
            }
            let parsed = parse(&text, lexed, &mut db.interner);
            for error in &parsed.errors {
                diagnostics.push(match error.kind {
                    ParseErrorKind::Internal { what } => Diagnostic::internal(Some((file, error.span)), what),
                    kind => Diagnostic {
                        file: Some(file),
                        span: error.span,
                        kind: DiagnosticKind::Parse(kind),
                    },
                });
            }
            parsed.ast
        }
        Err(_) => {
            diagnostics.push(Diagnostic {
                file: Some(file),
                span: Span::default(),
                kind: DiagnosticKind::SourceTooLarge,
            });
            Ast::default()
        }
    };
    Rc::new(ParsedFile { file, ast, diagnostics })
}

/// Calls from an earlier stage into a later one. Type checking needs
/// values the interpreter computes and substitutions MIR instances carry,
/// and layout needs field types with arguments filled in; going through
/// these methods keeps each such dependency in one place, so the stages
/// can be split apart along them.
impl Db {
    /// The type the type function `def` gives for `args`; see
    /// `comptime::type_call`.
    pub fn type_call(&mut self, def: DefId, args: List<Arg>) -> Option<TyId> {
        comptime::type_call(self, def, args)
    }

    /// The type the instance `id` gives; see `comptime::type_value`.
    pub fn type_value(&mut self, id: InstanceId) -> TypeValue {
        comptime::type_value(self, id)
    }

    /// The value of the constant `def` for use inside a type; see
    /// `comptime::const_in_type`.
    pub fn const_in_type(&mut self, def: DefId) -> InType {
        comptime::const_in_type(self, def)
    }

    /// A computed value as a comptime argument holds it; see
    /// `comptime::as_argument`.
    pub fn as_argument(&mut self, value: Static) -> Poly {
        comptime::as_argument(self, value)
    }

    /// The items a `comptime for` unrolls, when there are at most
    /// `allowed`; see `comptime::items`.
    pub fn static_items(&mut self, value: &Static, allowed: u64) -> Result<Vec<Static>, comptime::NoItems> {
        comptime::items(self, value, allowed)
    }

    /// The substitution of an instance's arguments for its item's
    /// parameters; see `mir::instance::subst`.
    pub fn instance_subst(&mut self, instance: &Instance) -> Subst {
        mir::instance::subst(self, instance)
    }

    /// The element type of an array or a slice; see
    /// `mir::types::element`.
    pub fn element(&mut self, ty: TyId) -> Option<TyId> {
        mir::types::element(self, ty)
    }

    /// The field types of `ty` with its arguments filled in, and whether it
    /// is a union; see `mir::types::fields`.
    pub fn fields(&mut self, ty: TyId) -> Option<(Vec<TyId>, bool)> {
        mir::types::fields(self, ty)
    }
}
