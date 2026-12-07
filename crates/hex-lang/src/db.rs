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
    diagnostics::{Diagnostic, DiagnosticKind},
    layout::{self, Layout},
    mir::{
        self, Body, Instance, InstanceId, Instances, Item,
        instance::{ComptimeExpr, Envs},
        lower,
    },
    query::{Memo, QueryDb, Runtime, execute},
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
    syntax::{
        ast::{Ast, Visibility},
        lexer::tokenize,
        parser::parse,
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

/// Why a library's package could not be added.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AddLibraryError {
    #[error("a package named `{0}` is already added")]
    Duplicate(String),
}

/// Files the compiler holds itself rather than reading: `core`'s, and each
/// library's, under a directory of their own named `<name>`.
struct Embedded {
    dir: PathBuf,
    files: &'static [(&'static str, &'static str)],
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
    InlinedBody(InstanceId),
    ConstEval(InstanceId),
    TypedComptime(ComptimeExpr),
    TypedInstance(InstanceId),
    EscapingParams(InstanceId),
    Layout(TyId),
}

/// The directory the embedded `core` package's files are registered under.
const CORE_DIR: &str = "<core>";
/// The path of `core`'s root file.
pub const CORE_ROOT: &str = "<core>/core.hxl";

/// The files of the embedded `core` package, by path under `CORE_DIR`:
/// the root file, then one module per file in `core/` (spec 11.5).
const CORE_FILES: &[(&str, &str)] = &[
    ("core.hxl", include_str!("core.hxl")),
    ("core/builtins.hxl", include_str!("core/builtins.hxl")),
    ("core/cmp.hxl", include_str!("core/cmp.hxl")),
    ("core/debug.hxl", include_str!("core/debug.hxl")),
    ("core/fmt.hxl", include_str!("core/fmt.hxl")),
    ("core/hash.hxl", include_str!("core/hash.hxl")),
    ("core/iter.hxl", include_str!("core/iter.hxl")),
    ("core/list.hxl", include_str!("core/list.hxl")),
    ("core/map.hxl", include_str!("core/map.hxl")),
    ("core/marker.hxl", include_str!("core/marker.hxl")),
    ("core/mem.hxl", include_str!("core/mem.hxl")),
    ("core/num.hxl", include_str!("core/num.hxl")),
    ("core/ops.hxl", include_str!("core/ops.hxl")),
    ("core/reflect.hxl", include_str!("core/reflect.hxl")),
    ("core/runtime.hxl", include_str!("core/runtime.hxl")),
    ("core/slice.hxl", include_str!("core/slice.hxl")),
    ("core/text.hxl", include_str!("core/text.hxl")),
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
    inlined_body: Memo<InstanceId, Rc<Body>>,
    const_eval: Memo<InstanceId, Rc<ConstResult>>,
    typed_comptime: Memo<ComptimeExpr, Rc<Thir>>,
    typed_instance: Memo<InstanceId, Rc<Thir>>,
    /// The environments of expressions computed at compile time on
    /// their own (see `mir::instance::ComptimeExpr`).
    pub envs: Envs,
    /// Values computed at compile time that comptime arguments hold.
    pub statics: Statics,
    /// Problems found outside any query that could hold them, such as a
    /// type function that fails once a substitution gives it concrete
    /// arguments. Each is reported with the package of its file.
    late: Vec<Diagnostic>,
    escaping_params: Memo<InstanceId, Rc<[bool]>>,
    layout: Memo<TyId, Rc<Layout>>,
}

impl QueryDb for Db {
    type Frame = QueryFrame;

    fn runtime(&mut self) -> &mut Runtime<QueryFrame> {
        &mut self.runtime
    }
}

impl Db {
    /// Creates a database whose first package is the embedded `core`.
    pub fn new(fs: Box<dyn FileSystem>) -> Self {
        let mut db = Self {
            fs,
            sources: SourceMap::default(),
            interner: Interner::new(),
            packages: Vec::new(),
            defs: Vec::new(),
            block_scopes: Vec::new(),
            types: Types::new(),
            instances: Instances::default(),
            core_package: PackageId::new(0),
            libraries: Vec::new(),
            embedded: vec![Embedded { dir: PathBuf::from(CORE_DIR), files: CORE_FILES }],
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
            inlined_body: Memo::default(),
            const_eval: Memo::default(),
            typed_comptime: Memo::default(),
            typed_instance: Memo::default(),
            envs: Envs::default(),
            statics: Statics::default(),
            late: Vec::new(),
            escaping_params: Memo::default(),
            layout: Memo::default(),
        };
        for (path, text) in CORE_FILES {
            db.sources.add_text(&Path::new(CORE_DIR).join(path), text.to_string());
        }
        db.core_package = db.add_file("core", CORE_ROOT);
        db
    }

    pub fn core_package(&self) -> PackageId {
        self.core_package
    }

    /// A `pub` item bound at the root of `core`, such as `Call`.
    pub fn core_item(&mut self, name: &str) -> Option<DefId> {
        let name = self.interner.intern(name);
        let core = self.core_package;
        let root = self.package_items(core).root;
        let binding = *self.def_map(core).modules.get(&root)?.names.get(&name)?;
        (binding.vis == Visibility::Pub && self.def(binding.def).package == core).then_some(binding.def)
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
    ) -> Result<PackageId, AddLibraryError> {
        let symbol = self.interner.intern(name);
        if self.package_by_name(symbol).is_some() {
            return Err(AddLibraryError::Duplicate(name.to_string()));
        }
        let dir = PathBuf::from(format!("<{name}>"));
        for (path, text) in files {
            self.sources.add_text(&dir.join(path), text.to_string());
        }
        let package = self.add_file(name, dir.join(format!("{name}.hxl")));
        self.embedded.push(Embedded { dir, files });
        self.libraries.push(package);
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
            .find_map(|embedded| Some((dir.strip_prefix(&embedded.dir).ok()?, embedded.files)));
        let Some((inside, files)) = found else { return self.fs.entries(dir) };
        let mut entries: Vec<crate::source::DirEntry> = Vec::new();
        for (path, _) in files {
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

    pub fn def(&self, id: DefId) -> &DefData {
        &self.defs[id.index()]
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
    // collection reads files, import resolution reads collections, and body
    // resolution reads import resolution. A cycle here is a compiler bug.

    pub fn file_ast(&mut self, file: FileId) -> Rc<ParsedFile> {
        execute(
            self,
            file,
            QueryFrame::FileAst(file),
            |db| &mut db.file_ast,
            compute_file_ast,
        )
        .expect("parsing does not depend on other queries")
    }

    pub fn package_items(&mut self, package: PackageId) -> Rc<PackageItems> {
        execute(
            self,
            package,
            QueryFrame::PackageItems(package),
            |db| &mut db.package_items,
            resolve::package_items,
        )
        .expect("item collection only reads files")
    }

    pub fn def_map(&mut self, package: PackageId) -> Rc<DefMap> {
        execute(
            self,
            package,
            QueryFrame::DefMap(package),
            |db| &mut db.def_map,
            resolve::def_map,
        )
        .expect("import resolution only reads item collections")
    }

    pub fn resolve_def(&mut self, def: DefId) -> Rc<DefResolution> {
        execute(
            self,
            def,
            QueryFrame::ResolveDef(def),
            |db| &mut db.resolve_def,
            resolve::resolve_def,
        )
        .expect("body resolution only reads import resolution")
    }

    // ---------------------------------------------------------------------
    // Signature queries, computed in `sema::items`. These can reach
    // themselves, as in `trait A(T: type(A))` or `const X: type = Self::X`.
    // A cycle gives an empty or error result with no diagnostic; the
    // query that closed the cycle reports whatever then fails to fit.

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
        execute(self, def, QueryFrame::FnSig(def), |db| &mut db.fn_sig, items::fn_sig).unwrap_or_else(|_| {
            Rc::new(FnSig {
                params: Vec::new(),
                ret: TyId::ERROR,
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
        .unwrap_or_else(|_| {
            Rc::new(ImplHeader {
                inherent: false,
                trait_ref: None,
                self_ty: TyId::ERROR,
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
        .unwrap_or_else(|_| Rc::new(AssocTy { ty: None, diagnostics: Vec::new() }))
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
        .expect("impl headers are lowered without asking for impls")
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
        .unwrap_or_default()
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

    /// The MIR body of an instance, lowered from its checked body. Only
    /// asked for instances of bodies without errors.
    pub fn mir_body(&mut self, id: InstanceId) -> Rc<Body> {
        execute(
            self,
            id,
            QueryFrame::MirBody(id),
            |db| &mut db.mir_body,
            |db, id| Rc::new(lower::mir_body(db, id)),
        )
        .expect("lowering one body never needs another")
    }

    /// The body the VM back end compiles: the MIR body with its calls of
    /// small functions inlined (see `mir::inline`).
    pub fn inlined_body(&mut self, id: InstanceId) -> Rc<Body> {
        self.try_inlined_body(id)
            .expect("a body is inlined on its own before any call of it")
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
        .unwrap_or_default()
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
        .unwrap_or_default()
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

    /// Keeps a problem found outside any query (see `late`).
    pub fn late_diagnostic(&mut self, diagnostic: Diagnostic) {
        if !self.late.contains(&diagnostic) {
            self.late.push(diagnostic);
        }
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
        .expect("the checker rejects types that contain themselves by value")
    }

    /// Whether the query `frame` is being computed further up the stack.
    pub fn is_active(&mut self, frame: QueryFrame) -> bool {
        self.runtime.active().contains(&frame)
    }

    /// The signature diagnostics of one definition.
    fn signature_diagnostics(&mut self, def: DefId) -> Vec<Diagnostic> {
        let mut out = Vec::new();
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
                if items::contains_itself(self, def) {
                    let data = self.def(def).clone();
                    let name = self.name(data.name.expect("types are named")).to_string();
                    let kind = crate::sema::errors::SemaErrorKind::ContainsItself { name };
                    out.push(Diagnostic::sema(data.decl_file, data.name_span, kind));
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
    /// checks. MIR's checks run only once every package is free of earlier
    /// errors, because lowering needs checked bodies; they cover the bodies
    /// reachable from the package's roots (see `mir::mono`) that belong to
    /// the package, and the instances that cannot be lowered for the
    /// arguments a use gives them, reported in the package's files.
    pub fn diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let mut out = self.front_end_diagnostics(package);
        let clean = self.packages().all(|p| self.front_end_diagnostics(p).is_empty());
        if !clean {
            return out;
        }
        // Constants are computed before anything is lowered for the back
        // end: a constant that cannot be computed may leave a type without
        // its size.
        let constants = self.const_diagnostics(package);
        if !constants.is_empty() {
            out.extend(constants);
            out.sort_by_key(|d| (d.file, d.span.start));
            return out;
        }
        let roots = mir::mono::roots(self, package);
        let program = mir::mono::collect(self, &roots);
        for diagnostic in program.diagnostics {
            let file = diagnostic.file;
            let ours = file.is_some_and(|file| self.package_items(package).files.contains(&file));
            if ours && !out.contains(&diagnostic) {
                out.push(diagnostic);
            }
        }
        for id in program.instances {
            let owner = self.instances.get(id).owner();
            if owner.map(|def| self.def(def).package) != Some(package) {
                continue;
            }
            let body = self.mir_body(id);
            for diagnostic in mir::moves::check(self, &body) {
                if !out.contains(&diagnostic) {
                    out.push(diagnostic);
                }
            }
        }
        // Lowering the instances may run type functions for the first time.
        for diagnostic in self.late_in(package) {
            if !out.contains(&diagnostic) {
                out.push(diagnostic);
            }
        }
        out.sort_by_key(|d| (d.file, d.span.start));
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
            let id = self
                .instances
                .intern(Instance { item: Item::Def(def), args: List::EMPTY });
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
        out.extend(self.late_in(package));
        out.sort_by_key(|d| (d.file, d.span.start));
        out
    }

    /// The problems found outside any query (see `late`) in the files of
    /// `package`.
    fn late_in(&mut self, package: PackageId) -> Vec<Diagnostic> {
        let files = self.package_items(package).files.clone();
        self.late
            .iter()
            .filter(|d| d.file.is_some_and(|file| files.contains(&file)))
            .cloned()
            .collect()
    }
}

fn compute_file_ast(db: &mut Db, file: FileId) -> Rc<ParsedFile> {
    let text = db.sources.get(file).text.clone();
    let mut diagnostics = Vec::new();
    let ast = match tokenize(&text) {
        Ok(lexed) => {
            for error in &lexed.errors {
                diagnostics.push(Diagnostic {
                    file: Some(file),
                    span: error.span,
                    kind: DiagnosticKind::Lex(error.kind),
                });
            }
            let parsed = parse(&text, &lexed.tokens, &mut db.interner);
            for error in &parsed.errors {
                diagnostics.push(Diagnostic {
                    file: Some(file),
                    span: error.span,
                    kind: DiagnosticKind::Parse(error.kind),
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

    /// The elements of a computed array or slice an `inline for` unrolls;
    /// see `comptime::items`.
    pub fn static_items(&mut self, value: &Static) -> Option<Vec<Static>> {
        comptime::items(self, value)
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
