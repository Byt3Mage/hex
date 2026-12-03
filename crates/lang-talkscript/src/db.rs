//! The compilation database: inputs (packages and source files), interned
//! names, the definition and block-scope arenas, and one memo table per
//! query. Each query method here only routes through `query::execute` to
//! the function in the pass that computes it.

use std::{
    path::{Path, PathBuf},
    rc::Rc,
};

use crate::{
    diagnostics::{Diagnostic, DiagnosticKind},
    query::{Memo, QueryDb, Runtime, execute},
    resolve::{
        self, BlockScope, BlockScopeId, DefData, DefId, DefKind, DefMap, DefResolution, PackageId, PackageItems,
    },
    sema::{
        impls::{self, ImplTable},
        items::{self, Adt, AdtKind, AssocTy, FnSig, Generics, ImplHeader, TraitDef},
        ty::{TyId, Types},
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
    /// The package's root file, such as `game/main.tks`.
    pub root: PathBuf,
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
    ImplTable,
}

/// The path the embedded `core` package is registered under.
pub const CORE_ROOT: &str = "<core>/core.tks";
const CORE_SOURCE: &str = include_str!("core.tks");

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
    core_package: PackageId,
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
    impl_table: Memo<(), Rc<ImplTable>>,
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
            core_package: PackageId::new(0),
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
            impl_table: Memo::default(),
        };
        db.sources.add_text(Path::new(CORE_ROOT), CORE_SOURCE.to_string());
        db.core_package = db.add_package("core", CORE_ROOT);
        db
    }

    pub fn core_package(&self) -> PackageId {
        self.core_package
    }

    /// A `pub` item declared at the root of `core`, such as `Call`.
    pub fn core_item(&mut self, name: &str) -> Option<DefId> {
        let name = self.interner.intern(name);
        let core = self.core_package;
        let root = self.package_items(core).root;
        let binding = *self.def_map(core).modules.get(&root)?.names.get(&name)?;
        (binding.vis == Visibility::Pub && self.def(binding.def).package == core).then_some(binding.def)
    }

    /// The name of `def` when it is declared at the root of `core`, public
    /// or not. The compiler recognises its own traits, such as `Eq` and
    /// the private `Int`, by this name.
    pub fn core_name(&self, def: DefId) -> Option<&str> {
        let data = self.def(def);
        let at_root = data.parent.is_some_and(|parent| self.def(parent).parent.is_none());
        if data.package != self.core_package || !at_root {
            return None;
        }
        data.name.map(|name| self.name(name))
    }

    // ---------------------------------------------------------------------
    // Inputs

    /// Registers a package by name and root file. Returns the existing
    /// package if one with this name was already added.
    pub fn add_package(&mut self, name: &str, root: impl Into<PathBuf>) -> PackageId {
        let name = self.interner.intern(name);
        if let Some(existing) = self.package_by_name(name) {
            return existing;
        }
        let id = PackageId::new(self.packages.len());
        self.packages.push(PackageInput { name, root: root.into() });
        id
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

    /// The signature diagnostics of one definition.
    fn signature_diagnostics(&mut self, def: DefId) -> Vec<Diagnostic> {
        let mut out = Vec::new();
        let kind = self.def(def).kind;
        match kind {
            DefKind::Fn => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(self.fn_sig(def).diagnostics.iter().cloned());
            }
            DefKind::Struct | DefKind::Union => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(self.adt(def).diagnostics.iter().cloned());
            }
            DefKind::Enum => out.extend(self.adt(def).diagnostics.iter().cloned()),
            DefKind::Trait => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(self.trait_def(def).diagnostics.iter().cloned());
            }
            DefKind::Impl => {
                out.extend(self.generics(def).diagnostics.iter().cloned());
                out.extend(self.impl_header(def).diagnostics.iter().cloned());
                out.extend(impls::check_impl(self, def));
            }
            DefKind::Const if items::is_assoc_type(self, def) => {
                out.extend(self.assoc_ty(def).diagnostics.iter().cloned());
            }
            DefKind::Const | DefKind::Global | DefKind::Module => {}
        }
        out
    }

    /// Every diagnostic for a package so far: lexing, parsing, collection,
    /// imports, name resolution and signatures, in source order.
    pub fn diagnostics(&mut self, package: PackageId) -> Vec<Diagnostic> {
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
