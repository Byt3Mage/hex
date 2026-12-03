use std::{
    path::{Path, PathBuf},
    rc::Rc,
};

use crate::{
    diagnostics::{Diagnostic, DiagnosticKind},
    query::{Cycle, Memo, QueryDb, Runtime, execute},
    resolve::{self, BlockScope, BlockScopeId, DefData, DefId, DefMap, DefResolution, PackageId, PackageItems},
    sema::{
        self, AdtDef, BodyCheck, ConstLevel, DeclaredType, FnSig, Generics, ImplCheck, ImplHeader, TraitDef,
        TraitImpls, TyInterner,
    },
    source::{FileId, FileSystem, SourceMap},
    syntax::{
        ast::{Ast, ItemKind, PatKind, Visibility},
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
    CheckImpl(DefId),
    TraitImpls(DefId),
    DeclaredType(DefId),
    ConstLevel(DefId),
    CheckBody(DefId),
    AllImpls,
    InherentImpls(DefId),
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
    pub(crate) types: TyInterner,
    core_package: PackageId,
    runtime: Runtime<QueryFrame>,
    file_ast: Memo<FileId, Rc<ParsedFile>>,
    package_items: Memo<PackageId, Rc<PackageItems>>,
    def_map: Memo<PackageId, Rc<DefMap>>,
    resolve_def: Memo<DefId, Rc<DefResolution>>,
    generics: Memo<DefId, Rc<Generics>>,
    fn_sig: Memo<DefId, Rc<FnSig>>,
    adt: Memo<DefId, Rc<AdtDef>>,
    trait_def: Memo<DefId, Rc<TraitDef>>,
    impl_header: Memo<DefId, Rc<ImplHeader>>,
    check_impl: Memo<DefId, Rc<ImplCheck>>,
    trait_impls: Memo<DefId, Rc<TraitImpls>>,
    declared_type: Memo<DefId, Rc<DeclaredType>>,
    const_level: Memo<DefId, Rc<ConstLevel>>,
    check_body: Memo<DefId, Rc<BodyCheck>>,
    all_impls: Memo<(), Rc<Vec<DefId>>>,
    inherent_impls: Memo<DefId, Rc<Vec<DefId>>>,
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
            types: TyInterner::default(),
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
            check_impl: Memo::default(),
            trait_impls: Memo::default(),
            declared_type: Memo::default(),
            const_level: Memo::default(),
            check_body: Memo::default(),
            all_impls: Memo::default(),
            inherent_impls: Memo::default(),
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
    // Signature queries. These can reach themselves through constants and
    // `Self`, as in `const N: int = Grid(N)`; a cycle yields a fallback with
    // no diagnostics, except for `const_level`, whose callers report it.

    pub fn generics(&mut self, def: DefId) -> Rc<Generics> {
        execute(
            self,
            def,
            QueryFrame::Generics(def),
            |db| &mut db.generics,
            sema::generics,
        )
        .unwrap_or_else(|_| {
            Rc::new(Generics {
                owner: def,
                params: Vec::new(),
                diagnostics: Vec::new(),
            })
        })
    }

    /// The generic parameters of `def` if they are already computed, for
    /// display while they are still being computed.
    pub fn generics_peek(&self, def: DefId) -> Option<Rc<Generics>> {
        self.generics.peek(&def)
    }

    /// The layout of `def` if it is already computed, for display.
    pub fn adt_peek(&self, def: DefId) -> Option<Rc<AdtDef>> {
        self.adt.peek(&def)
    }

    /// The name bound by the `index`th parameter of the function `def`, when
    /// the parameter is a plain name and the file is already parsed.
    pub fn param_name_peek(&self, def: DefId, index: u32) -> Option<Symbol> {
        let data = self.def(def);
        let file = self.file_ast.peek(&data.file)?;
        let ItemKind::Fn(decl) = &file.ast[data.item?].kind else {
            return None;
        };
        let param = decl.params.get(index as usize)?;
        match file.ast[param.pat].kind {
            PatKind::Bind { name, .. } => Some(name.name),
            _ => None,
        }
    }

    pub fn fn_sig(&mut self, def: DefId) -> Rc<FnSig> {
        execute(self, def, QueryFrame::FnSig(def), |db| &mut db.fn_sig, sema::fn_sig).unwrap_or_else(|_| {
            let ret = self.error_ty();
            Rc::new(FnSig {
                params: Vec::new(),
                ret,
                preds: Vec::new(),
                host: false,
                has_body: true,
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn adt(&mut self, def: DefId) -> Rc<AdtDef> {
        execute(self, def, QueryFrame::Adt(def), |db| &mut db.adt, sema::adt).unwrap_or_else(|_| {
            let kind = match self.def(def).kind {
                resolve::DefKind::Union => sema::AdtKind::Union,
                resolve::DefKind::Enum => sema::AdtKind::Enum,
                _ => sema::AdtKind::Struct,
            };
            Rc::new(AdtDef {
                kind,
                fields: Vec::new(),
                variants: Vec::new(),
                backing: None,
                linear: false,
                preds: Vec::new(),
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
            sema::trait_def,
        )
        .unwrap_or_else(|_| {
            Rc::new(TraitDef {
                supers: Vec::new(),
                preds: Vec::new(),
                methods: Vec::new(),
                consts: Vec::new(),
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn impl_header(&mut self, def: DefId) -> Rc<ImplHeader> {
        execute(
            self,
            def,
            QueryFrame::ImplHeader(def),
            |db| &mut db.impl_header,
            sema::impl_header,
        )
        .unwrap_or_else(|_| {
            let self_ty = self.error_ty();
            Rc::new(ImplHeader {
                trait_ref: None,
                self_ty,
                preds: Vec::new(),
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn check_impl(&mut self, def: DefId) -> Rc<ImplCheck> {
        execute(
            self,
            def,
            QueryFrame::CheckImpl(def),
            |db| &mut db.check_impl,
            sema::check_impl,
        )
        .unwrap_or_default()
    }

    pub fn trait_impls(&mut self, def: DefId) -> Rc<TraitImpls> {
        execute(
            self,
            def,
            QueryFrame::TraitImpls(def),
            |db| &mut db.trait_impls,
            sema::trait_impls,
        )
        .unwrap_or_default()
    }

    pub fn declared_type(&mut self, def: DefId) -> Rc<DeclaredType> {
        execute(
            self,
            def,
            QueryFrame::DeclaredType(def),
            |db| &mut db.declared_type,
            sema::declared_type,
        )
        .unwrap_or_else(|_| Rc::new(DeclaredType { ty: None, diagnostics: Vec::new() }))
    }

    /// The value of a `const` used inside a type. `Err` means the constant
    /// depends on itself.
    pub fn const_level(&mut self, def: DefId) -> Result<Rc<ConstLevel>, Cycle<QueryFrame>> {
        execute(
            self,
            def,
            QueryFrame::ConstLevel(def),
            |db| &mut db.const_level,
            sema::const_level,
        )
    }

    /// The checked body of a function, constant or global. A body that
    /// depends on itself, through a constant's inferred type, comes back
    /// empty from the inner request.
    pub fn check_body(&mut self, def: DefId) -> Rc<BodyCheck> {
        self.try_check_body(def).unwrap_or_else(|_| {
            Rc::new(BodyCheck {
                thir: Default::default(),
                ty: None,
                diagnostics: Vec::new(),
            })
        })
    }

    pub fn try_check_body(&mut self, def: DefId) -> Result<Rc<BodyCheck>, Cycle<QueryFrame>> {
        execute(
            self,
            def,
            QueryFrame::CheckBody(def),
            |db| &mut db.check_body,
            sema::check_body,
        )
    }

    /// Every impl in every package.
    pub fn all_impls(&mut self) -> Rc<Vec<DefId>> {
        execute(
            self,
            (),
            QueryFrame::AllImpls,
            |db| &mut db.all_impls,
            |db, ()| sema::all_impls(db),
        )
        .expect("listing impls only reads collections and impl headers")
    }

    /// The inherent impls of the named type `def`.
    pub fn inherent_impls(&mut self, def: DefId) -> Rc<Vec<DefId>> {
        execute(
            self,
            def,
            QueryFrame::InherentImpls(def),
            |db| &mut db.inherent_impls,
            sema::inherent_impls,
        )
        .unwrap_or_default()
    }

    /// Every diagnostic for a package so far: lexing, parsing, collection,
    /// imports, name resolution and the signature of every definition, in
    /// source order.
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
            out.extend(self.sema_diagnostics(def));
        }
        // Overlap is found per trait across every package; each package
        // reports the conflicts whose later impl it declares.
        let mut traits = Vec::new();
        for &def in &items.defs {
            if self.def(def).kind == resolve::DefKind::Impl
                && let Some(trait_ref) = &self.impl_header(def).trait_ref
                && !traits.contains(&trait_ref.def)
            {
                traits.push(trait_ref.def);
            }
        }
        for trait_def in traits {
            let impls = self.trait_impls(trait_def);
            out.extend(
                impls
                    .diagnostics
                    .iter()
                    .filter(|d| d.file.is_some_and(|f| items.files.contains(&f)))
                    .cloned(),
            );
        }
        out.sort_by_key(|d| (d.file, d.span.start));
        out
    }

    /// The signature-level diagnostics of one definition.
    fn sema_diagnostics(&mut self, def: DefId) -> Vec<Diagnostic> {
        use resolve::DefKind;
        let kind = self.def(def).kind;
        let mut out = Vec::new();
        if matches!(
            kind,
            DefKind::Fn | DefKind::Struct | DefKind::Union | DefKind::Trait | DefKind::Impl
        ) {
            out.extend(self.generics(def).diagnostics.iter().cloned());
        }
        if matches!(kind, DefKind::Fn | DefKind::Const | DefKind::Global) {
            out.extend(self.check_body(def).diagnostics.iter().cloned());
        }
        match kind {
            DefKind::Fn => out.extend(self.fn_sig(def).diagnostics.iter().cloned()),
            DefKind::Struct | DefKind::Union | DefKind::Enum => out.extend(self.adt(def).diagnostics.iter().cloned()),
            DefKind::Trait => out.extend(self.trait_def(def).diagnostics.iter().cloned()),
            DefKind::Impl => {
                out.extend(self.impl_header(def).diagnostics.iter().cloned());
                out.extend(self.check_impl(def).diagnostics.iter().cloned());
            }
            DefKind::Const | DefKind::Global => {
                out.extend(self.declared_type(def).diagnostics.iter().cloned());
                if kind == DefKind::Const
                    && let Ok(level) = self.const_level(def)
                {
                    out.extend(level.diagnostics.iter().cloned());
                }
            }
            DefKind::Module => {}
        }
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
