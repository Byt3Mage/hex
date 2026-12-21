//! Definition collection for one package: walks the module tree from the
//! package's root file, allocates a `DefId` for each module and item
//! (including items declared inside blocks, which get a block scope),
//! records duplicate names, and gathers the `use` imports for `imports` to
//! resolve. Its result is the package's `PackageItems`.
//!
//! The module tree is the directory tree. The module of a file `name.hxl`
//! has the files and directories in `name/` beside it as its submodules: a
//! file `child.hxl` is the module `child`, and a directory `child/` without
//! a `child.hxl` is a module with no items of its own, holding only its
//! submodules. An inline `mod name { … }` has no files.

use crate::fx::HashMap;
use std::{
    collections::hash_map::Entry,
    path::{Path, PathBuf},
    rc::Rc,
};

use super::{BlockScope, BlockScopeId, DefData, DefId, DefKind, ItemScope, PackageId, ResolveErrorKind};
use crate::{
    db::{Db, ParsedFile},
    diagnostics::Diagnostic,
    sema::tables::attributes::{self, Attrs},
    source::FileId,
    syntax::{
        ast::*,
        span::Span,
        symbol::Symbol,
        visit::{self, Child},
    },
};

/// One `use` path, with groups flattened: `use a::{b, c as d};` is two imports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// The module the `use` appears in.
    pub module: DefId,
    pub path: Vec<Ident>,
    pub alias: Option<Ident>,
    pub vis: Visibility,
    pub file: FileId,
}

impl Import {
    /// The name the import binds: its alias, or else its last segment.
    pub fn bound(&self) -> Ident {
        self.alias.unwrap_or(self.path[self.path.len() - 1])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleData {
    pub def: DefId,
    /// The file holding the module's items.
    pub file: FileId,
    /// The directory holding the module's submodule files: `name/` beside
    /// `name.hxl`. `None` for an inline module, which has none.
    pub dir: Option<PathBuf>,
    pub parent: Option<DefId>,
    /// Items declared directly in the module, by name. Impls have no name and
    /// are not listed; they are in `PackageItems::defs`.
    pub items: HashMap<Symbol, DefId>,
    pub imports: Vec<Import>,
}

/// Every definition of one package, before imports are resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageItems {
    pub package: PackageId,
    pub root: DefId,
    pub modules: HashMap<DefId, ModuleData>,
    /// Every definition in the package, modules included, in collection order.
    pub defs: Vec<DefId>,
    /// Every file of the package, root first.
    pub files: Vec<FileId>,
    /// Maps the first item of a block to that block's scope.
    pub block_of_item: HashMap<(FileId, ItemId), BlockScopeId>,
    pub diagnostics: Vec<Diagnostic>,
    /// The definitions declared directly inside each definition that has
    /// any, in collection order.
    pub children: Children,
    /// The first child of each parent with each name and kind, so a
    /// member is found without walking its parent's children.
    pub members: Members,
}

/// Each parent's children, in collection order.
pub type Children = HashMap<DefId, Rc<[DefId]>>;

/// The first child of a parent with a name and kind.
pub type Members = HashMap<(DefId, Symbol, DefKind), DefId>;

pub(crate) fn package_items(db: &mut Db, package: PackageId) -> Rc<PackageItems> {
    let input = db.package(package).clone();
    let mut diagnostics = Vec::new();
    let (root, root_file) = root_module(db, package, &mut diagnostics);
    let dir = input.root.with_extension("");
    let ast = db.file_ast(root_file);
    let dependencies = db
        .visible_packages(package)
        .into_iter()
        .map(|dep| db.package(dep).name)
        .collect();
    let mut collector = Collector {
        db,
        package,
        dependencies,
        modules: HashMap::default(),
        defs: vec![root],
        files: vec![root_file],
        block_of_item: HashMap::default(),
        diagnostics,
    };
    let items = ast.ast.root;
    collector.collect_module(root, &ast, items, Some(dir), None);
    let (children, members) = index_members(collector.db, &collector.defs);
    Rc::new(PackageItems {
        children,
        members,
        package,
        root,
        modules: collector.modules,
        defs: collector.defs,
        files: collector.files,
        block_of_item: collector.block_of_item,
        diagnostics: collector.diagnostics,
    })
}

/// The root module of `package`, and the file holding its items, with a
/// root file that cannot be read reported in `diagnostics`.
fn root_module(db: &mut Db, package: PackageId, diagnostics: &mut Vec<Diagnostic>) -> (DefId, FileId) {
    let input = db.package(package).clone();
    let root_file = match db.load_file(&input.root) {
        Some(file) => file,
        None => {
            let file = db.sources.add_missing(&input.root);
            diagnostics.push(Diagnostic {
                file: None,
                span: Span::default(),
                kind: crate::diagnostics::DiagnosticKind::Resolve(ResolveErrorKind::PackageRootNotFound {
                    package: db.name(input.name).to_string(),
                    path: input.root.display().to_string(),
                }),
            });
            file
        }
    };
    let placeholder = DefId::new(db.defs.len());
    let root = db.alloc_def(DefData {
        kind: DefKind::Module,
        name: Some(input.name),
        name_span: Span::default(),
        file: root_file,
        decl_file: root_file,
        item: None,
        parent: None,
        module: placeholder,
        package,
        vis: Visibility::Pub,
        scope: ItemScope::Module(placeholder),
        attrs: Attrs::default(),
    });
    (root, root_file)
}

/// The items of `package` when collecting them asked for themselves,
/// which collection never does: an empty root module, and `internal`.
pub(crate) fn package_items_cycle(db: &mut Db, package: PackageId, internal: Diagnostic) -> Rc<PackageItems> {
    let mut diagnostics = vec![internal];
    let (root, file) = root_module(db, package, &mut diagnostics);
    let module = ModuleData {
        def: root,
        file,
        dir: None,
        parent: None,
        items: HashMap::default(),
        imports: Vec::new(),
    };
    Rc::new(PackageItems {
        package,
        root,
        modules: HashMap::from_iter([(root, module)]),
        defs: vec![root],
        files: vec![file],
        block_of_item: HashMap::default(),
        diagnostics,
        children: HashMap::default(),
        members: HashMap::default(),
    })
}

/// The children of every parent among `defs`, and the first member of
/// each parent by name and kind, both in collection order.
fn index_members(db: &Db, defs: &[DefId]) -> (Children, Members) {
    let mut children: HashMap<DefId, Vec<DefId>> = HashMap::default();
    let mut members = HashMap::default();
    for &def in defs {
        let data = db.def(def);
        let Some(parent) = data.parent else { continue };
        children.entry(parent).or_default().push(def);
        if let Some(name) = data.name {
            members.entry((parent, name, data.kind)).or_insert(def);
        }
    }
    let children = children
        .into_iter()
        .map(|(parent, list)| (parent, list.into()))
        .collect();
    (children, members)
}

struct Collector<'db> {
    db: &'db mut Db,
    package: PackageId,
    /// The names of the packages this one can name, which none of its
    /// items may have (spec 4.4.2); import resolution checks module
    /// scopes, and collection the scopes of blocks.
    dependencies: Vec<Symbol>,
    modules: HashMap<DefId, ModuleData>,
    defs: Vec<DefId>,
    files: Vec<FileId>,
    block_of_item: HashMap<(FileId, ItemId), BlockScopeId>,
    diagnostics: Vec<Diagnostic>,
}

impl Collector<'_> {
    fn error(&mut self, file: FileId, span: Span, kind: ResolveErrorKind) {
        self.diagnostics.push(Diagnostic::resolve(file, span, kind));
    }

    fn text(&self, symbol: Symbol) -> String {
        self.db.name(symbol).to_string()
    }

    /// The attributes of `item` in `file`, of the definition kind `kind`
    /// (`None` for a `use`), checked once here for every item, with their
    /// errors reported (see `sema::tables::attributes`).
    fn attrs(&mut self, ast: &Ast, file: FileId, item: &Item, kind: Option<DefKind>) -> Attrs {
        let (attrs, errors) = attributes::check(self.db, self.package, file, ast, item, kind);
        self.diagnostics.extend(errors);
        attrs
    }

    /// Adds `name` to a scope's names, reporting a duplicate instead if taken.
    fn declare(&mut self, names: &mut HashMap<Symbol, DefId>, file: FileId, name: Ident, def: DefId) {
        match names.entry(name.name) {
            Entry::Vacant(slot) => {
                slot.insert(def);
            }
            Entry::Occupied(_) => {
                let text = self.text(name.name);
                self.error(file, name.span, ResolveErrorKind::Duplicate { name: text });
            }
        }
    }

    fn collect_module(
        &mut self,
        def: DefId,
        ast: &Rc<ParsedFile>,
        items: List<ItemId>,
        dir: Option<PathBuf>,
        parent: Option<DefId>,
    ) {
        let file = ast.file;
        let mut data = ModuleData {
            def,
            file,
            dir: dir.clone(),
            parent,
            items: HashMap::default(),
            imports: Vec::new(),
        };
        let scope = ItemScope::Module(def);
        for &item_id in ast.ast.list(items) {
            let item = &ast.ast[item_id];
            match &item.kind {
                ItemKind::Mod(decl) => {
                    let attrs = self.attrs(&ast.ast, file, item, Some(DefKind::Module));
                    let child = self.alloc_module(
                        decl.name.name,
                        decl.name.span,
                        file,
                        Some(item_id),
                        def,
                        item.vis,
                        attrs,
                    );
                    self.declare(&mut data.items, file, decl.name, child);
                    self.collect_module(child, ast, decl.items, None, Some(def));
                }
                ItemKind::Use(tree) => {
                    self.attrs(&ast.ast, file, item, None);
                    let mut prefix = Vec::new();
                    flatten_use(&ast.ast, tree, &mut prefix, &mut |path, alias| {
                        data.imports
                            .push(Import { module: def, path, alias, vis: item.vis, file });
                    });
                }
                _ => {
                    let child = self.collect_item(&ast.ast, file, item_id, def, def, scope);
                    if let (Some(child), Some(name)) = (child, item_name(item)) {
                        self.declare(&mut data.items, file, name, child);
                    }
                }
            }
        }
        if let Some(dir) = dir {
            self.collect_files(def, file, &dir, &mut data);
        }
        self.modules.insert(def, data);
    }

    /// Collects the submodules of the module `def`, declared in `file`,
    /// from its directory `dir`, into `data`. A file module or a directory
    /// module is `pub(package)`: it has no declaration to carry a
    /// visibility.
    fn collect_files(&mut self, def: DefId, file: FileId, dir: &Path, data: &mut ModuleData) {
        let entries = self.db.fs_entries(dir);
        for entry in &entries {
            let (stem, path) = match entry.is_dir {
                // A directory beside a file of its name holds that file's
                // submodules, and is collected with it.
                true if entries
                    .iter()
                    .any(|e| !e.is_dir && (e.name == format!("{}.hxl", entry.name))) =>
                {
                    continue;
                }
                true => (entry.name.as_str(), None),
                false => match entry.name.strip_suffix(".hxl") {
                    Some(stem) => (stem, Some(dir.join(&entry.name))),
                    None => continue,
                },
            };
            let child_dir = dir.join(stem);
            let Some(path) = path else {
                self.directory_module(def, file, stem, child_dir, data);
                continue;
            };
            // A module file that cannot be read would leave its module, and
            // the impls in it, out of the package.
            let Some(child_file) = self.db.load_file(&path) else {
                let path = path.display().to_string();
                self.error(file, Span::default(), ResolveErrorKind::UnreadableModule { path });
                continue;
            };
            if !module_name(stem) {
                let name = stem.to_string();
                self.error(child_file, Span::default(), ResolveErrorKind::BadModuleName { name });
                continue;
            }
            if !self.files.contains(&child_file) {
                self.files.push(child_file);
            }
            let name = Ident {
                name: self.db.interner.intern(stem),
                span: Span::default(),
            };
            let child = self.alloc_module(
                name.name,
                name.span,
                child_file,
                None,
                def,
                Visibility::PubPackage,
                Attrs::default(),
            );
            self.declare(&mut data.items, child_file, name, child);
            let child_ast = self.db.file_ast(child_file);
            let child_items = child_ast.ast.root;
            self.collect_module(child, &child_ast, child_items, Some(child_dir), Some(def));
        }
    }

    /// A module for the directory `dir` named `stem`, which has no file of
    /// its own: it holds only the submodules in `dir`. Its definition
    /// points at `file`, the parent module's file.
    fn directory_module(&mut self, parent: DefId, file: FileId, stem: &str, dir: PathBuf, data: &mut ModuleData) {
        if !module_name(stem) {
            let name = stem.to_string();
            self.error(file, Span::default(), ResolveErrorKind::BadModuleName { name });
            return;
        }
        let name = Ident {
            name: self.db.interner.intern(stem),
            span: Span::default(),
        };
        let child = self.alloc_module(
            name.name,
            name.span,
            file,
            None,
            parent,
            Visibility::PubPackage,
            Attrs::default(),
        );
        self.declare(&mut data.items, file, name, child);
        let mut child_data = ModuleData {
            def: child,
            file,
            dir: Some(dir.clone()),
            parent: Some(parent),
            items: HashMap::default(),
            imports: Vec::new(),
        };
        self.collect_files(child, file, &dir, &mut child_data);
        self.modules.insert(child, child_data);
    }

    /// The root module of the package that `module` is in.
    fn root_of(&self, module: DefId) -> DefId {
        let mut current = module;
        while let Some(parent) = self.db.def(current).parent {
            current = parent;
        }
        current
    }

    /// Allocates a module definition named `name`, declared at `name_span`
    /// in `file` (by `item`, for an inline module), which holds its items,
    /// inside the module `parent`, with the attributes `attrs`.
    #[allow(clippy::too_many_arguments)]
    fn alloc_module(
        &mut self,
        name: Symbol,
        name_span: Span,
        file: FileId,
        item: Option<ItemId>,
        parent: DefId,
        vis: Visibility,
        attrs: Attrs,
    ) -> DefId {
        let child = self.db.alloc_def(DefData {
            kind: DefKind::Module,
            name: Some(name),
            name_span,
            file,
            decl_file: file,
            item,
            parent: Some(parent),
            module: DefId::new(self.db.defs.len()),
            package: self.package,
            vis,
            scope: ItemScope::Module(parent),
            attrs,
        });
        self.defs.push(child);
        child
    }

    /// Allocates a definition for an item other than a module or a `use`
    /// and collects the items nested in it: members of traits and impls,
    /// and items in blocks. A `use` or `mod` here is in a block, where it
    /// is reported (spec 4.1.6) and gives `None`; a module's own are
    /// collected by `collect_module`.
    fn collect_item(
        &mut self,
        ast: &Ast,
        file: FileId,
        item_id: ItemId,
        owner: DefId,
        module: DefId,
        scope: ItemScope,
    ) -> Option<DefId> {
        let item = &ast[item_id];
        let kind = match &item.kind {
            ItemKind::Fn(_) => DefKind::Fn,
            ItemKind::Struct(_) => DefKind::Struct,
            ItemKind::Union(_) => DefKind::Union,
            ItemKind::Enum(_) => DefKind::Enum,
            ItemKind::Trait(_) => DefKind::Trait,
            ItemKind::Impl(_) => DefKind::Impl,
            ItemKind::Const(_) => DefKind::Const,
            ItemKind::Use(_) | ItemKind::Mod(_) => {
                let what = if matches!(item.kind, ItemKind::Use(_)) { "use" } else { "mod" };
                self.error(file, item.span, ResolveErrorKind::ModuleLevelOnly { what });
                return None;
            }
        };
        let name = item_name(item);
        // The root module has no parent for `pub(super)` to name.
        if (module == self.root_of(module)) && (owner == module) {
            let fields = match &item.kind {
                ItemKind::Struct(decl) | ItemKind::Union(decl) => ast.list(decl.fields).to_vec(),
                _ => Vec::new(),
            };
            let spans = std::iter::once((item.vis, name.map_or(item.span, |n| n.span)))
                .chain(fields.iter().map(|field| (field.vis, field.span)));
            for (vis, span) in spans {
                if vis == Visibility::PubSuper {
                    self.error(file, span, ResolveErrorKind::PubSuperAtRoot);
                }
            }
        }
        let attrs = self.attrs(ast, file, item, Some(kind));
        let def = self.db.alloc_def(DefData {
            kind,
            name: name.map(|n| n.name),
            name_span: name.map_or(item.span, |n| n.span),
            file,
            decl_file: file,
            item: Some(item_id),
            parent: Some(owner),
            module,
            package: self.package,
            vis: item.vis,
            scope,
            attrs,
        });
        self.defs.push(def);
        let ctx = Ctx { file, owner: def, module, scope };
        self.walk_all(ast, ctx, ast.list(item.user_attrs));
        match &item.kind {
            ItemKind::Fn(decl) => {
                for generic in ast.list(decl.generics) {
                    self.walk_opt(ast, ctx, generic.kind);
                }
                for param in ast.list(decl.params) {
                    self.walk_all(ast, ctx, ast.list(param.user_attrs));
                    self.walk_opt(ast, ctx, param.ty);
                }
                self.walk_opt(ast, ctx, decl.ret);
                self.walk_all(ast, ctx, ast.list(decl.preds));
                if let Some(body) = &decl.body {
                    self.walk_block(ast, ctx, body);
                }
            }
            ItemKind::Struct(decl) | ItemKind::Union(decl) => {
                for param in ast.list(decl.params) {
                    self.walk_expr(ast, ctx, param.ty);
                }
                self.walk_all(ast, ctx, ast.list(decl.preds));
                self.walk_fields(ast, ctx, ast.list(decl.fields));
            }
            ItemKind::Enum(decl) => {
                self.walk_opt(ast, ctx, decl.backing);
                self.walk_variants(ast, ctx, ast.list(decl.variants));
            }
            ItemKind::Trait(decl) => {
                for param in ast.list(decl.params) {
                    self.walk_expr(ast, ctx, param.ty);
                }
                self.walk_opt(ast, ctx, decl.supers);
                self.walk_all(ast, ctx, ast.list(decl.preds));
                self.collect_members(ast, file, ast.list(decl.items), def, module, scope);
            }
            ItemKind::Impl(decl) => {
                for generic in ast.list(decl.generics) {
                    self.walk_opt(ast, ctx, generic.kind);
                }
                self.walk_opt(ast, ctx, decl.trait_ref);
                self.walk_expr(ast, ctx, decl.self_ty);
                self.walk_all(ast, ctx, ast.list(decl.preds));
                self.collect_members(ast, file, ast.list(decl.items), def, module, scope);
            }
            ItemKind::Const(decl) => {
                for param in ast.list(decl.params) {
                    self.walk_expr(ast, ctx, param.ty);
                }
                self.walk_opt(ast, ctx, decl.ty);
                self.walk_opt(ast, ctx, decl.value);
            }
            ItemKind::Use(_) | ItemKind::Mod(_) => {}
        }
        Some(def)
    }

    /// Collects the members of the trait or impl `owner`, which share one
    /// namespace (spec 4.0.1): a second member of a name is reported.
    fn collect_members(
        &mut self,
        ast: &Ast,
        file: FileId,
        members: &[ItemId],
        owner: DefId,
        module: DefId,
        scope: ItemScope,
    ) {
        let mut names = HashMap::default();
        for &member in members {
            let def = self.collect_item(ast, file, member, owner, module, scope);
            if let (Some(def), Some(name)) = (def, item_name(&ast[member])) {
                self.declare(&mut names, file, name, def);
            }
        }
    }

    fn walk_opt(&mut self, ast: &Ast, ctx: Ctx, expr: Option<ExprId>) {
        if let Some(expr) = expr {
            self.walk_expr(ast, ctx, expr);
        }
    }

    fn walk_all(&mut self, ast: &Ast, ctx: Ctx, exprs: &[ExprId]) {
        for &expr in exprs {
            self.walk_expr(ast, ctx, expr);
        }
    }

    fn walk_fields(&mut self, ast: &Ast, ctx: Ctx, fields: &[FieldDecl]) {
        for field in fields {
            self.walk_all(ast, ctx, ast.list(field.user_attrs));
            self.walk_opt(ast, ctx, field.ty);
        }
    }

    fn walk_variants(&mut self, ast: &Ast, ctx: Ctx, variants: &[Variant]) {
        for variant in variants {
            self.walk_all(ast, ctx, ast.list(variant.user_attrs));
            self.walk_opt(ast, ctx, variant.value);
        }
    }

    fn walk_block(&mut self, ast: &Ast, ctx: Ctx, block: &Block) {
        crate::stack::deep(|| {
            let items: Vec<ItemId> = ast
                .list(block.stmts)
                .iter()
                .filter_map(|&stmt| match ast[stmt].kind {
                    StmtKind::Item(item) => Some(item),
                    _ => None,
                })
                .collect();
            let inner = if items.is_empty() {
                ctx
            } else {
                let scope = self
                    .db
                    .alloc_block_scope(BlockScope { parent: ctx.scope, items: HashMap::default() });
                self.block_of_item.insert((ctx.file, items[0]), scope);
                let mut names = HashMap::default();
                for &item_id in &items {
                    let def = self.collect_item(ast, ctx.file, item_id, ctx.owner, ctx.module, ItemScope::Block(scope));
                    if let (Some(def), Some(name)) = (def, item_name(&ast[item_id])) {
                        if self.dependencies.contains(&name.name) {
                            let text = self.text(name.name);
                            let kind = ResolveErrorKind::DependencyName { name: text };
                            self.error(ctx.file, name.span, kind);
                        }
                        self.declare(&mut names, ctx.file, name, def);
                    }
                }
                self.db.block_scopes[scope.index()].items = names;
                Ctx { scope: ItemScope::Block(scope), ..ctx }
            };
            for &stmt in ast.list(block.stmts) {
                match ast[stmt].kind {
                    StmtKind::Let { ty, value, otherwise, .. } => {
                        self.walk_opt(ast, inner, ty);
                        self.walk_opt(ast, inner, value);
                        self.walk_opt(ast, inner, otherwise);
                    }
                    StmtKind::Expr { expr, .. } | StmtKind::Defer(expr) => self.walk_expr(ast, inner, expr),
                    StmtKind::Item(_) => {}
                }
            }
            self.walk_opt(ast, inner, block.tail);
        })
    }

    /// Visits every subexpression to find blocks that declare items.
    fn walk_expr(&mut self, ast: &Ast, ctx: Ctx, expr: ExprId) {
        crate::stack::deep(|| {
            visit::for_each_child(ast, expr, |child| match child {
                Child::Expr(expr) => self.walk_expr(ast, ctx, expr),
                Child::Block(block) => self.walk_block(ast, ctx, block),
            });
        })
    }
}

#[derive(Clone, Copy)]
struct Ctx {
    file: FileId,
    owner: DefId,
    module: DefId,
    scope: ItemScope,
}

fn item_name(item: &Item) -> Option<Ident> {
    match &item.kind {
        ItemKind::Fn(decl) => Some(decl.name),
        ItemKind::Struct(decl) | ItemKind::Union(decl) => Some(decl.name),
        ItemKind::Enum(decl) => Some(decl.name),
        ItemKind::Trait(decl) => Some(decl.name),
        ItemKind::Const(decl) => Some(decl.name),
        ItemKind::Mod(decl) => Some(decl.name),
        ItemKind::Impl(_) | ItemKind::Use(_) => None,
    }
}

/// Calls `emit` with the path and alias of every leaf of a `use` tree.
fn flatten_use(ast: &Ast, tree: &UseTree, prefix: &mut Vec<Ident>, emit: &mut impl FnMut(Vec<Ident>, Option<Ident>)) {
    let depth = prefix.len();
    prefix.extend(ast.list(tree.path).iter().copied());
    match &tree.kind {
        UseKind::Single { alias } => emit(prefix.clone(), *alias),
        UseKind::Group(trees) => {
            for tree in ast.list(*trees) {
                flatten_use(ast, tree, prefix, emit);
            }
        }
    }
    prefix.truncate(depth);
}

/// Whether `text`, a file or directory name without `.hxl`, can name a
/// module: an identifier that is not a keyword.
fn module_name(text: &str) -> bool {
    let mut chars = text.chars();
    let first = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || (c == '_'));
    first
        && chars.all(|c| c.is_ascii_alphanumeric() || (c == '_'))
        && (text != "_")
        && crate::syntax::token::keyword(text).is_none()
}
