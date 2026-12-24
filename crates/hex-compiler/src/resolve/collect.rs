//! Finds the definitions of one package. It walks the module tree from the
//! root file, makes a `Def` for each module and item, and binds each in the
//! scope it is declared in. Items in blocks are found too, so expressions
//! are walked for the blocks they hold.
//!
//! The module tree is the directory tree (spec 4.1). The submodules of the
//! file `name.hxl` are in the directory `name/` beside it: a file
//! `child.hxl`, or a directory `child/` with no such file beside it, which is
//! a module with no items of its own.

use std::path::{Path, PathBuf};

use hex_syntax::{
    ast::*,
    fx::{HashMap, HashSet},
    span::Span,
    stack,
    symbol::Symbol,
    token,
    visit::{self, Child},
};

use super::{
    Binding, Def, DefId, DefKind, Derived, PackageId, PackageItems, ResolveErrorKind, ScopeId, Vis, error,
    for_each_asm_operand,
    imports::{self, Import},
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    source::{DirEntry, FileId},
};

/// Collects the definitions of `package` and resolves its imports. The
/// packages it can name must be done already.
pub(crate) fn package_items(db: &mut Db, package: PackageId) -> PackageItems {
    let dependencies = db.visible_packages(package);
    let mut collector = Collector {
        package,
        dependencies: dependencies.iter().map(|&dep| db.package(dep).name).collect(),
        db,
        defs: Vec::new(),
        files: Vec::new(),
        block_scopes: HashMap::default(),
        member_defs: HashMap::default(),
        derives: HashMap::default(),
        imports: Vec::new(),
        diagnostics: Vec::new(),
    };
    let root = collector.root();
    let Collector {
        defs,
        files,
        block_scopes,
        member_defs,
        derives,
        imports,
        mut diagnostics,
        ..
    } = collector;
    let deps = dependencies
        .into_iter()
        .map(|dep| (db.package(dep).name, db.package_items(dep).root))
        .collect();
    imports::resolve(db, root, deps, imports, &mut diagnostics);
    PackageItems {
        root,
        defs,
        files,
        block_scopes,
        members: member_defs,
        derives,
        diagnostics,
    }
}

struct Collector<'db> {
    db: &'db mut Db,
    package: PackageId,
    /// The names of the packages this one can name, which none of its items
    /// may have (spec 4.4.2).
    dependencies: HashSet<Symbol>,
    defs: Vec<DefId>,
    files: Vec<FileId>,
    block_scopes: HashMap<(FileId, ItemId), ScopeId>,
    member_defs: HashMap<DefId, Vec<DefId>>,
    derives: HashMap<DefId, DefId>,
    /// Every `use`, one entry for each name it binds.
    imports: Vec<Import>,
    diagnostics: Vec<Diagnostic>,
}

/// Where an item is declared.
#[derive(Clone, Copy)]
struct Place {
    file: FileId,
    /// The module, trait, impl, or function.
    parent: DefId,
    module: DefId,
    scope: ScopeId,
}

/// What the marks on an item mean where it is declared.
#[derive(Clone, Copy)]
enum Marks {
    /// It has the visibility it is marked with.
    Allowed,
    /// It must not be marked, and has this visibility. `what` names it.
    Refused { what: &'static str, vis: Vis },
}

impl Collector<'_> {
    fn error(&mut self, file: FileId, span: Span, kind: ResolveErrorKind) {
        self.diagnostics.push(error(file, span, kind));
    }

    fn text(&self, symbol: Symbol) -> String {
        self.db.text(symbol).to_string()
    }

    // ---------------------------------------------------------------------
    // Modules

    fn root(&mut self) -> DefId {
        let package = self.db.package(self.package);
        let (name, path) = (package.name, package.root.clone());
        let file = self.db.load_file(&path).unwrap_or_else(|| {
            let file = self.db.sources.add_missing(&path);
            let kind = ResolveErrorKind::PackageRootNotFound {
                package: self.text(name),
                path: path.display().to_string(),
            };
            self.error(file, Span::default(), kind);
            file
        });
        let name = Ident { name, span: Span::default() };
        let root = self.module(name, file, None, None, Vis::Pub);
        self.file(root, file, &path.with_extension(""));
        root
    }

    /// Makes a module and its scope, without its items.
    fn module(&mut self, name: Ident, file: FileId, item: Option<ItemId>, parent: Option<DefId>, vis: Vis) -> DefId {
        let id = DefId::new(self.db.defs.len());
        let scope = self.db.add_scope(None);
        self.db.add_def(Def {
            kind: DefKind::Module,
            name: Some(name),
            file,
            item,
            parent,
            module: id,
            package: self.package,
            vis,
            scope,
        });
        self.db.module_scopes.insert(id, scope);
        self.defs.push(id);
        id
    }

    /// Collects the items of the file `file`, which is the module `module`,
    /// and its submodules in `dir`.
    fn file(&mut self, module: DefId, file: FileId, dir: &Path) {
        self.files.push(file);
        let parsed = self.db.file_ast(file);
        self.items(&parsed.ast, file, module, parsed.ast.root);
        self.directory(module, file, dir);
    }

    /// Collects the submodules of `parent` from its directory `dir`. Errors
    /// about a directory are reported in `file`, the parent's.
    fn directory(&mut self, parent: DefId, file: FileId, dir: &Path) {
        let entries = self.db.dir_entries(dir);
        for entry in &entries {
            let stem = match entry.name.strip_suffix(".hxl") {
                Some(stem) if !entry.is_dir => stem,
                // A directory beside a file of its name is collected with
                // the file, and any other file is ignored.
                None if entry.is_dir && !has_file(&entries, &entry.name) => &entry.name,
                _ => continue,
            };
            if !is_module_name(stem) {
                let name = stem.to_string();
                self.error(file, Span::default(), ResolveErrorKind::BadModuleName { name });
                continue;
            }
            let path: Option<PathBuf> = (!entry.is_dir).then(|| dir.join(&entry.name));
            let own_file = match &path {
                Some(path) => match self.db.load_file(path) {
                    Some(own) => Some(own),
                    None => {
                        let path = path.display().to_string();
                        self.error(file, Span::default(), ResolveErrorKind::UnreadableModule { path });
                        continue;
                    }
                },
                None => None,
            };
            let name = Ident {
                name: self.db.interner.intern(stem),
                span: Span::default(),
            };
            // It has no declaration to carry a visibility (spec 4.3.6).
            let vis = self.db.vis_in(Visibility::PubPackage, parent);
            let child = self.module(name, own_file.unwrap_or(file), None, Some(parent), vis);
            self.bind(self.db.module_scopes[&parent], child);
            let child_dir = dir.join(stem);
            match own_file {
                Some(own) => self.file(child, own, &child_dir),
                None => self.directory(child, file, &child_dir),
            }
        }
    }

    /// Collects the items `items` of the module `module`.
    fn items(&mut self, ast: &Ast, file: FileId, module: DefId, items: List<ItemId>) {
        let place = Place {
            file,
            parent: module,
            module,
            scope: self.db.module_scopes[&module],
        };
        for &id in ast.list(items) {
            let item = &ast[id];
            match &item.kind {
                ItemKind::Mod(decl) => {
                    let vis = self.marked_vis(place, item.vis, decl.name.span);
                    let child = self.module(decl.name, file, Some(id), Some(module), vis);
                    self.bind(place.scope, child);
                    self.items(ast, file, child, decl.items);
                }
                ItemKind::Use(tree) => {
                    let vis = self.marked_vis(place, item.vis, item.span);
                    self.uses(ast, place, vis, &mut Vec::new(), tree);
                }
                _ => self.scoped_item(ast, place, id, Marks::Allowed),
            }
        }
    }

    /// Adds the imports of a `use`, whose path goes on from `prefix`.
    fn uses(&mut self, ast: &Ast, place: Place, vis: Vis, prefix: &mut Vec<Ident>, tree: &UseTree) {
        let depth = prefix.len();
        prefix.extend_from_slice(ast.list(tree.path));
        match tree.kind {
            UseKind::Single { alias } => self.imports.push(Import {
                file: place.file,
                module: place.module,
                vis,
                path: prefix.clone(),
                alias,
            }),
            UseKind::Group(trees) => {
                for tree in ast.list(trees) {
                    self.uses(ast, place, vis, prefix, tree);
                }
            }
        }
        prefix.truncate(depth);
    }

    // ---------------------------------------------------------------------
    // Names

    /// Binds the definition `def` under its name in `scope`. One with the name
    /// of a dependency is left out, so the name still means the dependency.
    fn bind(&mut self, scope: ScopeId, def: DefId) {
        let Def { file, vis, name: Some(name), .. } = *self.db.def(def) else { return };
        if self.dependencies.contains(&name.name) {
            let name_text = self.text(name.name);
            self.error(file, name.span, ResolveErrorKind::DependencyName { name: name_text });
            return;
        }
        if self.db.scope(scope).names.contains_key(&name.name) {
            let name_text = self.text(name.name);
            self.error(file, name.span, ResolveErrorKind::Duplicate { name: name_text });
            return;
        }
        self.db.bind(scope, name.name, Binding { def, vis });
    }

    /// `vis`, for a mark written at `span`, where `pub(super)` needs a
    /// parent to name (spec 4.3.8).
    fn marked_vis(&mut self, place: Place, vis: Visibility, span: Span) -> Vis {
        if (vis == Visibility::PubSuper) && self.db.def(place.module).parent.is_none() {
            self.error(place.file, span, ResolveErrorKind::PubSuperAtRoot);
        }
        self.db.vis_in(vis, place.module)
    }

    // ---------------------------------------------------------------------
    // Items

    /// Collects the item `id` and binds its name in its scope. A builtin of
    /// `core` is bound as `@name` instead (spec 4.5.6).
    fn scoped_item(&mut self, ast: &Ast, place: Place, id: ItemId, marks: Marks) {
        let Some(def) = self.item(ast, place, id, marks) else { return };
        let Some(name) = self.db.def(def).name else { return };
        if !self.is_builtin(ast, id) {
            self.bind(place.scope, def);
        } else if self.db.builtins.insert(name.name, def).is_some() {
            let name_text = self.text(name.name);
            self.error(place.file, name.span, ResolveErrorKind::Duplicate { name: name_text });
        }
    }

    fn is_builtin(&self, ast: &Ast, id: ItemId) -> bool {
        (self.package == Db::CORE)
            && ast
                .list(ast[id].attrs)
                .iter()
                .any(|attr| self.db.text(attr.name.name) == "builtin")
    }

    /// Makes the definition of an item other than a module's `use` or `mod`,
    /// and collects those declared inside it: the members of a trait or an
    /// impl, and the items of blocks. A `use` or `mod` gets here only from a
    /// block, where it is an error (spec 4.1.6).
    fn item(&mut self, ast: &Ast, place: Place, id: ItemId, marks: Marks) -> Option<DefId> {
        let item = &ast[id];
        let (kind, name) = match &item.kind {
            ItemKind::Fn(decl) => (DefKind::Fn, Some(decl.name)),
            ItemKind::Struct(decl) => (DefKind::Struct, Some(decl.name)),
            ItemKind::Union(decl) => (DefKind::Union, Some(decl.name)),
            ItemKind::Trait(decl) => (DefKind::Trait, Some(decl.name)),
            ItemKind::Impl(_) => (DefKind::Impl, None),
            ItemKind::Const(decl) => (DefKind::Const, Some(decl.name)),
            ItemKind::Static(decl) => (DefKind::Static, Some(decl.name)),
            ItemKind::Use(_) | ItemKind::Mod(_) => {
                let what = if matches!(item.kind, ItemKind::Use(_)) { "use" } else { "mod" };
                self.error(place.file, item.span, ResolveErrorKind::ModuleLevelOnly { what });
                return None;
            }
        };
        let span = name.map_or(item.span, |name| name.span);
        let vis = match marks {
            Marks::Allowed => self.marked_vis(place, item.vis, span),
            Marks::Refused { what, vis } => {
                if item.vis != Visibility::Private {
                    self.error(place.file, span, ResolveErrorKind::VisibilityHere { what });
                }
                vis
            }
        };
        if !matches!(kind, DefKind::Struct | DefKind::Union) {
            for attr in ast.list(item.attrs) {
                let kind = match self.db.text(attr.name.name) {
                    "derive" => ResolveErrorKind::DeriveHere,
                    "repr" => ResolveErrorKind::ReprHere,
                    _ => continue,
                };
                self.error(place.file, attr.span, kind);
            }
        }
        let def = self.db.add_def(Def {
            kind,
            name,
            file: place.file,
            item: Some(id),
            parent: Some(place.parent),
            module: place.module,
            package: self.package,
            vis,
            scope: place.scope,
        });
        self.defs.push(def);

        let inside = Place { parent: def, ..place };
        self.exprs(ast, inside, ast.list(item.user_attrs));
        match &item.kind {
            ItemKind::Fn(decl) => {
                self.generics(ast, inside, decl.generics);
                for param in ast.list(decl.params) {
                    self.exprs(ast, inside, ast.list(param.user_attrs));
                    self.exprs(ast, inside, param.ty.as_slice());
                }
                self.exprs(ast, inside, decl.ret.as_slice());
                self.preds(ast, inside, decl.preds);
                if let Some(body) = &decl.body {
                    self.block(ast, inside, body);
                }
            }
            ItemKind::Struct(decl) | ItemKind::Union(decl) => {
                self.exprs(ast, inside, decl.backing.as_slice());
                self.generics(ast, inside, decl.params);
                self.preds(ast, inside, decl.preds);
                for field in ast.list(decl.fields) {
                    self.marked_vis(place, field.vis, field.span);
                    self.exprs(ast, inside, ast.list(field.user_attrs));
                    self.exprs(ast, inside, field.ty.as_slice());
                    self.exprs(ast, inside, field.value.as_slice());
                }
                self.derived(ast, place, id, def);
            }
            ItemKind::Trait(decl) => {
                self.generics(ast, inside, decl.params);
                self.exprs(ast, inside, decl.supers.as_slice());
                self.preds(ast, inside, decl.preds);
                // Its members are visible wherever it is (spec 4.3.10).
                let marks = Marks::Refused { what: "a trait's member", vis };
                self.members(ast, inside, decl.items, marks);
                if let Some(items) = decl.derive {
                    let block = self.db.add_def(Def {
                        kind: DefKind::Derive,
                        name: None,
                        file: place.file,
                        item: Some(id),
                        parent: Some(def),
                        module: place.module,
                        package: self.package,
                        vis,
                        scope: place.scope,
                    });
                    self.defs.push(block);
                    self.derives.insert(def, block);
                    let marks = Marks::Refused { what: "what a `derive` block holds", vis };
                    self.members(ast, Place { parent: block, ..inside }, items, marks);
                }
            }
            ItemKind::Impl(decl) => {
                self.generics(ast, inside, decl.generics);
                self.exprs(ast, inside, decl.trait_ref.as_slice());
                self.expr(ast, inside, decl.self_ty);
                self.preds(ast, inside, decl.preds);
                // A member of a trait's impl is reached through the trait,
                // whose own visibility decides.
                let marks = match decl.trait_ref {
                    Some(_) => Marks::Refused { what: "a member of a trait's impl", vis: Vis::Pub },
                    None => Marks::Allowed,
                };
                self.members(ast, inside, decl.items, marks);
            }
            ItemKind::Const(decl) => {
                self.generics(ast, inside, decl.params);
                self.exprs(ast, inside, decl.ty.as_slice());
                self.exprs(ast, inside, decl.value.as_slice());
            }
            ItemKind::Static(decl) => self.exprs(ast, inside, &[decl.ty, decl.value]),
            ItemKind::Use(_) | ItemKind::Mod(_) => {}
        }
        Some(def)
    }

    /// Makes the impls that the `#[derive(...)]`s on the item `id` ask for,
    /// which is the type `of`.
    fn derived(&mut self, ast: &Ast, place: Place, id: ItemId, of: DefId) {
        for attr in ast.list(ast[id].attrs) {
            if self.db.text(attr.name.name) != "derive" {
                continue;
            }
            for arg in ast.list(attr.args) {
                let AttrArg::Path(path) = *arg else {
                    self.error(place.file, attr.span, ResolveErrorKind::DeriveArgument);
                    continue;
                };
                let def = self.db.add_def(Def {
                    kind: DefKind::Impl,
                    name: None,
                    file: place.file,
                    item: Some(id),
                    parent: Some(place.parent),
                    module: place.module,
                    package: self.package,
                    vis: Vis::Pub,
                    scope: place.scope,
                });
                self.defs.push(def);
                self.db.derived.insert(def, Derived { of, path });
            }
        }
    }

    /// Collects the members of a trait or impl. They are in no scope, but no
    /// two may share a name.
    fn members(&mut self, ast: &Ast, place: Place, members: List<ItemId>, marks: Marks) {
        let mut names: HashSet<Symbol> = HashSet::default();
        for &id in ast.list(members) {
            let Some(def) = self.item(ast, place, id, marks) else { continue };
            self.member_defs.entry(place.parent).or_default().push(def);
            let Some(name) = self.db.def(def).name else { continue };
            if !names.insert(name.name) {
                let name_text = self.text(name.name);
                self.error(place.file, name.span, ResolveErrorKind::Duplicate { name: name_text });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Blocks

    fn generics(&mut self, ast: &Ast, place: Place, generics: List<GenericParam>) {
        for generic in ast.list(generics) {
            if let GenericKind::Value(ty) = generic.kind {
                self.exprs(ast, place, ty.as_slice());
            }
        }
    }

    fn preds(&mut self, ast: &Ast, place: Place, preds: List<WherePred>) {
        for pred in ast.list(preds) {
            match *pred {
                WherePred::Expr(expr) => self.expr(ast, place, expr),
                WherePred::Bound { subject, bound } => self.exprs(ast, place, &[subject, bound]),
                WherePred::Outlives { .. } => {}
            }
        }
    }

    fn exprs(&mut self, ast: &Ast, place: Place, exprs: &[ExprId]) {
        for &expr in exprs {
            self.expr(ast, place, expr);
        }
    }

    fn expr(&mut self, ast: &Ast, place: Place, expr: ExprId) {
        stack::deep(|| {
            visit::for_each_child(ast, expr, |child| match child {
                Child::Expr(expr) => self.expr(ast, place, expr),
                Child::Block(block) => self.block(ast, place, block),
            });
        });
    }

    /// Collects the items of `block`, in a scope of their own when there are
    /// any, and those of the blocks inside it.
    fn block(&mut self, ast: &Ast, place: Place, block: &Block) {
        let stmts = ast.list(block.stmts);
        let mut items = stmts.iter().filter_map(|&stmt| match ast[stmt].kind {
            StmtKind::Item(item) => Some(item),
            _ => None,
        });
        let mut place = place;
        if let Some(first) = items.next() {
            place.scope = self.db.add_scope(Some(place.scope));
            self.block_scopes.insert((place.file, first), place.scope);
            // Its items are visible only in it (spec 4.3.11).
            let marks = Marks::Refused {
                what: "an item in a block",
                vis: Vis::In(place.module),
            };
            for item in std::iter::once(first).chain(items) {
                self.scoped_item(ast, place, item, marks);
            }
        }
        for &stmt in stmts {
            match ast[stmt].kind {
                StmtKind::Decl { ty, value, otherwise, .. } => {
                    for expr in [ty, value, otherwise].into_iter().flatten() {
                        self.expr(ast, place, expr);
                    }
                }
                StmtKind::Expr { expr, .. } | StmtKind::Defer { body: expr, .. } => self.expr(ast, place, expr),
                StmtKind::Asm(asm) => {
                    for bind in ast.list(asm.binds) {
                        self.expr(ast, place, bind.value);
                    }
                    for_each_asm_operand(ast, asm.items, |expr| self.expr(ast, place, expr));
                }
                StmtKind::Item(_) => {}
            }
        }
        self.exprs(ast, place, block.tail.as_slice());
    }
}

/// Whether `entries` has the file `stem.hxl`.
fn has_file(entries: &[DirEntry], stem: &str) -> bool {
    entries
        .iter()
        .any(|entry| !entry.is_dir && (entry.name.strip_suffix(".hxl") == Some(stem)))
}

/// Whether `text` is an identifier that is not a keyword (spec 4.1.4).
fn is_module_name(text: &str) -> bool {
    let starts = text.starts_with(|c: char| c.is_ascii_alphabetic() || (c == '_'));
    let goes_on = text.chars().all(|c| c.is_ascii_alphanumeric() || (c == '_'));
    starts && goes_on && (text != "_") && token::keyword(text).is_none()
}
