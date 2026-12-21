//! Name resolution inside one definition. Walks the definition's AST with a
//! stack of scope frames (locals, block items, generic parameters, `Self`
//! and closure boundaries) and records what every name, path base and
//! binding pattern refers to, which loop each `break` and `continue`
//! targets, and which locals each closure captures. Lookups fall back to
//! the module scope from `DefMap`, then the package's dependencies by
//! name, then the `core` prelude (inside `core`, every name its root
//! binds), then the compiler's built-in names. A
//! path may also start with `package`, the package's root module, or
//! `super`, the parent module (see `PathRoot`).

use crate::fx::HashMap;
use std::rc::Rc;

use super::{
    Builtin, DefData, DefId, DefKind, DefMap, ItemScope, LocalId, PackageItems, PatRes, Res, ResolveErrorKind,
    imports::visible,
};
use crate::{
    db::Db,
    diagnostics::Diagnostic,
    index::IdMap,
    source::FileId,
    syntax::{ast::*, span::Span, symbol::Symbol},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Ident,
    pub mutable: bool,
    /// The binding pattern that introduced the local.
    pub pat: PatId,
}

/// The names inside one definition, resolved. Every map is keyed by nodes of
/// the definition's file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DefResolution {
    /// Every `Name` expression, and every `Path` expression that names an item
    /// through modules. A `Path` whose base is not a module, such as
    /// `T::Output`, has only its base recorded; the rest depends on types. A
    /// bare name in a positional struct-literal field that resolves to
    /// nothing is left out without an error, because it may name a void
    /// union variant.
    pub names: IdMap<ExprId, Res>,
    /// Every `Bind` pattern.
    pub pats: IdMap<PatId, PatRes>,
    pub locals: Vec<Local>,
    /// Maps each `break` and `continue` to the loop it targets.
    pub labels: HashMap<ExprId, ExprId>,
    /// The locals each closure captures, in order of first use.
    pub captures: HashMap<ExprId, Vec<LocalId>>,
    /// For each method call `x.f(...)`, keyed by its `x.f` expression, the
    /// function named `f` in scope there, if any. A method call may call a
    /// free function whose first parameter accepts `x`; whether it does
    /// depends on types, so this only records what the name means.
    pub method_fns: HashMap<ExprId, DefId>,
    pub diagnostics: Vec<Diagnostic>,
}

pub(crate) fn resolve_def(db: &mut Db, def: DefId) -> Rc<DefResolution> {
    let data = db.def(def).clone();
    let Some(item_id) = data.item else {
        return Rc::new(DefResolution::default());
    };
    let file = db.file_ast(data.file);
    let items = db.package_items(data.package);
    let map = db.def_map(data.package);
    let core = db.core_package();
    let prelude_root = db.package_items(core).root;
    let prelude = db.def_map(core);
    let deps = super::imports::dependencies(db, data.package);
    let roots = PathRoots::new(db);
    let mut resolver = Resolver {
        db,
        def,
        data,
        items,
        map,
        deps,
        roots,
        prelude,
        prelude_root,
        frames: Vec::new(),
        loops: Vec::new(),
        out: DefResolution::default(),
    };
    resolver.resolve_item(&file.ast, item_id);
    Rc::new(resolver.out)
}

enum Frame {
    Locals(Vec<(Symbol, LocalId)>),
    Items(super::BlockScopeId),
    Generics {
        owner: DefId,
        names: Vec<(Symbol, u32)>,
    },
    SelfType(DefId),
    /// Lookups that cross this frame into an enclosing local capture it.
    Closure(ExprId),
}

struct Resolver<'db> {
    db: &'db mut Db,
    def: DefId,
    data: DefData,
    items: Rc<PackageItems>,
    map: Rc<DefMap>,
    /// The package's dependencies by name, each as its root module.
    deps: Vec<(Symbol, DefId)>,
    roots: PathRoots,
    /// The root scope of `core`, when resolving outside `core`.
    prelude: Rc<DefMap>,
    prelude_root: DefId,
    frames: Vec<Frame>,
    /// Enclosing loops, innermost last: each loop's label and expression.
    loops: Vec<(Option<Symbol>, ExprId)>,
    out: DefResolution,
}

impl Resolver<'_> {
    fn file(&self) -> FileId {
        self.data.file
    }

    fn error(&mut self, span: Span, kind: ResolveErrorKind) {
        let file = self.file();
        self.out.diagnostics.push(Diagnostic::resolve(file, span, kind));
    }

    /// Reports the believed-unreachable state `what` at `span` (see
    /// `diagnostics`).
    fn internal(&mut self, span: Span, what: &'static str) {
        let file = self.file();
        self.out
            .diagnostics
            .push(Diagnostic::internal(Some((file, span)), what));
    }

    fn text(&self, symbol: Symbol) -> String {
        self.db.name(symbol).to_string()
    }

    // ---------------------------------------------------------------------
    // Scopes

    fn push_generics(&mut self, owner: DefId, names: impl Iterator<Item = Ident>) {
        let names = names
            .enumerate()
            .map(|(index, ident)| (ident.name, index as u32))
            .collect();
        self.frames.push(Frame::Generics { owner, names });
    }

    /// Pushes the generic parameters and `Self` of the impl or trait that a
    /// member definition belongs to.
    fn push_parent_frames(&mut self, ast: &Ast) {
        let Some(parent) = self.data.parent else {
            return;
        };
        let Some(item) = self.db.def(parent).item else { return };
        match &ast[item].kind {
            ItemKind::Impl(decl) => self.push_generics(parent, ast.list(decl.generics).iter().map(|g| g.name)),
            ItemKind::Trait(decl) => self.push_generics(parent, ast.list(decl.params).iter().map(|p| p.name)),
            _ => return,
        }
        self.frames.push(Frame::SelfType(parent));
    }

    fn new_local(&mut self, name: Ident, mutable: bool, pat: PatId) -> LocalId {
        let id = LocalId::new(self.out.locals.len());
        self.out.locals.push(Local { name, mutable, pat });
        id
    }

    fn add_locals(&mut self, bindings: Vec<(Symbol, LocalId)>) {
        match self.frames.last_mut() {
            Some(Frame::Locals(locals)) => locals.extend(bindings),
            _ => self.frames.push(Frame::Locals(bindings)),
        }
    }

    /// Looks `name` up through every scope, innermost first, recording a
    /// capture for each closure the lookup crosses to reach a local.
    fn lookup(&mut self, name: Symbol) -> Option<Res> {
        let mut crossed = Vec::new();
        for frame in self.frames.iter().rev() {
            match frame {
                Frame::Closure(closure) => crossed.push(*closure),
                Frame::Locals(locals) => {
                    if let Some(&(_, local)) = locals.iter().rev().find(|(n, _)| *n == name) {
                        for closure in crossed {
                            let captures = self.out.captures.entry(closure).or_default();
                            if !captures.contains(&local) {
                                captures.push(local);
                            }
                        }
                        return Some(Res::Local(local));
                    }
                }
                Frame::Items(scope) => {
                    if let Some(&def) = self.db.block_scope(*scope).items.get(&name) {
                        return Some(Res::Def(def));
                    }
                }
                Frame::Generics { owner, names } => {
                    if let Some(&(_, index)) = names.iter().find(|(n, _)| *n == name) {
                        return Some(Res::Generic { owner: *owner, index });
                    }
                }
                Frame::SelfType(_) => {}
            }
        }
        self.lookup_outer(name)
    }

    /// Looks `name` up in the block scopes around the definition, its
    /// module, the package's dependencies and the prelude: the names bound
    /// at the root of `core` (the `pub` ones outside `core`), then the
    /// names built into the compiler.
    fn lookup_outer(&self, name: Symbol) -> Option<Res> {
        let mut scope = self.data.scope;
        loop {
            match scope {
                ItemScope::Block(block) => {
                    let block = self.db.block_scope(block);
                    if let Some(&def) = block.items.get(&name) {
                        return Some(Res::Def(def));
                    }
                    scope = block.parent;
                }
                ItemScope::Module(module) => {
                    // Every module has a scope; `module_member` reports one
                    // without.
                    if let Some(binding) = self.map.modules.get(&module).and_then(|scope| scope.names.get(&name)) {
                        return Some(Res::Def(binding.def));
                    }
                    break;
                }
            }
        }
        if let Some(&(_, root)) = self.deps.iter().find(|(dep, _)| *dep == name) {
            return Some(Res::Def(root));
        }
        // Every module of `core` sees all of its root's names, private
        // ones too; other packages see the `pub` ones.
        if let Some(binding) = self
            .prelude
            .modules
            .get(&self.prelude_root)
            .and_then(|scope| scope.names.get(&name))
            && ((binding.vis == Visibility::Pub) || (self.data.package == self.prelude.package))
            && self.db.def(binding.def).package == self.prelude.package
        {
            return Some(Res::Def(binding.def));
        }
        Builtin::from_name(self.db.name(name)).map(Res::Builtin)
    }

    /// The function item `name` refers to, if any, without recording a
    /// capture: a local of that name shadows the item, so it gives `None`.
    fn function_named(&self, name: Symbol) -> Option<DefId> {
        for frame in self.frames.iter().rev() {
            match frame {
                Frame::Locals(locals) if locals.iter().any(|(n, _)| *n == name) => return None,
                Frame::Items(scope) => {
                    if let Some(&def) = self.db.block_scope(*scope).items.get(&name) {
                        return (self.db.def(def).kind == DefKind::Fn).then_some(def);
                    }
                }
                _ => {}
            }
        }
        match self.lookup_outer(name)? {
            Res::Def(def) if self.db.def(def).kind == DefKind::Fn => Some(def),
            _ => None,
        }
    }

    /// The `const` item a bare pattern name refers to, if any. Locals and
    /// generics are skipped, because a binding shadows them.
    fn const_named(&self, name: Symbol) -> Option<DefId> {
        let found = self.frames.iter().rev().find_map(|frame| match frame {
            Frame::Items(scope) => self.db.block_scope(*scope).items.get(&name).copied(),
            _ => None,
        });
        let def = match found {
            Some(def) => def,
            None => match self.lookup_outer(name)? {
                Res::Def(def) => def,
                _ => return None,
            },
        };
        (self.db.def(def).kind == DefKind::Const).then_some(def)
    }

    fn self_owner(&self) -> Option<DefId> {
        self.frames.iter().rev().find_map(|frame| match frame {
            Frame::SelfType(owner) => Some(*owner),
            _ => None,
        })
    }

    // ---------------------------------------------------------------------
    // Definitions

    /// Resolves the item `item_id`. Its user attributes, and those of its
    /// fields, variants and parameters, see its generic parameters and
    /// `Self`, but not its parameters' bindings; which of them may name a
    /// generic parameter is checked with the attributes (`sema::attrs`).
    fn resolve_item(&mut self, ast: &Ast, item_id: ItemId) {
        self.push_parent_frames(ast);
        let def = self.def;
        let user_attrs = ast.list(ast[item_id].user_attrs);
        match &ast[item_id].kind {
            ItemKind::Fn(decl) => {
                // Comptime parameters are generic parameters, numbered after
                // those in `<...>`, so types can use them. One that is not
                // a plain name is reported, and is not one; the parser
                // already reports `var`.
                for (_, param) in decl.comptime_params(ast) {
                    if !matches!(ast[param.pat].kind, PatKind::Bind { .. }) {
                        self.error(ast[param.pat].span, ResolveErrorKind::ComptimeParamPattern);
                    }
                }
                let comptime: Vec<Ident> = decl.comptime_generics(ast).map(|(_, _, name)| name).collect();
                let generics = ast.list(decl.generics).iter().map(|g| g.name);
                self.push_generics(def, generics.chain(comptime.iter().copied()));
                for generic in ast.list(decl.generics) {
                    self.opt(ast, generic.kind);
                }
                self.all(ast, user_attrs);
                for param in ast.list(decl.params) {
                    self.all(ast, ast.list(param.user_attrs));
                }
                self.frames.push(Frame::Locals(Vec::new()));
                self.params(ast, ast.list(decl.params), Some(&comptime));
                self.opt(ast, decl.ret);
                self.all(ast, ast.list(decl.preds));
                if let Some(body) = &decl.body {
                    self.block(ast, body);
                }
            }
            ItemKind::Struct(decl) | ItemKind::Union(decl) => {
                self.push_generics(def, ast.list(decl.params).iter().map(|p| p.name));
                self.frames.push(Frame::SelfType(def));
                for param in ast.list(decl.params) {
                    self.expr(ast, param.ty);
                }
                self.all(ast, ast.list(decl.preds));
                self.all(ast, user_attrs);
                self.fields(ast, ast.list(decl.fields));
            }
            ItemKind::Enum(decl) => {
                self.frames.push(Frame::SelfType(def));
                self.opt(ast, decl.backing);
                self.all(ast, user_attrs);
                self.variants(ast, ast.list(decl.variants));
            }
            ItemKind::Trait(decl) => {
                self.push_generics(def, ast.list(decl.params).iter().map(|p| p.name));
                self.frames.push(Frame::SelfType(def));
                for param in ast.list(decl.params) {
                    self.expr(ast, param.ty);
                }
                self.opt(ast, decl.supers);
                self.all(ast, ast.list(decl.preds));
                self.all(ast, user_attrs);
            }
            ItemKind::Impl(decl) => {
                self.push_generics(def, ast.list(decl.generics).iter().map(|g| g.name));
                for generic in ast.list(decl.generics) {
                    self.opt(ast, generic.kind);
                }
                self.frames.push(Frame::SelfType(def));
                self.opt(ast, decl.trait_ref);
                self.expr(ast, decl.self_ty);
                self.all(ast, ast.list(decl.preds));
            }
            ItemKind::Const(decl) => {
                // A constant's own parameters come after any of its impl's
                // or trait's, which the checker rejects.
                self.push_generics(def, ast.list(decl.params).iter().map(|p| p.name));
                for param in ast.list(decl.params) {
                    self.expr(ast, param.ty);
                }
                self.opt(ast, decl.ty);
                self.opt(ast, decl.value);
                self.all(ast, user_attrs);
            }
            ItemKind::Mod(_) => self.all(ast, user_attrs),
            ItemKind::Use(_) => {}
        }
    }

    fn opt(&mut self, ast: &Ast, expr: Option<ExprId>) {
        if let Some(expr) = expr {
            self.expr(ast, expr);
        }
    }

    fn all(&mut self, ast: &Ast, exprs: &[ExprId]) {
        for &expr in exprs {
            self.expr(ast, expr);
        }
    }

    fn fields(&mut self, ast: &Ast, fields: &[FieldDecl]) {
        for field in fields {
            self.all(ast, ast.list(field.user_attrs));
            self.opt(ast, field.ty);
        }
    }

    fn variants(&mut self, ast: &Ast, variants: &[Variant]) {
        for variant in variants {
            self.all(ast, ast.list(variant.user_attrs));
            self.opt(ast, variant.value);
        }
    }

    // ---------------------------------------------------------------------
    // Blocks and patterns

    /// Resolves the parameters `params` of a function, whose comptime
    /// parameters are the generic parameters `comptime` and bind no local,
    /// or of a closure (`None`), all of whose parameters bind locals. Each
    /// parameter's bindings are in scope after it, so a later parameter's
    /// type sees the earlier ones, and one namespace holds them all (spec
    /// 4.4.4): a name bound twice among them, or also a comptime
    /// parameter's, is reported.
    fn params(&mut self, ast: &Ast, params: &[Param], comptime: Option<&[Ident]>) {
        let mut bound: Vec<(Symbol, LocalId)> = Vec::new();
        for param in params {
            self.opt(ast, param.ty);
            if comptime.is_some() && param.is_comptime(ast) {
                continue;
            }
            let first = bound.len();
            self.pattern(ast, param.pat, &mut bound, None);
            for &(name, local) in &bound[first..] {
                if comptime.is_some_and(|comptime| comptime.iter().any(|c| c.name == name)) {
                    let text = self.text(name);
                    let span = self.out.locals[local.index()].name.span;
                    self.error(span, ResolveErrorKind::DuplicateBinding { name: text });
                }
            }
            self.add_locals(bound[first..].to_vec());
        }
    }

    fn block(&mut self, ast: &Ast, block: &Block) {
        crate::stack::deep(|| {
            let depth = self.frames.len();
            let first_item = ast.list(block.stmts).iter().find_map(|&stmt| match ast[stmt].kind {
                StmtKind::Item(item) => Some(item),
                _ => None,
            });
            // Collection walked this block too, and gave its items a scope.
            if let Some(item) = first_item {
                match self.items.block_of_item.get(&(self.file(), item)) {
                    Some(&scope) => self.frames.push(Frame::Items(scope)),
                    None => self.internal(block.span, "a block's items were not collected"),
                }
            }
            self.frames.push(Frame::Locals(Vec::new()));
            for &stmt in ast.list(block.stmts) {
                match ast[stmt].kind {
                    StmtKind::Let { pat, ty, value, otherwise, .. } => {
                        self.opt(ast, ty);
                        self.opt(ast, value);
                        // The `else` block runs when the pattern did not match,
                        // so the pattern's bindings are not in scope in it.
                        self.opt(ast, otherwise);
                        let bindings = self.pattern_bindings(ast, pat);
                        self.add_locals(bindings);
                    }
                    StmtKind::Expr { expr, .. } | StmtKind::Defer(expr) => self.expr(ast, expr),
                    StmtKind::Item(_) => {}
                }
            }
            self.opt(ast, block.tail);
            self.frames.truncate(depth);
        })
    }

    /// Resolves a pattern and returns the locals it binds, without putting
    /// them in scope.
    fn pattern_bindings(&mut self, ast: &Ast, pat: PatId) -> Vec<(Symbol, LocalId)> {
        let mut out = Vec::new();
        self.pattern(ast, pat, &mut out, None);
        out
    }

    /// Resolves `pat`, pushing new bindings to `out`. Inside the second and
    /// later alternatives of an or-pattern, `shared` holds the first
    /// alternative's bindings, which every alternative must bind and reuse.
    fn pattern(
        &mut self,
        ast: &Ast,
        pat: PatId,
        out: &mut Vec<(Symbol, LocalId)>,
        shared: Option<&HashMap<Symbol, LocalId>>,
    ) {
        crate::stack::deep(|| match &ast[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::EnumVariant(_) | PatKind::Error => {}
            PatKind::Bind { name, mutable } => {
                if !*mutable && let Some(def) = self.const_named(name.name) {
                    self.out.pats.insert(pat, PatRes::Const(def));
                    return;
                }
                if out.iter().any(|(n, _)| *n == name.name) {
                    let text = self.text(name.name);
                    self.error(name.span, ResolveErrorKind::DuplicateBinding { name: text });
                    return;
                }
                let local = match shared {
                    Some(shared) => match shared.get(&name.name) {
                        Some(&local) => local,
                        None => {
                            let text = self.text(name.name);
                            self.error(name.span, ResolveErrorKind::OrPatternMismatch { name: text });
                            return;
                        }
                    },
                    None => self.new_local(*name, *mutable, pat),
                };
                self.out.pats.insert(pat, PatRes::Binding(local));
                out.push((name.name, local));
            }
            PatKind::Path(path) => {
                self.path(ast, *path);
            }
            PatKind::Range { start, end, .. } => {
                for bound in [*start, *end] {
                    if matches!(ast[bound].kind, ExprKind::Name(_) | ExprKind::Path { .. }) {
                        self.expr(ast, bound);
                    }
                }
            }
            PatKind::Struct { ty, fields, .. } => {
                if let Some(ty) = ty {
                    self.expr(ast, *ty);
                }
                for field in ast.list(*fields) {
                    match field {
                        FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => self.pattern(ast, *pat, out, shared),
                    }
                }
            }
            PatKind::Present(inner) => self.pattern(ast, *inner, out, shared),
            PatKind::Or(alternatives) => {
                let alternatives = ast.list(*alternatives);
                let mut first = Vec::new();
                self.pattern(ast, alternatives[0], &mut first, shared);
                let names: HashMap<Symbol, LocalId> = first.iter().copied().collect();
                for &alternative in &alternatives[1..] {
                    let mut seen = Vec::new();
                    self.pattern(ast, alternative, &mut seen, Some(&names));
                    for &name in names.keys() {
                        if !seen.iter().any(|(n, _)| *n == name) {
                            let text = self.text(name);
                            self.error(
                                ast[alternative].span,
                                ResolveErrorKind::OrPatternMismatch { name: text },
                            );
                        }
                    }
                }
                for (name, local) in first {
                    if out.iter().any(|(n, _)| *n == name) {
                        let text = self.text(name);
                        let span = self.out.locals[local.index()].name.span;
                        self.error(span, ResolveErrorKind::DuplicateBinding { name: text });
                    } else {
                        out.push((name, local));
                    }
                }
            }
        })
    }

    // ---------------------------------------------------------------------
    // Expressions

    fn name(&mut self, expr: ExprId, ident: Ident, soft: bool) -> Option<Res> {
        match self.lookup(ident.name) {
            Some(res) => {
                self.out.names.insert(expr, res);
                Some(res)
            }
            None => {
                if !soft {
                    let text = self.text(ident.name);
                    self.error(ident.span, ResolveErrorKind::UnresolvedName { name: text });
                }
                None
            }
        }
    }

    /// Resolves the module part of a path and returns what the whole path
    /// names, or `None` once the path leaves modules or fails.
    fn path(&mut self, ast: &Ast, expr: ExprId) -> Option<Res> {
        crate::stack::deep(|| {
            match &ast[expr].kind {
                ExprKind::Name(ident) => {
                    let ident = *ident;
                    let res = match self.roots.of(ident.name) {
                        Some(PathRoot::Package) => Res::Def(self.items.root),
                        Some(PathRoot::Super) => match self.db.def(self.data.module).parent {
                            Some(parent) => Res::Def(parent),
                            None => {
                                self.error(ident.span, ResolveErrorKind::SuperAtRoot);
                                return None;
                            }
                        },
                        None => self.name(expr, ident, false)?,
                    };
                    self.out.names.insert(expr, res);
                    Some(res)
                }
                ExprKind::Path { base, name } => {
                    let (base, name) = (*base, *name);
                    let Some(Res::Def(module)) = self.path(ast, base) else {
                        return None;
                    };
                    if self.db.def(module).kind != DefKind::Module {
                        return None;
                    }
                    let def = match self.roots.of(name.name) {
                        // `super::super` climbs again; `super` anywhere else, and
                        // `package` anywhere but the head, is an error.
                        Some(PathRoot::Super) if self.roots.is_super_chain(ast, base) => {
                            match self.db.def(module).parent {
                                Some(parent) => parent,
                                None => {
                                    self.error(name.span, ResolveErrorKind::SuperAtRoot);
                                    return None;
                                }
                            }
                        }
                        Some(root) => {
                            self.error(name.span, ResolveErrorKind::PathRootInside { name: root.text() });
                            return None;
                        }
                        None => self.module_member(module, name)?,
                    };
                    let res = Res::Def(def);
                    self.out.names.insert(expr, res);
                    Some(res)
                }
                _ => {
                    self.expr(ast, expr);
                    None
                }
            }
        })
    }

    fn module_member(&mut self, module: DefId, name: Ident) -> Option<DefId> {
        let module_data = self.db.def(module).clone();
        let module_name = module_data.name.map(|n| self.text(n)).unwrap_or_default();
        // Another package's module is seen as its import resolution left it,
        // `pub use` re-exports included.
        let map = match module_data.package == self.data.package {
            true => self.map.clone(),
            false => self.db.def_map(module_data.package),
        };
        let Some(scope) = map.modules.get(&module) else {
            self.internal(name.span, "a module has no scope");
            return None;
        };
        let found = scope.names.get(&name.name).map(|binding| (binding.def, binding.vis));
        match found {
            Some((def, vis)) if visible(self.db, vis, module, self.data.module) => Some(def),
            Some(_) => {
                let text = self.text(name.name);
                self.error(name.span, ResolveErrorKind::Private { name: text });
                None
            }
            None => {
                let text = self.text(name.name);
                self.error(
                    name.span,
                    ResolveErrorKind::NotInModule { name: text, module: module_name },
                );
                None
            }
        }
    }

    fn cond(&mut self, ast: &Ast, cond: Cond) {
        match cond {
            Cond::Expr(expr) => self.expr(ast, expr),
            Cond::Let { pat, value, .. } => {
                self.expr(ast, value);
                let bindings = self.pattern_bindings(ast, pat);
                self.frames.push(Frame::Locals(bindings));
            }
        }
    }

    fn label_target(&mut self, label: Option<Ident>, span: Span, is_break: bool) -> Option<ExprId> {
        match label {
            Some(label) => {
                let found = self
                    .loops
                    .iter()
                    .rev()
                    .find(|(name, _)| *name == Some(label.name))
                    .map(|(_, e)| *e);
                if found.is_none() {
                    let text = self.text(label.name);
                    self.error(label.span, ResolveErrorKind::UndefinedLabel { name: text });
                }
                found
            }
            None => {
                let found = self.loops.last().map(|(_, e)| *e);
                if found.is_none() {
                    let kind = if is_break {
                        ResolveErrorKind::BreakOutsideLoop
                    } else {
                        ResolveErrorKind::ContinueOutsideLoop
                    };
                    self.error(span, kind);
                }
                found
            }
        }
    }

    fn in_loop(&mut self, label: Option<Ident>, expr: ExprId, f: impl FnOnce(&mut Self)) {
        self.loops.push((label.map(|l| l.name), expr));
        f(self);
        self.loops.pop();
    }

    fn expr(&mut self, ast: &Ast, expr: ExprId) {
        crate::stack::deep(|| {
            let span = ast[expr].span;
            match &ast[expr].kind {
                ExprKind::Lit(_) | ExprKind::EnumLit(_) | ExprKind::Error => {}
                // `package` and `super` alone name their modules, as module
                // values (spec 5.6.6).
                ExprKind::Name(ident) => match self.roots.of(ident.name) {
                    Some(_) => {
                        self.path(ast, expr);
                    }
                    None => {
                        self.name(expr, *ident, false);
                    }
                },
                ExprKind::SelfType => match self.self_owner() {
                    Some(owner) => {
                        self.out.names.insert(expr, Res::SelfType(owner));
                    }
                    None => self.error(span, ResolveErrorKind::SelfOutsideImpl),
                },
                ExprKind::Path { .. } => {
                    self.path(ast, expr);
                }
                ExprKind::Field { base, .. }
                | ExprKind::OptField { base, .. }
                | ExprKind::Unwrap(base)
                | ExprKind::Paren(base)
                | ExprKind::Spread(base)
                | ExprKind::Unary { operand: base, .. } => self.expr(ast, *base),
                ExprKind::Instantiate { base, inferred } => {
                    self.expr(ast, *base);
                    self.all(ast, ast.list(*inferred));
                }
                ExprKind::Call { callee, inferred, args } => {
                    if let ExprKind::Field { name: FieldName::Named(name), .. }
                    | ExprKind::OptField { name: FieldName::Named(name), .. } = ast[*callee].kind
                        && let Some(def) = self.function_named(name.name)
                    {
                        self.out.method_fns.insert(*callee, def);
                    }
                    self.expr(ast, *callee);
                    if let Some(inferred) = inferred {
                        self.all(ast, ast.list(*inferred));
                    }
                    self.all(ast, ast.list(*args));
                }
                ExprKind::Builtin { args, .. } | ExprKind::Array(args) => self.all(ast, ast.list(*args)),
                ExprKind::Index { base: lhs, index: rhs }
                | ExprKind::ArrayRepeat { elem: lhs, len: rhs }
                | ExprKind::Binary { lhs, rhs, .. }
                | ExprKind::Is { lhs, rhs, .. }
                | ExprKind::Cast { expr: lhs, ty: rhs }
                | ExprKind::Assign { lhs, rhs }
                | ExprKind::CompoundAssign { lhs, rhs, .. } => {
                    self.expr(ast, *lhs);
                    self.expr(ast, *rhs);
                }
                ExprKind::Catch { lhs, binding, handler } => {
                    self.expr(ast, *lhs);
                    let depth = self.frames.len();
                    if let Some(binding) = binding {
                        let bindings = self.pattern_bindings(ast, *binding);
                        self.frames.push(Frame::Locals(bindings));
                    }
                    self.expr(ast, *handler);
                    self.frames.truncate(depth);
                }
                ExprKind::StructLit { ty, fields } => {
                    self.opt(ast, *ty);
                    for field in ast.list(*fields) {
                        match field {
                            FieldInit::Named { value, .. } => self.expr(ast, *value),
                            FieldInit::Positional(value) => match ast[*value].kind {
                                ExprKind::Name(ident) => {
                                    self.name(*value, ident, true);
                                }
                                _ => self.expr(ast, *value),
                            },
                        }
                    }
                }
                ExprKind::Range { start, end, is_count: _, inclusive: _ } => {
                    self.opt(ast, *start);
                    self.opt(ast, *end);
                }
                ExprKind::Block(block) | ExprKind::Unsafe(block) => self.block(ast, block),
                ExprKind::If { cond, then, otherwise } => {
                    let depth = self.frames.len();
                    self.cond(ast, *cond);
                    self.block(ast, then);
                    self.frames.truncate(depth);
                    self.opt(ast, *otherwise);
                }
                ExprKind::Match { scrutinee, arms } => {
                    self.expr(ast, *scrutinee);
                    for arm in ast.list(*arms) {
                        let depth = self.frames.len();
                        let bindings = self.pattern_bindings(ast, arm.pat);
                        self.frames.push(Frame::Locals(bindings));
                        self.opt(ast, arm.guard);
                        self.expr(ast, arm.body);
                        self.frames.truncate(depth);
                    }
                }
                ExprKind::While { label, cond, body } => {
                    self.in_loop(*label, expr, |this| {
                        let depth = this.frames.len();
                        this.cond(ast, *cond);
                        this.block(ast, body);
                        this.frames.truncate(depth);
                    });
                }
                ExprKind::For { label, pat, iter, body } => {
                    self.expr(ast, *iter);
                    self.in_loop(*label, expr, |this| {
                        let depth = this.frames.len();
                        let bindings = this.pattern_bindings(ast, *pat);
                        this.frames.push(Frame::Locals(bindings));
                        this.block(ast, body);
                        this.frames.truncate(depth);
                    });
                }
                ExprKind::Loop { label, body } => {
                    self.in_loop(*label, expr, |this| this.block(ast, body));
                }
                ExprKind::Break { label, value } => {
                    if let Some(target) = self.label_target(*label, span, true) {
                        self.out.labels.insert(expr, target);
                    }
                    self.opt(ast, *value);
                }
                ExprKind::Continue { label } => {
                    if let Some(target) = self.label_target(*label, span, false) {
                        self.out.labels.insert(expr, target);
                    }
                }
                ExprKind::Return(value) => self.opt(ast, *value),
                ExprKind::Closure { params, ret, body } => {
                    let depth = self.frames.len();
                    let loops = std::mem::take(&mut self.loops);
                    self.out.captures.entry(expr).or_default();
                    self.frames.push(Frame::Closure(expr));
                    self.frames.push(Frame::Locals(Vec::new()));
                    self.params(ast, ast.list(*params), None);
                    self.opt(ast, *ret);
                    self.expr(ast, *body);
                    self.frames.truncate(depth);
                    self.loops = loops;
                }
                ExprKind::FnType { params, ret } => {
                    self.all(ast, ast.list(*params));
                    self.opt(ast, *ret);
                }
                ExprKind::StructType { fields } | ExprKind::UnionType { fields } => self.fields(ast, ast.list(*fields)),
                ExprKind::EnumType { backing, variants } => {
                    self.opt(ast, *backing);
                    self.variants(ast, ast.list(*variants));
                }
                ExprKind::TypeType { bounds } => {
                    if let Some(bounds) = bounds {
                        self.all(ast, ast.list(*bounds));
                    }
                }
            }
        })
    }
}

/// A keyword that starts a path: `package`, the package's root module, or
/// `super`, the parent module. The parser gives each as an `Ident` spelled
/// as the keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PathRoot {
    Package,
    Super,
}

impl PathRoot {
    pub(super) fn text(self) -> &'static str {
        match self {
            PathRoot::Package => "package",
            PathRoot::Super => "super",
        }
    }
}

/// The symbols of the path-root keywords, to tell them apart from names.
#[derive(Clone, Copy, Debug)]
pub(super) struct PathRoots {
    package: Symbol,
    sup: Symbol,
}

impl PathRoots {
    pub(super) fn new(db: &mut Db) -> PathRoots {
        PathRoots {
            package: db.interner.intern("package"),
            sup: db.interner.intern("super"),
        }
    }

    /// The path-root keyword `name` is, if any.
    pub(super) fn of(self, name: Symbol) -> Option<PathRoot> {
        match name {
            _ if name == self.package => Some(PathRoot::Package),
            _ if name == self.sup => Some(PathRoot::Super),
            _ => None,
        }
    }

    /// Whether the path `expr` is `super` or `super::super...`.
    fn is_super_chain(self, ast: &Ast, expr: ExprId) -> bool {
        crate::stack::deep(|| match ast[expr].kind {
            ExprKind::Name(ident) => ident.name == self.sup,
            ExprKind::Path { base, name } => (name.name == self.sup) && self.is_super_chain(ast, base),
            _ => false,
        })
    }
}
