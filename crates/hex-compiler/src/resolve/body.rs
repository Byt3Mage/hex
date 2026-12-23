//! Resolves the names inside one definition. It walks the definition's tree
//! with a stack of frames, innermost last, which hold what each construct
//! around a name puts in scope. A name in no frame is looked up in the scope
//! the definition is declared in and those around it, then among the
//! package's dependencies, the prelude, and the compiler's own names (spec
//! 4.4.2).

use std::rc::Rc;

use hex_syntax::{ast::*, fx::HashMap, span::Span, stack, symbol::Symbol};

use super::{
    Builtin, Def, DefId, DefKind, Local, LocalId, OriginRes, PackageItems, PatRes, PathRoot, Res, Resolution,
    ResolveErrorKind, ScopeId, error, for_each_asm_operand,
};
use crate::db::Db;

pub(crate) fn resolution(db: &mut Db, def: DefId) -> Resolution {
    let data = *db.def(def);
    let items = db.package_items(data.package);
    let Some(item) = data.item else { return Resolution::default() };
    let deps = db
        .visible_packages(data.package)
        .into_iter()
        .map(|dep| (db.package(dep).name, db.package_items(dep).root))
        .collect();
    let parsed = db.file_ast(data.file);
    let mut resolver = Resolver {
        db,
        ast: &parsed.ast,
        def,
        data,
        items,
        deps,
        frames: Vec::new(),
        exits: Vec::new(),
        closure: None,
        in_asm: false,
        out: Resolution::default(),
    };
    resolver.item(item);
    resolver.out
}

/// The names one construct puts in scope.
enum Frame {
    /// The bindings made so far in a block, a pattern, or a parameter list.
    Locals(Vec<(Symbol, LocalId)>),
    /// The items of a block.
    Items(ScopeId),
    /// The parameters of `owner` known at compile time, by index.
    Generics { owner: DefId, names: Vec<Symbol> },
    /// `Self`.
    SelfType(DefId),
    /// The run-time parameters declared by a plain name, in the signature
    /// they belong to. Only origins see them: a type sees the ones before
    /// it, which are in a `Locals` frame.
    Signature(Vec<(Symbol, LocalId)>),
    /// The parameters of the function type `ty`, which only origins see.
    FnType { ty: ExprId, names: Vec<Option<Symbol>> },
}

/// What a `break` or `continue` may go to or must not leave.
#[derive(Clone, Copy)]
enum Exit {
    Loop {
        label: Option<Symbol>,
        expr: ExprId,
    },
    /// `what` runs on its own, so nothing in it can jump out.
    Barrier {
        what: &'static str,
    },
}

struct Resolver<'a> {
    db: &'a Db,
    ast: &'a Ast,
    def: DefId,
    data: Def,
    items: Rc<PackageItems>,
    /// The packages this one can name, as root modules.
    deps: Vec<(Symbol, DefId)>,
    frames: Vec<Frame>,
    /// The loops and barriers around the code, innermost last.
    exits: Vec<Exit>,
    /// The innermost closure around the code.
    closure: Option<ExprId>,
    /// Whether a name that is not found is left for the assembly checker.
    in_asm: bool,
    out: Resolution,
}

impl<'a> Resolver<'a> {
    fn error(&mut self, span: Span, kind: ResolveErrorKind) {
        self.out.diagnostics.push(error(self.data.file, span, kind));
    }

    fn text(&self, symbol: Symbol) -> String {
        self.db.text(symbol).to_string()
    }

    /// Runs `f`, and drops the frames it leaves.
    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let depth = self.frames.len();
        f(self);
        self.frames.truncate(depth);
    }

    /// Runs `f` for code that `exit` is around.
    fn inside(&mut self, exit: Exit, f: impl FnOnce(&mut Self)) {
        self.exits.push(exit);
        f(self);
        self.exits.pop();
    }

    // ---------------------------------------------------------------------
    // Lookup

    fn lookup(&self, name: Symbol) -> Option<Res> {
        let framed = self.frames.iter().rev().find_map(|frame| match frame {
            Frame::Locals(locals) => find(locals, name).map(Res::Local),
            Frame::Items(scope) => self
                .db
                .scope(*scope)
                .names
                .get(&name)
                .map(|binding| Res::Def(binding.def)),
            Frame::Generics { owner, names } => {
                position(names, name).map(|index| Res::Generic { owner: *owner, index })
            }
            Frame::SelfType(_) | Frame::Signature(_) | Frame::FnType { .. } => None,
        });
        framed.or_else(|| self.lookup_outside(name))
    }

    /// Looks `name` up around the definition.
    fn lookup_outside(&self, name: Symbol) -> Option<Res> {
        std::iter::successors(Some(self.data.scope), |&scope| self.db.scope(scope).parent)
            .find_map(|scope| self.db.scope(scope).names.get(&name))
            .map(|binding| binding.def)
            .or_else(|| self.deps.iter().find(|(dep, _)| *dep == name).map(|&(_, root)| root))
            .or_else(|| self.db.scope(Db::PRELUDE).names.get(&name).map(|binding| binding.def))
            .map(Res::Def)
            .or_else(|| Builtin::from_name(self.db.text(name)).map(Res::Builtin))
    }

    /// The definition of kind `kind` that `name` refers to, if it does.
    fn lookup_def(&self, name: Symbol, kind: DefKind) -> Option<DefId> {
        match self.lookup(name)? {
            Res::Def(def) if self.db.def(def).kind == kind => Some(def),
            _ => None,
        }
    }

    // ---------------------------------------------------------------------
    // Items

    fn item(&mut self, id: ItemId) {
        let ast = self.ast;
        let item = &ast[id];
        if let Some(parent) = self.data.parent {
            self.member_of(parent);
        }
        match &item.kind {
            ItemKind::Fn(decl) => {
                self.fn_generics(decl);
                self.attrs(item);
                self.function(decl);
            }
            ItemKind::Struct(decl) | ItemKind::Union(decl) => {
                self.push_generics(self.def, ast.list(decl.params).iter().map(|param| param.name));
                self.frames.push(Frame::SelfType(self.def));
                self.generics(decl.params);
                self.attrs(item);
                self.exprs(decl.backing.as_slice());
                self.preds(decl.preds);
                self.fields(decl.fields);
            }
            ItemKind::Enum(decl) => {
                self.frames.push(Frame::SelfType(self.def));
                self.attrs(item);
                self.exprs(decl.backing.as_slice());
                self.variants(decl.variants);
            }
            ItemKind::Trait(decl) => {
                self.push_generics(self.def, ast.list(decl.params).iter().map(|param| param.name));
                self.frames.push(Frame::SelfType(self.def));
                self.generics(decl.params);
                self.attrs(item);
                self.exprs(decl.supers.as_slice());
                self.preds(decl.preds);
            }
            ItemKind::Impl(decl) => {
                self.push_generics(self.def, ast.list(decl.generics).iter().map(|param| param.name));
                self.frames.push(Frame::SelfType(self.def));
                self.generics(decl.generics);
                self.attrs(item);
                self.exprs(decl.trait_ref.as_slice());
                self.expr(decl.self_ty);
                self.preds(decl.preds);
            }
            ItemKind::Const(decl) => {
                self.push_generics(self.def, ast.list(decl.params).iter().map(|param| param.name));
                self.generics(decl.params);
                self.attrs(item);
                self.exprs(decl.ty.as_slice());
                self.exprs(decl.value.as_slice());
            }
            ItemKind::Static(decl) => {
                self.attrs(item);
                self.exprs(&[decl.ty, decl.value]);
            }
            ItemKind::Mod(_) => self.attrs(item),
            ItemKind::Use(_) => {}
        }
    }

    /// Puts in scope what a member sees of the trait or impl `parent`: its
    /// parameters and `Self`. An item in a function sees nothing of it.
    fn member_of(&mut self, parent: DefId) {
        let ast = self.ast;
        let Some(item) = self.db.def(parent).item else { return };
        let params = match &ast[item].kind {
            ItemKind::Trait(decl) => decl.params,
            ItemKind::Impl(decl) => decl.generics,
            _ => return,
        };
        let names = ast.list(params).iter().map(|param| param.name.name).collect();
        self.frames.push(Frame::Generics { owner: parent, names });
        self.frames.push(Frame::SelfType(parent));
    }

    /// The attributes of `item`, which may name its parameters.
    fn attrs(&mut self, item: &Item) {
        let ast = self.ast;
        for attr in ast.list(item.attrs) {
            for arg in ast.list(attr.args) {
                if let AttrArg::Name { arg: Some(arg), .. } = arg {
                    self.expr(*arg);
                }
            }
        }
        self.exprs(ast.list(item.user_attrs));
    }

    /// Puts the parameters `names` of `owner` in scope, by index. One
    /// declared twice is reported, and the first keeps the name.
    fn push_generics(&mut self, owner: DefId, names: impl Iterator<Item = Ident>) {
        let mut symbols: Vec<Symbol> = Vec::new();
        for name in names {
            let text = self.text(name.name);
            if text == "'static" {
                self.error(name.span, ResolveErrorKind::StaticOriginDeclared);
            } else if symbols.contains(&name.name) {
                self.error(name.span, ResolveErrorKind::DuplicateBinding { name: text });
            }
            symbols.push(name.name);
        }
        self.frames.push(Frame::Generics { owner, names: symbols });
    }

    /// Puts the parameters of a function known at compile time in scope:
    /// those in `<...>`, then the comptime ones.
    fn fn_generics(&mut self, decl: &FnDecl) {
        let ast = self.ast;
        let mut names: Vec<Ident> = ast.list(decl.generics).iter().map(|param| param.name).collect();
        for (_, param) in decl.comptime_params(ast) {
            match ast[param.pat].kind {
                PatKind::Bind { name, mutable: false } => names.push(name),
                // The parser reports a `mut` one.
                PatKind::Bind { .. } => {}
                _ => self.error(ast[param.pat].span, ResolveErrorKind::ComptimeParamPattern),
            }
        }
        self.push_generics(self.def, names.into_iter());
    }

    /// The types and the outlives bounds of declared parameters.
    fn generics(&mut self, params: List<GenericParam>) {
        for param in self.ast.list(params) {
            match param.kind {
                GenericKind::Value(ty) => self.exprs(ty.as_slice()),
                GenericKind::Origin { outlives: Some(origin) } => self.origin(origin),
                GenericKind::Origin { outlives: None } => {}
            }
        }
    }

    fn preds(&mut self, preds: List<WherePred>) {
        for pred in self.ast.list(preds) {
            match *pred {
                WherePred::Expr(expr) => self.expr(expr),
                WherePred::Bound { subject, bound } => self.exprs(&[subject, bound]),
                WherePred::Outlives { origin, bound } => {
                    self.origin_name(origin);
                    self.origin(bound);
                }
            }
        }
    }

    fn fields(&mut self, fields: List<FieldDecl>) {
        for field in self.ast.list(fields) {
            self.exprs(self.ast.list(field.user_attrs));
            self.exprs(field.ty.as_slice());
        }
    }

    fn variants(&mut self, variants: List<Variant>) {
        for variant in self.ast.list(variants) {
            self.exprs(self.ast.list(variant.user_attrs));
            self.exprs(variant.value.as_slice());
        }
    }

    // ---------------------------------------------------------------------
    // Functions and closures

    fn function(&mut self, decl: &FnDecl) {
        let ast = self.ast;
        let params = ast.list(decl.params);
        for param in params {
            self.exprs(ast.list(param.user_attrs));
        }
        let is_comptime = |param: &Param| param.is_comptime(ast);
        self.signature(decl.generics, params, is_comptime, |this| {
            this.exprs(decl.ret.as_slice());
            this.preds(decl.preds);
        });
        if let Some(body) = &decl.body {
            self.block(body);
        }
    }

    /// Resolves the signature of a function or a closure, and leaves its
    /// run-time parameters in scope. `skip` tells which of `params` are
    /// comptime, whose names are in scope already. `rest` resolves what comes
    /// after the parameters.
    ///
    /// A type sees the parameters before it, but an origin in it sees all of
    /// them (spec 4.4.9), so they are declared before any type is resolved.
    fn signature(
        &mut self,
        generics: List<GenericParam>,
        params: &[Param],
        skip: impl Fn(&Param) -> bool,
        rest: impl FnOnce(&mut Self),
    ) {
        let mut bound = Vec::new();
        // The bindings of each parameter end at these places in `bound`.
        let mut ends = Vec::new();
        for param in params {
            if !skip(param) {
                self.pattern(param.pat, false, &mut bound, None);
            }
            ends.push(bound.len());
        }
        let mut plain = Vec::new();
        for &(name, id) in &bound {
            let local = &mut self.out.locals[id.index()];
            local.is_param = params.iter().any(|param| param.pat == local.pat);
            if local.is_param {
                plain.push((name, id));
            }
        }
        self.report_shared_names(&bound);

        let at = self.frames.len();
        self.frames.push(Frame::Signature(plain));
        self.generics(generics);
        self.frames.push(Frame::Locals(Vec::new()));
        let mut start = 0;
        for (param, end) in params.iter().zip(ends) {
            self.exprs(param.ty.as_slice());
            self.add_locals(&bound[start..end]);
            start = end;
        }
        rest(self);
        self.frames.remove(at);
    }

    /// Reports each run-time parameter of a function with the name of one of
    /// its other parameters (spec 4.4.4).
    fn report_shared_names(&mut self, bound: &[(Symbol, LocalId)]) {
        if self.closure.is_some() {
            return;
        }
        for &(name, local) in bound {
            let shared = self.frames.iter().any(|frame| match frame {
                Frame::Generics { owner, names } => (*owner == self.def) && names.contains(&name),
                _ => false,
            });
            if shared {
                let span = self.out.locals[local.index()].name.span;
                let name = self.text(name);
                self.error(span, ResolveErrorKind::DuplicateBinding { name });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Origins

    fn origin(&mut self, origin: Origin) {
        for item in self.ast.list(origin.items) {
            match *item {
                OriginItem::Name(name) => self.origin_name(name),
                OriginItem::Place { root, .. } => self.origin_place(root),
            }
        }
    }

    /// `'o`. The name holds its `'`, so it is found only among origin
    /// parameters.
    fn origin_name(&mut self, name: Ident) {
        let res = match self.lookup(name.name) {
            Some(Res::Generic { owner, index }) => OriginRes::Generic { owner, index },
            _ if self.db.text(name.name) == "'static" => OriginRes::Static,
            _ => {
                let kind = ResolveErrorKind::UnresolvedOrigin { name: self.text(name.name) };
                self.error(name.span, kind);
                return;
            }
        };
        self.out.origins.insert(name.span.start, res);
    }

    /// The name that a place in an origin starts with. It is looked up like
    /// any name, among the parameters of function types and of the signature
    /// around it too, and must be a parameter (spec 10.8.2).
    fn origin_place(&mut self, root: Ident) {
        let name = root.name;
        // `Some(None)` for a name that is something else.
        let found = self.frames.iter().rev().find_map(|frame| match frame {
            Frame::Signature(params) => find(params, name).map(|local| Some(OriginRes::Param(local))),
            Frame::FnType { ty, names } => {
                let index = position(names, Some(name))?;
                Some(Some(OriginRes::FnTypeParam { ty: *ty, index }))
            }
            Frame::Locals(locals) => {
                let local = find(locals, name)?;
                let is_param = self.out.locals[local.index()].is_param;
                Some(is_param.then_some(OriginRes::Param(local)))
            }
            Frame::Items(scope) => self.db.scope(*scope).names.contains_key(&name).then_some(None),
            Frame::Generics { names, .. } => names.contains(&name).then_some(None),
            Frame::SelfType(_) => None,
        });
        match found {
            Some(Some(res)) => {
                self.out.origins.insert(root.span.start, res);
            }
            None if self.lookup_outside(name).is_none() => {
                let kind = ResolveErrorKind::UnresolvedName { name: self.text(name) };
                self.error(root.span, kind);
            }
            _ => {
                let kind = ResolveErrorKind::OriginNotParam { name: self.text(name) };
                self.error(root.span, kind);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Blocks and patterns

    fn block(&mut self, block: &Block) {
        let ast = self.ast;
        let first_item = ast.list(block.stmts).iter().find_map(|&stmt| match ast[stmt].kind {
            StmtKind::Item(item) => Some(item),
            _ => None,
        });
        self.scoped(|this| {
            if let Some(first) = first_item {
                let scope = this.items.block_scopes[&(this.data.file, first)];
                this.frames.push(Frame::Items(scope));
            }
            this.frames.push(Frame::Locals(Vec::new()));
            for &stmt in ast.list(block.stmts) {
                this.stmt(stmt);
            }
            this.exprs(block.tail.as_slice());
        });
    }

    fn stmt(&mut self, stmt: StmtId) {
        match self.ast[stmt].kind {
            StmtKind::Decl { mutable, pat, ty, value, otherwise } => {
                self.exprs(ty.as_slice());
                self.exprs(value.as_slice());
                // It runs when the pattern does not match, so it sees none
                // of the bindings.
                self.exprs(otherwise.as_slice());
                let bound = self.bindings(pat, mutable);
                self.add_locals(&bound);
            }
            StmtKind::Expr { expr, .. } => self.expr(expr),
            StmtKind::Item(_) => {}
            StmtKind::Defer { on_error: _, binding, body } => self.scoped(|this| {
                if let Some(binding) = binding {
                    let bound = this.bindings(binding, false);
                    this.frames.push(Frame::Locals(bound));
                }
                this.inside(Exit::Barrier { what: "a deferred statement" }, |this| this.expr(body));
            }),
            StmtKind::Asm(asm) => {
                for bind in self.ast.list(asm.binds) {
                    self.expr(bind.value);
                }
                self.in_asm = true;
                for_each_asm_operand(self.ast, asm.items, |expr| self.expr(expr));
                self.in_asm = false;
            }
        }
    }

    /// Puts more bindings in scope beside those of the innermost frame.
    fn add_locals(&mut self, bound: &[(Symbol, LocalId)]) {
        match self.frames.last_mut() {
            Some(Frame::Locals(locals)) => locals.extend_from_slice(bound),
            _ => self.frames.push(Frame::Locals(bound.to_vec())),
        }
    }

    /// Resolves a whole pattern, and gives the bindings it makes without
    /// putting them in scope. With `mutable`, a `mut` is before it.
    fn bindings(&mut self, pat: PatId, mutable: bool) -> Vec<(Symbol, LocalId)> {
        let mut bound = Vec::new();
        self.pattern(pat, mutable, &mut bound, None);
        bound
    }

    /// Resolves `pat` and adds the bindings it makes to `bound`. In every
    /// alternative of an or-pattern but the first, `shared` holds the first's
    /// bindings, which each other alternative makes again.
    fn pattern(
        &mut self,
        pat: PatId,
        mutable: bool,
        bound: &mut Vec<(Symbol, LocalId)>,
        shared: Option<&HashMap<Symbol, LocalId>>,
    ) {
        let ast = self.ast;
        stack::deep(|| match ast[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::EnumVariant(_) | PatKind::Error => {}
            PatKind::Bind { name, mutable: own } => {
                let mutable = mutable || own;
                match self.lookup_def(name.name, DefKind::Const) {
                    Some(constant) if !mutable => {
                        self.out.pats.insert(pat, PatRes::Const(constant));
                    }
                    _ => self.binding(pat, name, mutable, bound, shared),
                }
            }
            PatKind::Rest { name, mutable: own } => {
                if let Some(name) = name {
                    self.binding(pat, name, mutable || own, bound, shared);
                }
            }
            PatKind::Path(path) => self.expr(path),
            PatKind::Range { start, end, .. } => self.exprs(&[start, end]),
            PatKind::Struct { ty, fields, .. } => {
                self.exprs(ty.as_slice());
                for field in ast.list(fields) {
                    let (FieldPat::Named { pat, .. } | FieldPat::Positional(pat)) = *field;
                    self.pattern(pat, mutable, bound, shared);
                }
            }
            PatKind::Slice(pats) => {
                for &pat in ast.list(pats) {
                    self.pattern(pat, mutable, bound, shared);
                }
            }
            PatKind::Present(pat) => self.pattern(pat, mutable, bound, shared),
            PatKind::Or(alternatives) => self.or_pattern(ast.list(alternatives), mutable, bound, shared),
        });
    }

    fn or_pattern(
        &mut self,
        alternatives: &[PatId],
        mutable: bool,
        bound: &mut Vec<(Symbol, LocalId)>,
        shared: Option<&HashMap<Symbol, LocalId>>,
    ) {
        let Some((&first, others)) = alternatives.split_first() else { return };
        let start = bound.len();
        self.pattern(first, mutable, bound, shared);
        let made: Vec<(Symbol, LocalId)> = bound[start..].to_vec();
        let first_made: HashMap<Symbol, LocalId> = made.iter().copied().collect();
        for &other in others {
            let mut again = Vec::new();
            self.pattern(other, mutable, &mut again, Some(&first_made));
            for &(name, _) in &made {
                if find(&again, name).is_none() {
                    let kind = ResolveErrorKind::OrPatternMismatch { name: self.text(name) };
                    self.error(self.ast[other].span, kind);
                }
            }
        }
    }

    fn binding(
        &mut self,
        pat: PatId,
        name: Ident,
        mutable: bool,
        bound: &mut Vec<(Symbol, LocalId)>,
        shared: Option<&HashMap<Symbol, LocalId>>,
    ) {
        if find(bound, name.name).is_some() {
            let kind = ResolveErrorKind::DuplicateBinding { name: self.text(name.name) };
            self.error(name.span, kind);
            return;
        }
        let local = match shared {
            None => {
                self.out.locals.push(Local {
                    name,
                    mutable,
                    pat,
                    closure: self.closure,
                    is_param: false,
                });
                LocalId::new(self.out.locals.len() - 1)
            }
            Some(shared) => match shared.get(&name.name) {
                Some(&local) => {
                    self.out.locals[local.index()].mutable |= mutable;
                    local
                }
                None => {
                    let kind = ResolveErrorKind::OrPatternMismatch { name: self.text(name.name) };
                    self.error(name.span, kind);
                    return;
                }
            },
        };
        self.out.pats.insert(pat, PatRes::Binding(local));
        bound.push((name.name, local));
    }

    // ---------------------------------------------------------------------
    // Paths

    /// Resolves a name or path, and gives what the whole of it names. It is
    /// `None` when that depends on types, or was reported.
    fn path(&mut self, expr: ExprId) -> Option<Res> {
        let ast = self.ast;
        let res = stack::deep(|| match ast[expr].kind {
            ExprKind::Name(name) => match PathRoot::from_text(self.db.text(name.name)) {
                Some(PathRoot::Package) => Some(Res::Def(self.items.root)),
                Some(PathRoot::Super) => self.parent_of(self.data.module, name),
                None => {
                    let res = self.lookup(name.name);
                    if res.is_none() && !self.in_asm {
                        let kind = ResolveErrorKind::UnresolvedName { name: self.text(name.name) };
                        self.error(name.span, kind);
                    }
                    res
                }
            },
            ExprKind::Path { base, name } => {
                let Some(Res::Def(module)) = self.path(base) else { return None };
                if self.db.def(module).kind != DefKind::Module {
                    return None;
                }
                match PathRoot::from_text(self.db.text(name.name)) {
                    Some(PathRoot::Super) if self.climbs(base) => self.parent_of(module, name),
                    Some(_) => {
                        let kind = ResolveErrorKind::PathRootInside { name: self.text(name.name) };
                        self.error(name.span, kind);
                        None
                    }
                    None => self.module_member(module, name),
                }
            }
            _ => {
                self.expr(expr);
                None
            }
        })?;
        self.out.names.insert(expr, res);
        Some(res)
    }

    /// Whether the path `expr` is only `super`s.
    fn climbs(&self, expr: ExprId) -> bool {
        let mut expr = expr;
        loop {
            let (name, base) = match self.ast[expr].kind {
                ExprKind::Name(name) => (name, None),
                ExprKind::Path { base, name } => (name, Some(base)),
                _ => return false,
            };
            if PathRoot::from_text(self.db.text(name.name)) != Some(PathRoot::Super) {
                return false;
            }
            match base {
                Some(base) => expr = base,
                None => return true,
            }
        }
    }

    /// The module that `super` at `name` gives from `module`.
    fn parent_of(&mut self, module: DefId, name: Ident) -> Option<Res> {
        let parent = self.db.def(module).parent;
        if parent.is_none() {
            self.error(name.span, ResolveErrorKind::SuperAtRoot);
        }
        parent.map(Res::Def)
    }

    fn module_member(&mut self, module: DefId, name: Ident) -> Option<Res> {
        let kind = match self.db.module_scope(module).names.get(&name.name) {
            Some(binding) if self.db.visible(binding.vis, self.data.module) => return Some(Res::Def(binding.def)),
            Some(_) => ResolveErrorKind::Private { name: self.text(name.name) },
            None => ResolveErrorKind::NotInModule {
                name: self.text(name.name),
                module: self
                    .db
                    .def(module)
                    .name
                    .map_or(String::new(), |module| self.text(module.name)),
            },
        };
        self.error(name.span, kind);
        None
    }

    // ---------------------------------------------------------------------
    // Expressions

    fn exprs(&mut self, exprs: &[ExprId]) {
        for &expr in exprs {
            self.expr(expr);
        }
    }

    fn expr(&mut self, expr: ExprId) {
        stack::deep(|| self.expr_kind(expr));
    }

    fn expr_kind(&mut self, expr: ExprId) {
        let ast = self.ast;
        match ast[expr].kind {
            ExprKind::Lit(_) | ExprKind::EnumLit(_) | ExprKind::Error => {}
            ExprKind::Name(_) | ExprKind::Path { .. } => {
                self.path(expr);
            }
            ExprKind::SelfType => {
                let owner = self.frames.iter().rev().find_map(|frame| match frame {
                    Frame::SelfType(owner) => Some(*owner),
                    _ => None,
                });
                match owner {
                    Some(owner) => {
                        self.out.names.insert(expr, Res::SelfType(owner));
                    }
                    None => self.error(ast[expr].span, ResolveErrorKind::SelfOutsideType),
                }
            }
            ExprKind::Builtin { name, args } => {
                match self.db.builtins.get(&name.name) {
                    Some(&def) => {
                        self.out.names.insert(expr, Res::Def(def));
                    }
                    None => {
                        let kind = ResolveErrorKind::UnresolvedBuiltin { name: self.text(name.name) };
                        self.error(name.span, kind);
                    }
                }
                self.exprs(ast.list(args));
            }
            // The fields of a view are looked up in the struct's type.
            ExprKind::View { base, .. }
            | ExprKind::Field { base, .. }
            | ExprKind::OptField { base, .. }
            | ExprKind::Unwrap(base)
            | ExprKind::Paren(base)
            | ExprKind::Spread(base) => self.expr(base),
            ExprKind::Unary { op, operand } => {
                // `comptime if`, `match`, and `for` choose or repeat code of
                // the function around them (spec 7.5). Any other operand is
                // computed on its own.
                let chooses = matches!(
                    ast[operand].kind,
                    ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::For { .. }
                );
                match (op == UnOp::Comptime) && !chooses {
                    true => self.comptime(operand),
                    false => self.expr(operand),
                }
            }
            ExprKind::Ref { origin, operand, .. } => {
                if let Some(origin) = origin {
                    self.origin(origin);
                }
                self.expr(operand);
            }
            ExprKind::Origin(origin) => self.origin(origin),
            ExprKind::Instantiate { base, inferred } => {
                self.expr(base);
                self.exprs(ast.list(inferred));
            }
            ExprKind::Call { callee, inferred, args } => {
                if let ExprKind::Field { name: FieldName::Named(name), .. }
                | ExprKind::OptField { name: FieldName::Named(name), .. } = ast[callee].kind
                    && let Some(def) = self.lookup_def(name.name, DefKind::Fn)
                {
                    self.out.method_fns.insert(callee, def);
                }
                self.expr(callee);
                self.exprs(ast.list_or_empty(inferred));
                let is_trait = matches!(self.out.names.get(&callee), Some(Res::Def(def))
                    if self.db.def(*def).kind == DefKind::Trait);
                for &arg in ast.list(args) {
                    match ast[arg].kind {
                        // `Iterator(Item = i32)` fixes the trait's constant
                        // `Item`, which is no name in scope (spec 6.1.6).
                        ExprKind::Assign { lhs, rhs } if is_trait && matches!(ast[lhs].kind, ExprKind::Name(_)) => {
                            self.expr(rhs);
                        }
                        _ => self.expr(arg),
                    }
                }
            }
            ExprKind::Array(elems) => self.exprs(ast.list(elems)),
            ExprKind::ArrayRepeat { elem, len } => {
                self.expr(elem);
                self.comptime(len);
            }
            ExprKind::Index { base: lhs, index: rhs }
            | ExprKind::Binary { lhs, rhs, .. }
            | ExprKind::Is { lhs, rhs }
            | ExprKind::Cast { expr: lhs, ty: rhs }
            | ExprKind::Assign { lhs, rhs }
            | ExprKind::CompoundAssign { lhs, rhs, .. } => self.exprs(&[lhs, rhs]),
            ExprKind::Range { start, end, .. } => {
                self.exprs(start.as_slice());
                self.exprs(end.as_slice());
            }
            ExprKind::StructLit { ty, fields } => {
                self.exprs(ty.as_slice());
                for field in ast.list(fields) {
                    match *field {
                        FieldInit::Named { value, .. } => self.expr(value),
                        FieldInit::Positional(value) => self.positional(value),
                    }
                }
            }
            ExprKind::Catch { lhs, binding, handler } => {
                self.expr(lhs);
                self.scoped(|this| {
                    if let Some(binding) = binding {
                        let bound = this.bindings(binding, false);
                        this.frames.push(Frame::Locals(bound));
                    }
                    this.expr(handler);
                });
            }
            ExprKind::Block(block) | ExprKind::Unsafe(block) => self.block(&block),
            ExprKind::If { cond, then, otherwise } => {
                self.scoped(|this| {
                    this.cond(cond);
                    this.block(&then);
                });
                self.exprs(otherwise.as_slice());
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in ast.list(arms) {
                    self.scoped(|this| {
                        let bound = this.bindings(arm.pat, false);
                        this.frames.push(Frame::Locals(bound));
                        this.exprs(arm.guard.as_slice());
                        this.expr(arm.body);
                    });
                }
            }
            // Only the body of a loop is inside it (spec 9.11.6).
            ExprKind::While { label, cond, body } => self.scoped(|this| {
                this.cond(cond);
                this.loop_body(expr, label, &body);
            }),
            ExprKind::For { label, pat, iter, body } => {
                self.expr(iter);
                self.scoped(|this| {
                    let bound = this.bindings(pat, false);
                    this.frames.push(Frame::Locals(bound));
                    this.loop_body(expr, label, &body);
                });
            }
            ExprKind::Loop { label, body } => self.loop_body(expr, label, &body),
            ExprKind::Break { label, value } => {
                self.jump(expr, "break", label);
                self.exprs(value.as_slice());
            }
            ExprKind::Continue { label } => self.jump(expr, "continue", label),
            ExprKind::Return(value) => self.exprs(value.as_slice()),
            ExprKind::Closure { moves: _, params, ret, body } => {
                let around = self.closure.replace(expr);
                self.inside(Exit::Barrier { what: "a closure" }, |this| {
                    this.scoped(|this| {
                        this.signature(
                            List::EMPTY,
                            ast.list(params),
                            |_| false,
                            |this| this.exprs(ret.as_slice()),
                        );
                        this.expr(body);
                    });
                });
                self.closure = around;
            }
            ExprKind::FnType { quals: _, params, ret } => self.scoped(|this| this.fn_type(expr, params, ret)),
            ExprKind::StructType { fields } | ExprKind::UnionType { fields } => self.fields(fields),
            ExprKind::EnumType { backing, variants } => {
                self.exprs(backing.as_slice());
                self.variants(variants);
            }
            ExprKind::TypeType { bounds } => self.exprs(ast.list_or_empty(bounds)),
        }
    }

    /// Resolves an expression that is computed on its own at compile time.
    fn comptime(&mut self, expr: ExprId) {
        let what = "a `comptime` expression";
        self.inside(Exit::Barrier { what }, |this| this.expr(expr));
    }

    /// Resolves a field of a struct literal written without its name. A bare
    /// name that is not found may be a `void` variant, which only the type
    /// tells (spec 9.9.2).
    fn positional(&mut self, value: ExprId) {
        match self.ast[value].kind {
            ExprKind::Name(name) if PathRoot::from_text(self.db.text(name.name)).is_none() => {
                if let Some(res) = self.lookup(name.name) {
                    self.out.names.insert(value, res);
                }
            }
            _ => self.expr(value),
        }
    }

    /// Resolves a condition, and puts what it binds in scope.
    fn cond(&mut self, cond: Cond) {
        match cond {
            Cond::Expr(expr) => self.expr(expr),
            Cond::Bind { mutable, pat, value } => {
                self.expr(value);
                let bound = self.bindings(pat, mutable);
                self.frames.push(Frame::Locals(bound));
            }
        }
    }

    fn loop_body(&mut self, expr: ExprId, label: Option<Ident>, body: &Block) {
        let label = label.map(|label| label.name);
        self.inside(Exit::Loop { label, expr }, |this| this.block(body));
    }

    /// Finds the loop that the `break` or `continue` at `expr` refers to:
    /// the innermost, or the innermost named `label`.
    fn jump(&mut self, expr: ExprId, jump: &'static str, label: Option<Ident>) {
        let mut left = None;
        let mut target = None;
        for exit in self.exits.iter().rev() {
            match *exit {
                Exit::Barrier { what } => left = left.or(Some(what)),
                Exit::Loop { label: own, expr } => {
                    if label.is_none_or(|label| own == Some(label.name)) {
                        target = Some(expr);
                        break;
                    }
                }
            }
        }
        let span = label.map_or(self.ast[expr].span, |label| label.span);
        match (target, left, label) {
            (Some(target), None, _) => {
                self.out.jumps.insert(expr, target);
            }
            (Some(_), Some(what), _) => self.error(span, ResolveErrorKind::JumpOutOf { jump, what }),
            (None, _, Some(label)) => {
                let kind = ResolveErrorKind::UnresolvedLabel { name: self.text(label.name) };
                self.error(span, kind);
            }
            (None, _, None) => self.error(span, ResolveErrorKind::JumpOutsideLoop { jump }),
        }
    }

    /// `fn(x: A): R`, whose parameter names only origins in it see.
    fn fn_type(&mut self, expr: ExprId, params: List<FnTypeParam>, ret: Option<ExprId>) {
        let params = self.ast.list(params);
        let mut names: Vec<Option<Symbol>> = Vec::new();
        for param in params {
            let name = param.name.map(|name| name.name);
            if let Some(ident) = param.name
                && names.contains(&name)
            {
                let kind = ResolveErrorKind::DuplicateBinding { name: self.text(ident.name) };
                self.error(ident.span, kind);
            }
            names.push(name);
        }
        self.frames.push(Frame::FnType { ty: expr, names });
        for param in params {
            self.expr(param.ty);
        }
        self.exprs(ret.as_slice());
    }
}

/// The latest binding of `name`, which shadows any before it.
fn find(bound: &[(Symbol, LocalId)], name: Symbol) -> Option<LocalId> {
    bound
        .iter()
        .rev()
        .find(|(bound, _)| *bound == name)
        .map(|&(_, local)| local)
}

fn position<T: PartialEq>(names: &[T], name: T) -> Option<u32> {
    names.iter().position(|other| *other == name).map(|index| index as u32)
}
