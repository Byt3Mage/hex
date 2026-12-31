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
    ResolveErrorKind, ScopeId, Vis, asm_bindings, error, for_each_asm_operand,
};
use crate::{db::Db, diagnostics::DiagnosticKind, macros::Marked};

pub(crate) fn resolution(db: &mut Db, def: DefId) -> Resolution {
    let data = *db.def(def);
    let items = db.package_items(data.package);
    let Some(item) = data.item else {
        return Resolution::default();
    };
    let parsed = db.file_ast(data.file);
    let mut resolver = Resolver {
        db,
        ast: &parsed.ast,
        def,
        data,
        items,
        frames: Vec::new(),
        exits: Vec::new(),
        closure: None,
        in_asm: false,
        in_params: false,
        out: Resolution::default(),
    };
    resolver.item(item);
    let mut out = resolver.out;
    for error in &mut out.diagnostics {
        let DiagnosticKind::Resolve(kind) = &mut error.kind else { continue };
        let name = match &*kind {
            ResolveErrorKind::UnresolvedName { name } => name.clone(),
            ResolveErrorKind::SelfOutsideType => "Self".to_string(),
            _ => continue,
        };
        if is_from_around(db, data, &name) {
            *kind = ResolveErrorKind::FromFunctionAround { name };
        }
    }
    out
}

/// Whether a function around the item `data` has something named `name`, which the item
/// does not see (spec 4.4.4).
fn is_from_around(db: &mut Db, data: Def, name: &str) -> bool {
    let mut around = data.parent;
    let mut is_in_function = false;
    while let Some(def) = around {
        let own = *db.def(def);
        around = own.parent;
        let Some(item) = own.item else { continue };
        let parsed = db.file_ast(own.file);
        let ast = &parsed.ast;
        let mut names: Vec<Ident> = Vec::new();
        match &ast[item].kind {
            ItemKind::Fn(decl) => {
                is_in_function = true;
                names.extend(ast.list(decl.generics).iter().map(|param| param.name));
                let known = decl
                    .comptime_params(ast)
                    .filter_map(|(_, param)| match ast[param.pat].kind {
                        PatKind::Bind { name, .. } => Some(name),
                        _ => None,
                    });
                names.extend(known);
                names.extend(db.resolution(def).locals.iter().map(|local| local.name));
            }
            ItemKind::Impl(decl) if is_in_function => {
                names.extend(ast.list(decl.generics).iter().map(|param| param.name));
            }
            ItemKind::Trait(decl) if is_in_function => {
                names.extend(ast.list(decl.params).iter().map(|param| param.name));
            }
            _ => {}
        }
        let has_self = is_in_function && matches!(ast[item].kind, ItemKind::Impl(_) | ItemKind::Trait(_));
        if (has_self && (name == "Self")) || names.iter().any(|own| db.text(own.name) == name) {
            return true;
        }
    }
    false
}

/// The names one construct puts in scope.
enum Frame {
    /// The bindings made so far in a block, a pattern, or a parameter list.
    Locals(Vec<(Marked, LocalId)>),
    /// The items of a block.
    Items(ScopeId),
    /// The parameters of `owner` known at compile time, by index.
    Generics { owner: DefId, names: Vec<Marked> },
    /// `Self`.
    SelfType(DefId),
    /// The run-time parameters declared by a plain name, in the signature
    /// they belong to. Only origins see them: a type sees the ones before
    /// it, which are in a `Locals` frame.
    Signature(Vec<(Marked, LocalId)>),
    /// The parameters of the function type `ty`, which only origins see.
    FnType { ty: ExprId, names: Vec<Option<Marked>> },
}

/// What a `break` or `continue` may go to or must not leave.
#[derive(Clone, Copy)]
enum Exit {
    Loop {
        label: Option<Marked>,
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
    frames: Vec<Frame>,
    /// The loops and barriers around the code, innermost last.
    exits: Vec<Exit>,
    /// The innermost closure around the code.
    closure: Option<ExprId>,
    /// Whether a name that is not found is left for the assembly checker.
    in_asm: bool,
    /// In the pattern of a parameter.
    in_params: bool,
    out: Resolution,
}

impl<'a> Resolver<'a> {
    fn error(&mut self, span: Span, kind: ResolveErrorKind) {
        self.out.diagnostics.push(error(self.data.file, span, kind));
    }

    /// `name`, with whose code it is in.
    fn marked(&self, name: Ident) -> Marked {
        self.db.marked(self.data.file, name)
    }

    fn is_visible(&self, vis: Vis, span: Span) -> bool {
        self.db.visible_at(vis, self.data.file, span.start, self.data.module)
    }

    /// The module that the code at `span` is written in.
    fn viewer(&self, span: Span) -> DefId {
        self.db.viewer(self.data.file, span.start, self.data.module)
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

    fn lookup(&self, name: Marked) -> Option<Res> {
        let framed = self.frames.iter().rev().find_map(|frame| match frame {
            Frame::Locals(locals) => self.find(locals, name).map(Res::Local),
            Frame::Items(scope) => {
                let binding = self.db.scope(*scope).names.get(&name.name)?;
                self.db
                    .sees_item(name.mark, binding.mark)
                    .then_some(Res::Def(binding.def))
            }
            Frame::Generics { owner, names } => self
                .position(names, name)
                .map(|index| Res::Generic { owner: *owner, index }),
            Frame::SelfType(_) | Frame::Signature(_) | Frame::FnType { .. } => None,
        });
        framed.or_else(|| self.lookup_outside(name))
    }

    /// Looks `name` up around the definition.
    fn lookup_outside(&self, name: Marked) -> Option<Res> {
        self.db
            .outside(name, self.data.scope, self.data.module)
            .map(Res::Def)
            .or_else(|| Builtin::from_name(self.db.text(name.name)).map(Res::Builtin))
    }

    /// The innermost of `bound` that `name` is.
    fn find(&self, bound: &[(Marked, LocalId)], name: Marked) -> Option<LocalId> {
        let is_it = |own: Marked| (own.name == name.name) && self.db.sees(name.mark, own.mark);
        bound.iter().rev().find(|(own, _)| is_it(*own)).map(|&(_, local)| local)
    }

    /// Which of `names` the name `name` is.
    fn position(&self, names: &[Marked], name: Marked) -> Option<u32> {
        let is_it = |own: &Marked| (own.name == name.name) && self.db.sees(name.mark, own.mark);
        names.iter().position(is_it).map(|index| index as u32)
    }

    /// The definition of kind `kind` that `name` refers to, if it does.
    fn lookup_def(&self, name: Marked, kind: DefKind) -> Option<DefId> {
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
                self.exprs(ast.list(decl.blocks));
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
                self.expr(decl.ty);
                self.exprs(decl.value.as_slice());
            }
            ItemKind::Comptime(own) => self.expr(own.block),
            ItemKind::Mod(_) | ItemKind::ForeignType(_) | ItemKind::Foreign(_) => self.attrs(item),
            ItemKind::Use(_) | ItemKind::Macro(_) => {}
        }
    }

    /// Puts in scope what a member sees of the trait or impl `parent`: its
    /// parameters and `Self`. An item in a function sees nothing of it.
    fn member_of(&mut self, parent: DefId) {
        let ast = self.ast;
        let around = self.db.def(parent);
        // A call of a macro is in a file of its own, in some module.
        if around.kind == DefKind::Module {
            return;
        }
        let Some(item) = around.item else { return };
        let params = match &ast[item].kind {
            ItemKind::Trait(decl) => decl.params,
            ItemKind::Impl(decl) => decl.generics,
            _ => return,
        };
        let names = ast.list(params).iter().map(|param| self.marked(param.name)).collect();
        self.frames.push(Frame::Generics { owner: parent, names });
        self.frames.push(Frame::SelfType(parent));
    }

    /// The attributes of `item`, which may name its parameters.
    fn attrs(&mut self, item: &Item) {
        let ast = self.ast;
        for attr in ast.list(item.attrs) {
            for arg in ast.list(attr.args) {
                if let AttrArg::Name { arg: Some(arg), .. } | AttrArg::Path(arg) = arg {
                    self.expr(*arg);
                }
            }
        }
        self.exprs(ast.list(item.user_attrs));
    }

    /// Puts the parameters `names` of `owner` in scope, by index. One
    /// declared twice is reported, and the first keeps the name.
    fn push_generics(&mut self, owner: DefId, names: impl Iterator<Item = Ident>) {
        let mut known: Vec<Marked> = Vec::new();
        for name in names {
            let own = self.marked(name);
            let text = self.text(name.name);
            if text == "'static" {
                self.error(name.span, ResolveErrorKind::StaticOriginDeclared);
            } else if known.contains(&own) {
                self.error(name.span, ResolveErrorKind::DuplicateBinding { name: text });
            }
            known.push(own);
        }
        self.frames.push(Frame::Generics { owner, names: known });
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
                    self.origin(origin);
                    self.origin(bound);
                }
            }
        }
    }

    fn fields(&mut self, fields: List<FieldDecl>) {
        for field in self.ast.list(fields) {
            self.exprs(self.ast.list(field.user_attrs));
            self.exprs(field.ty.as_slice());
            self.exprs(field.value.as_slice());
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
        self.in_params = true;
        for param in params {
            if !skip(param) {
                self.pattern(param.pat, false, &mut bound, None);
            }
            ends.push(bound.len());
        }
        self.in_params = false;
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
    /// its other parameters (spec 4.4.4), or with that of an origin
    /// parameter, which `'` and the name would both name (spec 10.8.2).
    fn report_shared_names(&mut self, bound: &[(Marked, LocalId)]) {
        if self.closure.is_some() {
            return;
        }
        let own = self.frames.iter().find_map(|frame| match frame {
            Frame::Generics { owner, names } if *owner == self.def => Some(names),
            _ => None,
        });
        let Some(own) = own else { return };
        let mut errors = Vec::new();
        for &(name, local) in bound {
            let text = self.text(name.name);
            let span = self.out.locals[local.index()].name.span;
            if own.contains(&name) {
                errors.push((span, ResolveErrorKind::DuplicateBinding { name: text }));
            } else if own
                .iter()
                .any(|&own| (own.mark == name.mark) && (self.db.text(own.name).strip_prefix('\'') == Some(&text)))
            {
                errors.push((span, ResolveErrorKind::SharedOriginName { name: text }));
            }
        }
        for (span, kind) in errors {
            self.error(span, kind);
        }
    }

    // ---------------------------------------------------------------------
    // Origins

    /// `'x` is the origin parameter `'x`, or the origin of the parameter `x`,
    /// whichever is innermost (spec 10.8.2).
    fn origin(&mut self, origin: Origin) {
        let written = self.marked(origin.name);
        let db = self.db;
        let text = db.text(written.name);
        let bare = text.trim_start_matches('\'');
        // `None` when nothing in the program has the name.
        let name = db.interner.get(bare).map(|name| Marked { name, ..written });
        let found = self.frames.iter().rev().find_map(|frame| match frame {
            Frame::Generics { owner, names } => self
                .position(names, written)
                .map(|index| OriginRes::Generic { owner: *owner, index }),
            Frame::Signature(params) => self.find(params, name?).map(OriginRes::Param),
            Frame::Locals(locals) => {
                let name = name?;
                let is_param = |&&(own, id): &&(Marked, LocalId)| {
                    (own.name == name.name) && self.db.sees(name.mark, own.mark) && self.out.locals[id.index()].is_param
                };
                locals.iter().rev().find(is_param).map(|&(_, id)| OriginRes::Param(id))
            }
            Frame::FnType { ty, names } => {
                let name = name?;
                let is_it = |own: &Option<Marked>| {
                    own.is_some_and(|own| (own.name == name.name) && self.db.sees(name.mark, own.mark))
                };
                let index = names.iter().position(is_it)? as u32;
                Some(OriginRes::FnTypeParam { ty: *ty, index })
            }
            Frame::Items(_) | Frame::SelfType(_) => None,
        });
        let kind = match found {
            _ if text == "'static" => {
                self.out.origins.insert(origin.name.span.start, OriginRes::Static);
                return;
            }
            Some(res) => {
                self.out.origins.insert(origin.name.span.start, res);
                return;
            }
            None if name.is_some_and(|name| self.lookup(name).is_some()) => {
                ResolveErrorKind::OriginNotParam { name: bare.to_string() }
            }
            None => ResolveErrorKind::UnresolvedOrigin { name: text.to_string() },
        };
        self.error(origin.name.span, kind);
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
            StmtKind::Comptime { pat, ty, value } => {
                self.exprs(ty.as_slice());
                self.inside(Exit::Barrier { what: "a `comptime` declaration" }, |this| {
                    this.expr(value)
                });
                let bound = self.bindings(pat, false);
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
                for value in asm_bindings(self.ast, &asm) {
                    self.expr(value);
                }
                for_each_asm_operand(self.ast, &asm, |expr| self.asm_operand(expr));
            }
        }
    }

    /// The names in an operand of an assembly block, or in what one adds up. One that stands
    /// for nothing may be a register, a label, or a word of the assembler.
    fn asm_operand(&mut self, expr: ExprId) {
        match self.ast[expr].kind {
            ExprKind::Name(_) => {
                self.in_asm = true;
                self.expr(expr);
                self.in_asm = false;
            }
            ExprKind::Paren(inner) => self.asm_operand(inner),
            ExprKind::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul, lhs, rhs } => {
                self.asm_operand(lhs);
                self.asm_operand(rhs);
            }
            ExprKind::Field { base, .. } => self.asm_operand(base),
            ExprKind::Index { base, index } if matches!(self.ast[base].kind, ExprKind::Field { .. }) => {
                self.asm_operand(base);
                self.expr(index);
            }
            ExprKind::Call { callee, inferred: None, args } if matches!(self.ast[callee].kind, ExprKind::Name(_)) => {
                self.asm_operand(callee);
                self.ast.list(args).iter().for_each(|&arg| self.expr(arg));
            }
            _ => self.expr(expr),
        }
    }

    /// Puts more bindings in scope beside those of the innermost frame.
    fn add_locals(&mut self, bound: &[(Marked, LocalId)]) {
        match self.frames.last_mut() {
            Some(Frame::Locals(locals)) => locals.extend_from_slice(bound),
            _ => self.frames.push(Frame::Locals(bound.to_vec())),
        }
    }

    /// Resolves a whole pattern, and gives the bindings it makes without
    /// putting them in scope. With `mutable`, a `mut` is before it.
    fn bindings(&mut self, pat: PatId, mutable: bool) -> Vec<(Marked, LocalId)> {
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
        bound: &mut Vec<(Marked, LocalId)>,
        shared: Option<&HashMap<Marked, LocalId>>,
    ) {
        let ast = self.ast;
        stack::deep(|| match ast[pat].kind {
            // A call that is not run yet is reported as one.
            PatKind::Macro(call) => self.expr(call),
            PatKind::Wild | PatKind::Lit(_) | PatKind::Variant(_) | PatKind::Error => {}
            PatKind::Bind { name, mutable: own } => {
                let mutable = mutable || own;
                match self.lookup(self.marked(name)) {
                    Some(res) if !mutable && self.is_known(res) => {
                        self.out.pats.insert(pat, PatRes::Named(res));
                    }
                    _ => self.binding(pat, name, mutable, bound, shared),
                }
            }
            PatKind::Comptime(name) => self.binding(pat, name, false, bound, shared),
            PatKind::Rest { name, mutable: own } => {
                if let Some(name) = name {
                    self.binding(pat, name, mutable || own, bound, shared);
                }
            }
            PatKind::Path(path) => self.expr(path),
            PatKind::Range { start, end, .. } => start.into_iter().chain(end).for_each(|bound| self.expr(bound)),
            PatKind::Struct { ty, fields, .. } => {
                self.exprs(ty.as_slice());
                for field in ast.list(fields) {
                    let pat = match *field {
                        FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => pat,
                        FieldPat::Comptime { tag, pat } => {
                            self.pattern(tag, mutable, bound, shared);
                            pat
                        }
                    };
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

    /// Whether `res` is a value or a type that is known at compile time, for which its
    /// name stands in a pattern too.
    fn is_known(&self, res: Res) -> bool {
        match res {
            Res::Def(def) => matches!(
                self.db.def(def).kind,
                DefKind::Const | DefKind::Struct | DefKind::Union | DefKind::ForeignType
            ),
            // The parameters of one function are of one scope, so a name that two of them
            // have is bound twice (spec 4.4.4).
            Res::Generic { owner, .. } => !self.in_params || (owner != self.def),
            Res::Builtin(_) => true,
            Res::Local(_) | Res::SelfType(_) => false,
        }
    }

    fn or_pattern(
        &mut self,
        alternatives: &[PatId],
        mutable: bool,
        bound: &mut Vec<(Marked, LocalId)>,
        shared: Option<&HashMap<Marked, LocalId>>,
    ) {
        let Some((&first, others)) = alternatives.split_first() else { return };
        let start = bound.len();
        self.pattern(first, mutable, bound, shared);
        let made: Vec<(Marked, LocalId)> = bound[start..].to_vec();
        let first_made: HashMap<Marked, LocalId> = made.iter().copied().collect();
        for &other in others {
            let mut again = Vec::new();
            self.pattern(other, mutable, &mut again, Some(&first_made));
            for &(name, _) in &made {
                if exact(&again, name).is_none() {
                    let kind = ResolveErrorKind::OrPatternMismatch { name: self.text(name.name) };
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
        bound: &mut Vec<(Marked, LocalId)>,
        shared: Option<&HashMap<Marked, LocalId>>,
    ) {
        let own = self.marked(name);
        if exact(bound, own).is_some() {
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
            Some(shared) => match shared.get(&own) {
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
        bound.push((own, local));
    }

    // ---------------------------------------------------------------------
    // Paths

    /// Resolves a name or path, and gives what the whole of it names. It is
    /// `None` when that depends on types, or was reported.
    fn path(&mut self, expr: ExprId) -> Option<Res> {
        let ast = self.ast;
        let res = stack::deep(|| match ast[expr].kind {
            ExprKind::Name(name) => match PathRoot::from_text(self.db.text(name.name)) {
                Some(PathRoot::Package) => {
                    let from = self.db.def(self.viewer(name.span)).package;
                    Some(Res::Def(self.db.items_root(from).unwrap_or(self.items.root)))
                }
                Some(PathRoot::Super) => self.parent_of(self.viewer(name.span), name),
                None => {
                    let res = self.lookup(self.marked(name));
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
        if let Res::Def(def) = res
            && self.db.is_generated(def)
        {
            let name = self.db.def(def).name.map_or(String::new(), |name| self.text(name.name));
            self.error(ast[expr].span, ResolveErrorKind::Generated { name });
            return None;
        }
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
            Some(binding) if self.is_visible(binding.vis, name.span) => {
                return Some(Res::Def(binding.def));
            }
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

    /// Reports a call of the macro `name` in code that is checked as if there was none.
    fn not_run(&mut self, name: Ident) {
        let text = self.text(name.name);
        let kind = match self.db.is_version(self.data.package) {
            true => ResolveErrorKind::NotRun { name: text },
            false => ResolveErrorKind::UnresolvedMacro { name: text },
        };
        self.error(name.span, kind);
    }

    fn expr_kind(&mut self, expr: ExprId) {
        let ast = self.ast;
        match ast[expr].kind {
            ExprKind::Lit(_) | ExprKind::Suffixed { .. } | ExprKind::Variant(_) | ExprKind::Error => {}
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
                    None => self.not_run(name),
                }
                self.exprs(ast.list(args));
            }
            ExprKind::Macro { path, .. } => {
                if let Some(&name) = ast.list(path).last() {
                    self.not_run(name);
                }
            }
            ExprKind::Field { base, .. }
            | ExprKind::OptField { base, .. }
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
                    && let Some(def) = self.lookup_def(self.marked(name), DefKind::Fn)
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
            ExprKind::ArrayType { elem, len } | ExprKind::ArrayRepeat { elem, len } => {
                self.expr(elem);
                self.comptime(len);
            }
            ExprKind::Index { base: lhs, index: rhs }
            | ExprKind::Binary { lhs, rhs, .. }
            | ExprKind::Result { ok: lhs, error: rhs }
            | ExprKind::Cast { expr: lhs, ty: rhs }
            | ExprKind::Assign { lhs, rhs }
            | ExprKind::CompoundAssign { lhs, rhs, .. } => self.exprs(&[lhs, rhs]),
            ExprKind::Is { lhs, set } => {
                self.expr(lhs);
                for part in ast.list(set) {
                    part.exprs().for_each(|expr| self.expr(expr));
                }
            }
            ExprKind::Range { start, end, .. } => {
                self.exprs(start.as_slice());
                self.exprs(end.as_slice());
            }
            ExprKind::StructLit { ty, fields } => {
                self.exprs(ty.as_slice());
                for field in ast.list(fields) {
                    match *field {
                        FieldInit::Named { value, .. } | FieldInit::Positional(value) => self.expr(value),
                        FieldInit::Default(_) => {}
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
            ExprKind::FnType { params, ret, .. } => self.scoped(|this| this.fn_type(expr, params, ret)),
            ExprKind::StructType { fields } | ExprKind::UnionType { fields } => self.fields(fields),
            ExprKind::TypeType { bounds } => self.exprs(ast.list_or_empty(bounds)),
        }
    }

    /// Resolves an expression that is computed on its own at compile time.
    fn comptime(&mut self, expr: ExprId) {
        let what = "a `comptime` expression";
        self.inside(Exit::Barrier { what }, |this| this.expr(expr));
    }

    /// Resolves a condition, and puts what it binds in scope: each part sees
    /// the bindings of those before it.
    fn cond(&mut self, cond: List<Cond>) {
        for &part in self.ast.list(cond) {
            match part {
                Cond::Expr(expr) => self.expr(expr),
                Cond::Bind { mutable, pat, value } => {
                    self.expr(value);
                    let bound = self.bindings(pat, mutable);
                    self.frames.push(Frame::Locals(bound));
                }
            }
        }
    }

    fn loop_body(&mut self, expr: ExprId, label: Option<Ident>, body: &Block) {
        let label = label.map(|label| self.marked(label));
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
                    let is_it = |label: Ident| own == Some(self.marked(label));
                    if label.is_none_or(is_it) {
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
        let mut names: Vec<Option<Marked>> = Vec::new();
        for param in params {
            let name = param.name.map(|name| self.marked(name));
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
/// The one of `bound` that is declared as `name`, by the same code.
fn exact(bound: &[(Marked, LocalId)], name: Marked) -> Option<LocalId> {
    bound.iter().find(|(own, _)| *own == name).map(|&(_, local)| local)
}
