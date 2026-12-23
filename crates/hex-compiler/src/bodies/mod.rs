//! Type checking of bodies: of functions, and of the values of constants and
//! statics. The rules are chapters 7 and 9 of the language definition, and
//! sections 8.2, 8.7, 10.14, and 10.21.
//!
//! A body goes through three steps:
//!
//! 1. Its tree is walked once in source order (`exprs`, `calls`, `ops`,
//!    `pats`), which builds the typed tree (`tree`). What is not known yet is
//!    an unknown type (`infer`), and what an unknown must implement is a goal
//!    that waits for it (`goals`). Where a type is expected, a value is
//!    converted to it (`coerce`).
//! 2. What had to wait is done: closures and literals whose types were not
//!    known, the goals left, and the types of numbers that nothing tells
//!    (`finish`).
//! 3. With every type known, the checks that need them all are made: what
//!    each closure captures (`captures`), whether each `match` covers every
//!    value (`matches`), and those of `finish`.
//!
//! # Not here
//!
//! Which values are moved, assigned, borrowed, and discarded where, and what
//! can trap, depends on the order things run in, so it is checked on the
//! lowered form. What runs at compile time waits for the interpreter, and is
//! an error until then (`BodyErrorKind::NotYet`).

mod calls;
mod captures;
mod coerce;
mod errors;
mod exprs;
mod finish;
mod goals;
mod infer;
mod lookup;
mod matches;
mod ops;
mod pats;
#[cfg(test)]
mod tests;
pub mod tree;

use std::rc::Rc;

use hex_syntax::{
    ast::{self, ExprId, FnDecl, ItemKind},
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
};

pub use errors::{BodyErrorKind, BodyWarningKind};

use self::{
    coerce::Join,
    goals::Goal,
    infer::{Inside, Table},
    tree::{Body, Expr, FnRef, Kind, Local, Node},
};
use crate::{
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, DefKind, LocalId, Resolution, ScopeId},
    source::FileId,
    types::{
        check as declarations,
        items::{ConstKind, Notes},
        lower::{Lower, Unwritten},
        traits::Env,
        ty::{Arg, ClosureId, TyId, TyKind},
    },
};

/// What is expected of an expression.
#[derive(Clone, Copy, Debug)]
enum Want {
    Nothing,
    /// The type it may well have, which only helps to infer.
    Hint(TyId),
    /// It is converted to this type.
    To(TyId),
}

impl Want {
    fn ty(self) -> Option<TyId> {
        match self {
            Want::Nothing => None,
            Want::Hint(ty) | Want::To(ty) => Some(ty),
        }
    }

    /// What is expected of the operand of something this is expected of.
    fn hint(self) -> Want {
        self.ty().map_or(Want::Nothing, Want::Hint)
    }
}

/// The function or closure that `return` and `try` leave.
struct Around {
    /// The type it returns; `None` in a deferred statement, which nothing in
    /// it leaves.
    ret: Option<TyId>,
}

/// The loop that a `break` or `continue` goes to.
struct Loop {
    /// The values of its `break`s. `None` for a loop that has no value.
    values: Option<Join>,
}

/// Something checked only once its type is known (spec 7.2.3).
struct Deferred {
    kind: DeferredKind,
    /// What was around it.
    scopes: Vec<ScopeId>,
    in_unsafe: bool,
}

#[derive(Clone, Copy)]
enum DeferredKind {
    /// The closure with this index, whose parameter types are not all known.
    Closure { index: u32 },
    /// A literal, whose expression is this node.
    Literal { expr: ExprId, node: Node },
}

struct Checker<'a> {
    db: &'a mut Db,
    def: DefId,
    env: Env,
    /// The module the body is in, for what it can see.
    module: DefId,
    file: FileId,
    parsed: Rc<ParsedFile>,
    res: Rc<Resolution>,
    /// The body as built so far.
    body: Body,
    table: Table,
    inside: Inside,
    goals: Vec<Goal>,
    /// The goals about each unknown type, which are tried once it is found.
    parked: HashMap<u32, Vec<Goal>>,
    /// How much was found when goals were last put back from `parked`.
    woken: usize,
    /// Whether what is found is to be forgotten (`Checker::probe`).
    probing: bool,
    /// How many goals led to the one being tried.
    depth: u32,
    deferred: Vec<Deferred>,
    /// Innermost last.
    around: Vec<Around>,
    loops: HashMap<ExprId, Loop>,
    /// The closure around each closure, if there is one.
    closure_around: HashMap<ExprId, Option<ExprId>>,
    /// The closure whose body is being checked.
    in_closure: Option<ExprId>,
    /// The locals that the pattern being checked binds so far.
    bound: Vec<LocalId>,
    /// The scopes that name the traits in scope, innermost last.
    scopes: Vec<ScopeId>,
    in_unsafe: bool,
    /// In a `comptime` expression, whose value may be a type.
    in_comptime: bool,
    /// Whether the last lookup found something it cannot see.
    hidden: bool,
    /// The calls of `deref` and `index` made for a place that is dereferenced
    /// or indexed, which are changed when the place is borrowed `&mut`.
    overloaded: HashSet<Node>,
    /// An operand of `&` that is known not to be a type.
    is_value: Option<ExprId>,
    /// The place in the source that is being worked on.
    at: Span,
    after: After,
}

/// What is checked once every type is known.
#[derive(Default)]
struct After {
    /// Each literal number, with its value as written.
    numbers: Vec<(Node, Number)>,
    /// The operand's node is in the cast.
    casts: Vec<Node>,
    /// Places that are changed or borrowed `&mut`; the flag is set for an
    /// assignment, which may be the first.
    changed: Vec<(Node, bool)>,
    /// Places of which a pattern binds `&mut`s to parts behind a `&mut` in
    /// them.
    taken_apart: Vec<Node>,
    /// Reads of raw unions outside `unsafe`.
    raw_reads: Vec<Node>,
    /// Closures used as function values.
    fn_values: Vec<(ClosureId, Span)>,
    /// Calls of `@bitcast` outside `unsafe`.
    bitcasts: Vec<Node>,
    /// The places of the closures that are called.
    closure_calls: Vec<Node>,
    /// What a `where` asks of these arguments, as it is written.
    preds: Vec<(List<Arg>, String, Span)>,
    /// Patterns that must match every value.
    irrefutable: Vec<tree::PatNode>,
    /// Patterns that are a whole condition, with the value each matches.
    conditions: Vec<(tree::PatNode, Node)>,
    /// `match`es, which must be exhaustive.
    matches: Vec<Node>,
    /// The amounts of `<<|`, which are unsigned.
    amounts: Vec<Node>,
    /// The operands of `-`, which are signed.
    negated: Vec<Node>,
}

#[derive(Clone, Copy)]
enum Number {
    Int(i128),
    Float(f64),
}

/// Whether `def` has a body to check. One that exists only at compile time
/// waits until it can run.
fn has_body(db: &mut Db, def: DefId) -> bool {
    // A derive block's bodies are checked for each type that derives it, which
    // takes the interpreter.
    let parent = db.def(def).parent;
    if parent.is_some_and(|parent| db.def(parent).kind == DefKind::Derive) {
        return false;
    }
    match db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => decl.body.is_some() && !is_comptime_only(db, def),
        Some((_, ItemKind::Const(decl))) => decl.value.is_some(),
        Some((_, ItemKind::Static(_))) => true,
        _ => false,
    }
}

/// Whether `def` is a function that runs only at compile time: one with a
/// parameter or a result of a type of types (spec 5.6.5).
fn is_comptime_only(db: &mut Db, def: DefId) -> bool {
    let signature = db.signature(def);
    let mut tys = signature.params.iter().chain([&signature.ret]);
    tys.any(|&ty| matches!(db.types.kind(ty), TyKind::Type(_) | TyKind::Module))
}

/// Stands in for a body that depends on itself.
pub(crate) fn failed(db: &mut Db, reported: Reported) -> Body {
    let mut body = empty(db, DefId::new(0));
    body.ret = db.types.error(reported);
    body
}

fn empty(db: &mut Db, def: DefId) -> Body {
    Body {
        def,
        params: Vec::new(),
        ret: db.types.intern(TyKind::Void),
        locals: Vec::new(),
        exprs: Vec::new(),
        pats: Vec::new(),
        root: None,
        closures: Vec::new(),
        opaques: Vec::new(),
        diagnostics: Vec::new(),
    }
}

pub(crate) fn body(db: &mut Db, def: DefId) -> Body {
    let data = *db.def(def);
    let mut empty = empty(db, def);
    if !has_body(db, def) {
        return empty;
    }
    let parsed = db.file_ast(data.file);
    let res = db.resolution(def);
    let unknown = empty.ret;
    empty.locals = res
        .locals
        .iter()
        .map(|local| Local {
            name: local.name,
            ty: unknown,
            declared: None,
            mutable: local.mutable,
            late: false,
        })
        .collect();
    let mut checker = Checker {
        db,
        def,
        env: Some(def),
        module: data.module,
        file: data.file,
        parsed,
        res,
        body: empty,
        table: Table::default(),
        inside: Inside::default(),
        goals: Vec::new(),
        parked: HashMap::default(),
        woken: 0,
        probing: false,
        depth: 0,
        deferred: Vec::new(),
        around: Vec::new(),
        loops: HashMap::default(),
        closure_around: HashMap::default(),
        in_closure: None,
        bound: Vec::new(),
        scopes: Vec::new(),
        in_unsafe: false,
        in_comptime: false,
        hidden: false,
        is_value: None,
        overloaded: HashSet::default(),
        at: Span::default(),
        after: After::default(),
    };
    let around = checker.db.solver.enter_body(Some(def));
    for index in 0..checker.body.locals.len() {
        checker.body.locals[index].ty = checker.fresh();
    }
    match checker.db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => checker.function(&decl),
        Some((_, ItemKind::Const(decl))) => checker.constant(decl.value),
        Some((_, ItemKind::Static(decl))) => checker.constant(Some(decl.value)),
        _ => {}
    }
    checker.finish();
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    body
}

impl Checker<'_> {
    fn function(&mut self, decl: &FnDecl) {
        let signature = self.db.signature(self.def);
        let parsed = self.parsed.clone();
        let patterns: Vec<_> = decl.runtime_params(&parsed.ast).map(|param| param.pat).collect();
        for (pat, &declared) in patterns.into_iter().zip(&signature.params) {
            let ty = self.db.types.erase(declared);
            let pat = self.pattern(pat, ty);
            if let tree::PatKind::Bind { local, .. } = self.body[pat].kind {
                self.body.locals[local.index()].declared = Some(declared);
            }
            self.after.irrefutable.push(pat);
            self.body.params.push((pat, declared));
        }
        self.body.ret = signature.ret;
        // In its own body, each `some(...)` is the type the body chooses.
        for &bounds in &signature.opaques {
            let ty = self.fresh();
            self.body.opaques.push(ty);
            let subst = crate::types::subst::Subst::default();
            self.bounds(ty, bounds, &subst, decl.name.span);
        }
        let ret = self.db.types.erase(signature.ret);
        let ret = self.open_opaques(ret);
        self.around.push(Around { ret: Some(ret) });
        if let Some(block) = &decl.body {
            let span = block.span;
            let root = self.block(block, false, Want::To(ret));
            self.body.root = Some(self.coerce_at(root, ret, end_of(span)));
        }
        self.around.pop();
    }

    /// The value of a constant or a static.
    fn constant(&mut self, value: Option<ExprId>) {
        let Some(value) = value else { return };
        let kind = self.db.const_item(self.def).kind;
        let want = match kind {
            ConstKind::Type { .. } => return,
            ConstKind::Failed(reported) => {
                self.body.ret = self.db.types.error(reported);
                return;
            }
            // Its value was worked out with its type.
            ConstKind::Value { ty, value: Some(_) } => {
                self.body.ret = ty;
                return;
            }
            ConstKind::Value { ty, .. } => {
                self.body.ret = ty;
                Want::To(self.db.types.erase(ty))
            }
            ConstKind::Inferred => Want::Nothing,
        };
        let root = self.expr(value, want);
        if matches!(kind, ConstKind::Inferred) {
            self.body.ret = self.body[root].ty;
        }
        self.body.root = Some(root);
    }

    // ---------------------------------------------------------------------
    // Shared by every part

    fn error(&mut self, span: Span, kind: BodyErrorKind) -> Reported {
        let diagnostic = Diagnostic::body(self.file, span, kind);
        Reported::report(&mut self.body.diagnostics, diagnostic)
    }

    /// Reports `kind` at `span`, and gives the error type.
    fn error_ty(&mut self, span: Span, kind: BodyErrorKind) -> TyId {
        let reported = self.error(span, kind);
        self.db.types.error(reported)
    }

    /// Reports `kind` at `span`, and gives a node that stands in.
    fn fail(&mut self, span: Span, kind: BodyErrorKind) -> Node {
        let ty = self.error_ty(span, kind);
        self.node(Kind::Error, ty, span)
    }

    /// A node for something that an earlier stage reported.
    fn failed_earlier(&mut self, expr: ExprId) -> Node {
        let span = self.span(expr);
        let reported = Reported::earlier(&self.res.diagnostics)
            .or_else(|| Reported::earlier(&self.parsed.diagnostics))
            .or_else(|| Reported::earlier(&self.body.diagnostics));
        match reported {
            Some(reported) => {
                let ty = self.db.types.error(reported);
                self.node(Kind::Error, ty, span)
            }
            None => {
                let what = self.source(span);
                self.fail(span, BodyErrorKind::NotAValue { name: what })
            }
        }
    }

    fn node(&mut self, kind: Kind, ty: TyId, span: Span) -> Node {
        self.body.exprs.push(Expr { kind, ty, span });
        Node(self.body.exprs.len() as u32 - 1)
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    fn void(&mut self) -> TyId {
        self.intern(TyKind::Void)
    }

    fn bool(&mut self) -> TyId {
        self.intern(TyKind::Bool)
    }

    fn usize(&mut self) -> TyId {
        self.intern(TyKind::Size { signed: false })
    }

    fn never(&mut self) -> TyId {
        self.intern(TyKind::Never)
    }

    /// `&to` or `&mut to`.
    fn reference(&mut self, mutable: bool, to: TyId) -> TyId {
        let origin = self.db.types.erased;
        self.intern(TyKind::Ref { mutable, origin, to })
    }

    fn span(&self, expr: ExprId) -> Span {
        self.parsed.ast[expr].span
    }

    fn source(&self, span: Span) -> String {
        self.db.sources.get(self.file).text[span.range()].to_string()
    }

    /// The kind of the type of `node`, as far as it is known.
    fn kind_of(&self, node: Node) -> TyKind {
        self.kind(self.body[node].ty)
    }

    fn is_error(&self, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Error(_))
    }

    /// Runs `f` with what reads types as they are written, and keeps the
    /// errors it finds.
    fn lower<T>(&mut self, f: impl FnOnce(&mut Lower) -> T) -> T {
        let mut lower = Lower::new(self.db, self.def, Unwritten::Erased);
        let result = f(&mut lower);
        let notes = std::mem::take(&mut lower.notes);
        self.keep(notes);
        result
    }

    fn keep(&mut self, notes: Notes) {
        let errors = declarations::written(self.db, self.def, &notes);
        self.body.diagnostics.extend(errors);
    }

    /// The type that `expr` writes, with its origins erased, and as written.
    fn written_ty(&mut self, expr: ExprId) -> (TyId, TyId) {
        let ty = self.lower(|lower| lower.value_ty(expr));
        (self.db.types.erase(ty), ty)
    }

    /// The trait `name` of `core`.
    fn core_trait(&mut self, name: &str) -> Result<DefId, Reported> {
        match self.db.core_def(name) {
            Some(def) if self.db.def(def).kind == DefKind::Trait => Ok(def),
            _ => Err(self.error(self.at, BodyErrorKind::MissingCore { name: name.to_string() })),
        }
    }

    /// The method `name` of the core trait `trait_def`, implemented by `ty`
    /// with the arguments `args`.
    fn trait_method(&mut self, trait_def: DefId, name: &str, ty: TyId, args: List<Arg>) -> Result<FnRef, Reported> {
        let symbol = self.db.interner.intern(name);
        let Some(def) = self.db.member(trait_def, symbol, DefKind::Fn) else {
            let name = format!("{}::{name}", self.db.name_of(trait_def));
            return Err(self.error(self.at, BodyErrorKind::MissingCore { name }));
        };
        let mut all = vec![Arg::Ty(ty)];
        all.extend_from_slice(self.db.types.list(args));
        Ok(FnRef { def, args: self.db.types.list_of(&all) })
    }
}

/// The last character of `span`, where a value that a block lacks would be.
fn end_of(span: Span) -> Span {
    Span::new(span.end.saturating_sub(1).max(span.start), span.end)
}

/// The name an expression is, when it is one alone.
fn bare_name(ast: &ast::Ast, expr: ExprId) -> Option<ast::Ident> {
    match ast[expr].kind {
        ast::ExprKind::Name(name) => Some(name),
        _ => None,
    }
}
