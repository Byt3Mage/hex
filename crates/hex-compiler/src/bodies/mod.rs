//! Type checking of bodies: of functions, and of the values of constants and
//! statics. The rules are chapters 7 and 9 of the language definition, and
//! sections 8.2, 8.7, 10.14, and 10.21.
//!
//! A body goes through three steps:
//!
//! 1. Its tree is walked once in source order (`exprs`, `calls`, `builtins`,
//!    `ops`, `outcomes`, `pats`), which builds the typed tree (`tree`). What a
//!    name is, is in `lookup`, and how one place is reached from another in
//!    `places`. What is not known yet is an unknown type (`infer`), and what
//!    an unknown must implement is a goal that waits for it (`goals`). Where a
//!    type is expected, a value is converted to it (`coerce`).
//! 2. What had to wait is done: closures and literals whose types were not
//!    known, the goals left, and the types of numbers that nothing tells
//!    (`finish`).
//! 3. With every type known, the checks that need them all are made: what
//!    each closure captures (`captures`), whether each `match` covers every
//!    value (`matches`), and those of `finish`.
//!
//! A value that is needed while a body is checked, as the condition of a `comptime
//! if` is, goes through all of this by itself, and is then lowered and run
//! (`comptime`). A body in which such a value depends on the parameters is checked
//! again for each set of arguments (`instance`).
//!
//! # Not here
//!
//! Which places are assigned, moved, borrowed, and dropped where, the fields
//! that a field list leaves out among them (spec 10.12.4), depends on the order
//! things run in, so it is checked on the lowered form.

mod builtins;
mod calls;
mod captures;
mod coerce;
mod comptime;
mod errors;
mod exprs;
mod finish;
mod goals;
mod infer;
mod instance;
mod lookup;
mod matches;
mod ops;
pub(crate) mod outcomes;
mod pats;
mod places;
#[cfg(test)]
pub(crate) mod tests;
pub mod tree;

use std::rc::Rc;

use hex_syntax::{
    ast::{self, ExprId, ExprKind, FnDecl, ItemKind, StmtId, StmtKind},
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
};

pub(crate) use comptime::{branch_of, taken};
pub use errors::{BodyErrorKind, BodyWarningKind};

use self::{
    coerce::Join,
    goals::Goal,
    infer::{Inside, Table},
    outcomes::Outcomes,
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
    outcomes: Outcomes,
    /// The body as built so far.
    body: Body,
    table: Table,
    inside: Inside,
    goals: Vec<Goal>,
    /// The goals about each unknown type, which are tried once it is found.
    parked: HashMap<u32, Vec<Goal>>,
    /// The goals that hold unless a closure's captures tell otherwise.
    guessed: Vec<Goal>,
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
    /// The names that stand for values computed at compile time.
    values: HashMap<LocalId, FnRef>,
    /// The parts of the source that are not checked, as a branch that is not taken.
    skipped: Vec<Span>,
    /// What is checked, when that is not the whole body.
    only_within: Option<Span>,
    /// What closures capture for more than their bodies tell, by index.
    captured: HashMap<usize, Vec<tree::Capture>>,
    /// Whether the last lookup found something it cannot see.
    hidden: bool,
    /// The type that starts a path, when it is written with origins.
    written: Option<TyId>,
    /// An operand of `&` that is known not to be a type.
    is_value: Option<ExprId>,
    /// The place in the source that is being worked on.
    at: Span,
    after: After,
}

/// What is checked once every type is known.
#[derive(Default)]
struct After {
    /// Types that hold only what has a size, and whether that is so of the type itself.
    sized: HashSet<(TyId, bool)>,
    /// The functions whose arguments were looked at for their sizes.
    sized_calls: HashSet<FnRef>,
    /// The parameters that were reported to have no size.
    unsized_params: HashSet<TyId>,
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
    /// Uses of places that need `unsafe`, or may, outside of one.
    unsafe_places: Vec<(Node, Unsafe)>,
    /// The fields of raw unions among them that are safe to read, though not
    /// to move out.
    raw_fields: HashSet<Node>,
    /// What is written with origins in a call or function value of the
    /// declaration beside it. The types of a body have none.
    written: Vec<(Span, DefId, Written)>,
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
    /// The values that statements throw away.
    thrown: Vec<Node>,
    /// The arguments for the `...` of a foreign function.
    variadic: Vec<Node>,
    /// What assembly blocks have in registers.
    registers: Vec<Node>,
}

/// Something that is written with origins for a function that is named.
#[derive(Clone, Copy, Debug)]
enum Written {
    /// The argument at this place among all of them.
    Arg(usize, Arg),
    /// The type before the `::`.
    Own(TyId),
}

/// What needs `unsafe` in a use of a place (spec 10.21.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unsafe {
    /// It is behind a raw pointer.
    Deref,
    /// It is a field of a raw union. What the union may hold tells.
    RawField,
    ForeignStatic,
}

#[derive(Clone, Copy)]
enum Number {
    Int(i128),
    Float(f64),
}

/// Whether `def` has a body to check. One that exists only at compile time
/// waits until it can run.
fn has_body(db: &mut Db, def: DefId) -> bool {
    match db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => decl.body.is_some() && !is_comptime_only(db, def),
        Some((_, ItemKind::Const(decl))) => decl.value.is_some(),
        Some((_, ItemKind::Static(decl))) => decl.value.is_some(),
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

/// The body of what has none.
pub(crate) fn empty(db: &mut Db, def: DefId) -> Body {
    Body {
        def,
        params: Vec::new(),
        ret: db.types.intern(TyKind::Void),
        result: db.types.intern(TyKind::Void),
        locals: Vec::new(),
        exprs: Vec::new(),
        pats: Vec::new(),
        root: None,
        closures: Vec::new(),
        varying: Vec::new(),
        overloaded: HashSet::default(),
        opaques: Vec::new(),
        diagnostics: Vec::new(),
    }
}

pub(crate) fn body(db: &mut Db, def: DefId) -> Body {
    if db.made(def).is_some() {
        return instance::body(db, def);
    }
    if !has_body(db, def) {
        return empty(db, def);
    }
    let mut checker = Checker::new(db, def);
    let around = checker.db.solver.enter_body(Some(def));
    for index in 0..checker.body.locals.len() {
        checker.body.locals[index].ty = checker.fresh();
    }
    match checker.db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => checker.function(&decl),
        Some((_, ItemKind::Const(decl))) => checker.constant(decl.value),
        Some((_, ItemKind::Static(decl))) => checker.constant(decl.value),
        _ => {}
    }
    checker.finish();
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    db.varies |= !body.varying.is_empty();
    body
}

impl Checker<'_> {
    /// A checker for the body of `def`, of which nothing is checked yet.
    fn new(db: &mut Db, def: DefId) -> Checker<'_> {
        let data = *db.def(def);
        let parsed = db.file_ast(data.file);
        let res = db.resolution(def);
        let outcomes = Outcomes::of(db);
        let env = Some(db.env_of(def));
        let mut empty = empty(db, def);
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
        Checker {
            db,
            def,
            env,
            values: HashMap::default(),
            skipped: Vec::new(),
            only_within: None,
            captured: HashMap::default(),
            module: data.module,
            file: data.file,
            parsed,
            res,
            outcomes,
            body: empty,
            table: Table::default(),
            inside: Inside::default(),
            goals: Vec::new(),
            parked: HashMap::default(),
            guessed: Vec::new(),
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
            written: None,
            is_value: None,
            at: Span::default(),
            after: After::default(),
        }
    }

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
        if self.db.has_attr(self.def, "naked") {
            self.naked(decl);
            return;
        }
        // In its own body, each `some(...)` is the type the body chooses.
        for &bounds in &signature.opaques {
            let ty = self.fresh();
            self.body.opaques.push(ty);
            let subst = crate::types::subst::Subst::default();
            self.bounds(ty, bounds, &subst, decl.name.span);
        }
        let ret = self.db.types.erase(signature.ret);
        let ret = self.open_opaques(ret);
        self.body.result = ret;
        self.around.push(Around { ret: Some(ret) });
        if let Some(block) = &decl.body {
            let span = block.span;
            let root = self.block(block, false, Want::To(ret));
            self.body.root = Some(self.coerce_at(root, ret, end_of(span)));
        }
        self.around.pop();
    }

    /// A naked function, whose body is an assembly block and nothing else (spec
    /// 14.8.8).
    fn naked(&mut self, decl: &FnDecl) {
        let is_generic = !self.db.param_shapes(self.def).is_empty() || !self.db.member_args(self.def).is_empty();
        if is_generic || decl.quals.abi.is_none() {
            self.error(decl.name.span, BodyErrorKind::NakedSignature);
        }
        let Some(block) = &decl.body else { return };
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let inside = match (ast.list(block.stmts), block.tail) {
            (&[], Some(tail)) => Some(tail),
            (&[stmt], None) => match ast[stmt].kind {
                StmtKind::Expr { expr, .. } => Some(expr),
                _ => None,
            },
            _ => None,
        };
        let only = inside.and_then(|inside| match ast[inside].kind {
            ExprKind::Unsafe(inner) if inner.tail.is_none() => match *ast.list(inner.stmts) {
                [only] => Some(only),
                _ => None,
            },
            _ => None,
        });
        let is_bare = |stmt: StmtId| matches!(ast[stmt].kind, StmtKind::Asm(asm) if asm.binds.is_empty());
        let Some(only) = only.filter(|&only| is_bare(only)) else {
            self.error(decl.name.span, BodyErrorKind::NakedBody);
            return;
        };
        // It leaves by an instruction, so nothing comes after it.
        self.body.result = self.db.types.erase(self.body.ret);
        let never = self.never();
        let kind = Kind::Asm { stmt: only, binds: Vec::new() };
        self.body.root = Some(self.node(kind, never, block.span));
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
        self.body.result = self.db.types.erase(self.body.ret);
        self.body.root = Some(root);
    }

    // ---------------------------------------------------------------------
    // Shared by every part

    fn error(&mut self, span: Span, kind: BodyErrorKind) -> Reported {
        let diagnostic = Diagnostic::body(self.file, span, kind);
        Reported::report(&mut self.body.diagnostics, diagnostic)
    }

    fn warn(&mut self, span: Span, kind: BodyWarningKind) {
        let warning = Diagnostic::body_warning(self.file, span, kind);
        self.body.diagnostics.push(warning);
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
