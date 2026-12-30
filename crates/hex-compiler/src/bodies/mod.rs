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
//! (`comptime`). It may tell how often a part of the source is checked, each time
//! with other values for its names (`copies`), or which type or field is meant
//! (`reflect`). A body in which such a value depends on the parameters is checked
//! again for each set of arguments (`instance`).
//!
//! # Not here
//!
//! Which places are assigned, moved, borrowed, and dropped where, the fields
//! that a field list leaves out among them (spec 10.12.4), depends on the order
//! things run in, so it is checked on the lowered form.

mod asm;
mod builtins;
mod calls;
mod captures;
mod coerce;
mod comptime;
mod copies;
mod decls;
mod errors;
mod exprs;
mod finish;
mod goals;
mod infer;
mod instance;
mod lookup;
mod made_types;
mod matches;
mod ops;
pub(crate) mod outcomes;
mod pats;
mod places;
mod reflect;
#[cfg(test)]
pub(crate) mod tests;
pub mod tree;

use std::rc::Rc;

use hex_syntax::{
    ast::{self, ExprId, ExprKind, FnDecl, ItemKind, StmtKind},
    fx::{HashMap, HashSet},
    index::Idx,
    list::List,
    span::Span,
};

pub(crate) use comptime::{attributes, blocks, branch_of, computed, taken, within};
pub use errors::{BodyErrorKind, BodyWarningKind};

use self::{
    coerce::Join,
    goals::Goal,
    infer::{Inside, Table},
    outcomes::Outcomes,
    tree::{Body, Expr, FnRef, Kind, Local, Names, Node},
};
use crate::{
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, DefKind, LocalId, Resolution, ScopeId, Vis},
    source::FileId,
    types::{
        check as declarations,
        closures::CallKind,
        items::{self, ConstKind, Notes},
        lower::{Lower, Unwritten},
        traits::Env,
        ty::{Arg, ClosureId, TyId, TyKind, Types, ValueId},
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

/// A closure that is checked once the types of its parameters are known (spec 7.2.3).
struct Deferred {
    /// Its index in `Body::closures`.
    closure: u32,
    /// What was around it.
    scopes: Vec<ScopeId>,
    in_unsafe: bool,
    in_comptime: bool,
    names: Names,
}

/// What the check of a body had come to when a part of it was checked on its own. Of
/// its locals only their types are had there, for `@typeof`.
struct Outside {
    /// The part.
    part: Span,
    names: Names,
    locals: Vec<Local>,
    table: Table,
    inside: Inside,
    /// What is around the body itself.
    around: Option<Box<Outside>>,
}

struct Checker<'a> {
    db: &'a mut Db,
    def: DefId,
    env: Env,
    /// The module the body is in, for what it can see.
    module: DefId,
    /// The module that what is read now is written in, which for the code of a macro is the
    /// macro's own.
    viewer: DefId,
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
    /// The closure whose body is being checked, by its index.
    in_closure: Option<u32>,
    /// The locals that the pattern being checked binds so far.
    bound: Vec<LocalId>,
    /// The scopes that name the traits in scope, innermost last.
    scopes: Vec<ScopeId>,
    in_unsafe: bool,
    /// In code that runs at compile time, where a value may be a type.
    in_comptime: bool,
    names: Names,
    /// What is around a part of a body that is checked on its own.
    outside: Option<Box<Outside>>,
    /// In the operand of a `@typeof`, of which nothing is evaluated.
    in_typeof: bool,
    /// In an instance, how each closure that is an argument of it is called, which is
    /// as the bounds of its parameter say.
    called_as: HashMap<ClosureId, CallKind>,
    /// What closures capture for more than their bodies tell, by index.
    captured: HashMap<usize, Vec<tree::Capture>>,
    /// The proof that something which was computed for this body has an error, which is
    /// in no list of its own.
    failed: Option<Reported>,
    /// The parameters that arguments of the call being checked depend on, where they are
    /// computed at compile time.
    depends: Vec<u32>,
    /// While such an argument is computed, those that it was found to depend on.
    asked_on: Option<Vec<u32>>,
    /// The tuples of the `...t` in the call or literal that is being checked, by `t`.
    tuples: HashMap<ExprId, Node>,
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

/// A constant of a trait that a bound fixes to `wanted`, for the type `of`.
struct FixedValue {
    of: TyId,
    /// The arguments of the trait.
    args: List<Arg>,
    item: DefId,
    wanted: ValueId,
    span: Span,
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
    /// What is written with arguments that were not known then.
    open_written: Vec<(Span, items::Written)>,
    /// The traits that types with closures in them were found to implement.
    asked: Vec<tree::AskedTrait>,
    /// Closures used as function values.
    fn_values: Vec<(ClosureId, Span)>,
    /// The constants that bounds fix to a value.
    fixed_values: Vec<FixedValue>,
    /// Calls of `bitcast`, and whether each is in `unsafe`.
    bitcasts: Vec<(Node, bool)>,
    /// The places of the closures that are called.
    closure_calls: Vec<Node>,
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
    registers: Vec<asm::Bound>,
    /// The numbers in their instructions.
    immediates: Vec<Node>,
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

/// Whether `def` has a body to check.
fn has_body(db: &mut Db, def: DefId) -> bool {
    match db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => decl.body.is_some(),
        Some((_, ItemKind::Const(decl))) => decl.value.is_some(),
        Some((_, ItemKind::Static(decl))) => decl.value.is_some(),
        Some((_, ItemKind::Comptime(_))) => true,
        _ => false,
    }
}

/// Whether the body of `def` runs only at compile time.
fn runs_at_comptime(db: &mut Db, def: DefId) -> bool {
    matches!(db.def(def).kind, DefKind::Const | DefKind::Static) || db.runs_at_comptime(def)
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
        asked: tree::Asked::default(),
        copies: 0,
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
    let in_comptime = runs_at_comptime(db, def);
    let mut checker = Checker::with_names(db, def);
    checker.in_comptime = in_comptime;
    let around = checker.db.solver.enter_body(Some(def));
    match checker.db.decl(def) {
        Some((_, ItemKind::Fn(decl))) => checker.function(&decl),
        Some((_, ItemKind::Const(decl))) => checker.constant(decl.value),
        Some((_, ItemKind::Static(decl))) => checker.constant(decl.value),
        Some((_, ItemKind::Comptime(own))) => checker.constant(Some(own.block)),
        _ => {}
    }
    checker.finish();
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    body
}

impl AsMut<Types> for Checker<'_> {
    fn as_mut(&mut self) -> &mut Types {
        &mut self.db.types
    }
}

impl Checker<'_> {
    /// A checker for the body of `def`, of which nothing is checked yet.
    fn new(db: &mut Db, def: DefId) -> Checker<'_> {
        let data = *db.def(def);
        let parsed = db.file_ast(data.file);
        let res = db.resolution(def);
        let outcomes = Outcomes::of(db);
        let env = Some(db.env_of(def));
        let empty = empty(db, def);
        Checker {
            db,
            def,
            env,
            names: Names::default(),
            outside: None,
            in_typeof: false,
            called_as: HashMap::default(),
            captured: HashMap::default(),
            module: data.module,
            viewer: data.module,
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
            in_closure: None,
            bound: Vec::new(),
            scopes: Vec::new(),
            in_unsafe: false,
            in_comptime: false,
            failed: None,
            tuples: HashMap::default(),
            depends: Vec::new(),
            asked_on: None,
            hidden: false,
            written: None,
            is_value: None,
            at: Span::default(),
            after: After::default(),
        }
    }

    /// The same, with a local for each name that the source declares in `def`.
    fn with_names(db: &mut Db, def: DefId) -> Checker<'_> {
        let mut checker = Checker::new(db, def);
        for index in 0..checker.res.locals.len() {
            checker.declare(LocalId::from_index(index));
        }
        checker
    }

    /// Adds a local to the body for the one that `name` is in the source.
    fn declare(&mut self, name: LocalId) -> LocalId {
        let own = self.res.locals[name.index()];
        let ty = self.fresh();
        self.body.locals.push(Local {
            name: own.name,
            ty,
            declared: None,
            mutable: own.mutable,
            late: false,
            from_literal: false,
            closure: None,
        });
        LocalId::from_index(self.body.locals.len() - 1)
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
        let params = decl.runtime_params(&parsed.ast).map(|param| parsed.ast[param.pat].span);
        let own: Vec<Span> = params.chain(decl.body.as_ref().map(|block| block.span)).collect();
        self.skip_outside(&own);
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
        let block = only.and_then(|only| match ast[only].kind {
            StmtKind::Asm(asm) if asm.binds.is_empty() => Some(asm),
            _ => None,
        });
        let Some(block) = block else {
            self.error(decl.name.span, BodyErrorKind::NakedBody);
            return;
        };
        // It leaves by an instruction, so nothing comes after it.
        self.body.result = self.db.types.erase(self.body.ret);
        self.body.root = Some(self.asm(&block, true));
    }

    /// Only `own` is checked here. The code in the types that the declaration writes is of
    /// values of their own.
    fn skip_outside(&mut self, own: &[Span]) {
        let names = self.res.locals.iter().map(|local| local.name.span);
        let others: Vec<Span> = names
            .filter(|&name| !own.iter().any(|&own| within(name, own)))
            .collect();
        others.into_iter().for_each(|name| self.skip(name));
    }

    /// The value of a constant or a static.
    fn constant(&mut self, value: Option<ExprId>) {
        let Some(value) = value else { return };
        let kind = self.db.const_item(self.def).kind;
        match kind {
            ConstKind::Value { value: None, .. } | ConstKind::Inferred => self.skip_outside(&[self.span(value)]),
            _ => self.skip_outside(&[]),
        }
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

    /// What is named at `span` is seen from where that is written.
    pub fn see_from(&mut self, span: Span) {
        self.viewer = self.db.viewer(self.file, span.start, self.module);
    }

    /// Whether something of the visibility `vis` can be named by what is read now.
    pub fn is_visible(&self, vis: Vis) -> bool {
        self.db.visible(vis, self.module) || self.db.visible(vis, self.viewer)
    }

    fn source(&self, span: Span) -> String {
        self.db.source_text(self.file, span)
    }

    /// The kind of the type of `node`, as far as it is known.
    fn kind_of(&self, node: Node) -> TyKind {
        self.kind(self.body[node].ty)
    }

    fn is_error(&self, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Error(_))
    }

    /// Runs `f` with what reads types as they are written, and keeps the
    /// errors it finds. When `f` comes to a type or a number that code computes, that
    /// is computed, and `f` is run again.
    fn lower<T>(&mut self, mut f: impl FnMut(&mut Lower) -> T) -> T {
        let mut computed = HashMap::default();
        loop {
            let mut lower = Lower::new(self.db, self.def, Unwritten::Erased);
            lower.names = Some(self.names.clone());
            lower.computed = std::mem::take(&mut computed);
            let result = f(&mut lower);
            let Lower { notes, wanted, computed: known, failed, .. } = lower;
            if wanted.is_empty() {
                self.failed = self.failed.or(failed);
                self.keep(notes);
                return result;
            }
            computed = known;
            for (expr, ty) in wanted {
                let arg = self.computed_arg(expr, ty);
                computed.insert(expr, arg);
            }
        }
    }

    fn keep(&mut self, mut notes: Notes) {
        // What is not known yet is checked at the end (`Checker::check_written`).
        let types = &self.db.types;
        let later = notes.written.extract_if(.., |(_, written)| written.is_open(types));
        self.after.open_written.extend(later);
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

/// Whether `expr` is a `.{ ... }`, with no type before it.
fn is_untyped_literal(ast: &ast::Ast, expr: ExprId) -> bool {
    match ast[expr].kind {
        ast::ExprKind::Paren(inner) => is_untyped_literal(ast, inner),
        ast::ExprKind::StructLit { ty, .. } => ty.is_none(),
        _ => false,
    }
}

/// The name an expression is, when it is one alone.
fn bare_name(ast: &ast::Ast, expr: ExprId) -> Option<ast::Ident> {
    match ast[expr].kind {
        ast::ExprKind::Name(name) => Some(name),
        _ => None,
    }
}
