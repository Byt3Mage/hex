//! From the typed tree of a function to its MIR. The tree is walked once, and
//! statements are written as it goes. Each closure gets a body of its own, and
//! so does each expression that is computed at compile time.
//!
//! - `mod`: the state of one body, its locals, and what runs when a scope is
//!   left.
//! - `values`: expressions as values, and calls.
//! - `places`: expressions as places.
//! - `flow`: branches, loops, `match`, and what tests a `?T` or a `T?E`.
//! - `patterns`: tests and bindings.
//!
//! # Three ways to lower an expression
//!
//! `place` gives the place it names, `operand` a value to use at once, and
//! `write` writes the value into a place. `write` without a place throws the
//! value away.
//!
//! # What runs when a scope is left
//!
//! Locals, temporaries, and deferred statements are on one stack, `cleanup`, in
//! the order they begin. Leaving a scope walks down it (`leave_to`), and each
//! exit gets its own copy of what is left. A drop is written wherever a value
//! may end; the move checker removes those of values that were moved. Where the
//! ways through a branch leave different values behind, each ends its own before
//! the ways join, so that no value is there on one of them alone.
//!
//! # Code that nothing reaches
//!
//! The builder leaves it out, so nothing here looks for it, but for what would
//! ask for the place of a local that was never made.

mod flow;
mod patterns;
mod places;
#[cfg(test)]
pub(crate) mod tests;
mod values;

use std::rc::Rc;

use hex_syntax::{ast::ExprId, fx::HashMap, index::IdMap, list::List, span::Span};

use super::{
    Body, ConstKind, Exit, LocalId, Lowered, Operand, Owner, Part, PlaceId, Step, Stmt, Value,
    borrows::{self, Access},
    build::Builder,
};
use crate::{
    bodies::{
        outcomes::{Outcome, Outcomes},
        tree::{Body as Tree, Kind, Node, PatKind, PatNode},
    },
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, Reported},
    mir,
    resolve::{DefId, DefKind, LocalId as Name},
    types::{
        closures::CallKind,
        kinds,
        traits::{self, Env},
        ty::{Arg, TyId, TyKind},
    },
};

/// What the bodies of one declaration share.
struct Context<'a> {
    db: &'a mut Db,
    tree: &'a Tree,
    env: Env,
    parsed: Rc<ParsedFile>,
    outcomes: Outcomes,
    /// Whether each type asked about is `Copy`, and whether dropping it may do
    /// something.
    copies: HashMap<TyId, bool>,
    drops: HashMap<TyId, bool>,
    /// The closures that were made and whose bodies are still to be lowered, and
    /// whether each is made at compile time.
    closures: Vec<(usize, bool)>,
    /// The expressions that are computed at compile time.
    computed: Vec<Node>,
    diagnostics: Vec<Diagnostic>,
}

/// The body being made.
struct Lowering<'c, 'a> {
    cx: &'c mut Context<'a>,
    b: Builder,
    tree: &'a Tree,
    /// The closure whose body it is, by its index in the tree.
    closure: Option<usize>,
    /// It runs at compile time alone, where `comptime` changes nothing.
    is_comptime: bool,
    /// What each name stands for. In a closure, one that is not here is
    /// captured.
    names: IdMap<Name, Named>,
    cleanup: Vec<Entry>,
    loops: Vec<Loop>,
    /// What was evaluated before the place or the call that it is a part of,
    /// until that uses it.
    early: HashMap<Node, Early>,
    /// The place of an expression that is used more than once and evaluated
    /// once.
    shared: HashMap<Node, PlaceId>,
    /// The optionals of the `?.`s being lowered, with what borrows each until its
    /// value is used.
    chained: Vec<(Node, Vec<PlaceId>)>,
    /// The borrows of the initializer being lowered whose temporaries live as
    /// long as what it declares (spec 10.2.6).
    extended: Vec<Node>,
    /// The operands of the calls and literals being lowered, innermost last.
    given: Vec<Operand>,
    /// For each `|` in a pattern that binds names, the local that says which of
    /// its alternatives matched.
    chosen: HashMap<PatNode, LocalId>,
    /// What the pattern whose names are being bound matches.
    matched: Option<PlaceId>,
    /// Where the names of a pattern with a `|` are for its guard.
    guard_refs: HashMap<Name, LocalId>,
    /// Where the values of calls that give `void` or `never` go.
    sinks: HashMap<TyId, PlaceId>,
    /// The place in the source that is being lowered.
    at: Span,
}

#[derive(Clone, Copy)]
enum Named {
    Local(LocalId),
    /// In a guard, the part of the matched value, and how the name is bound to
    /// it (spec 9.12.18).
    Part {
        place: PlaceId,
        by_ref: Option<bool>,
    },
}

#[derive(Clone, Copy)]
enum Early {
    Operand(Operand),
    Place(PlaceId),
}

#[derive(Clone, Copy)]
struct Entry {
    what: Cleanup,
    /// It stays when the statement that made it ends.
    kept: bool,
}

#[derive(Clone, Copy)]
enum Cleanup {
    Local(LocalId),
    Defer {
        on_error: bool,
        binding: Option<PatNode>,
        body: Node,
    },
}

/// Whether leaving the function gives its caller a failure, which runs each
/// `errdefer` (spec 10.7.12).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaving {
    Failing,
    Otherwise,
}

struct Loop {
    id: ExprId,
    on_break: mir::BlockId,
    on_continue: mir::BlockId,
    /// How much of `cleanup` is outside of its body.
    depth: usize,
    /// Where the value of a `break` goes.
    dest: Option<PlaceId>,
}

/// Where a condition goes, with only the first `depth` of `cleanup` left.
#[derive(Clone, Copy)]
struct Target {
    block: mir::BlockId,
    depth: usize,
}

pub(crate) fn lower(db: &mut Db, def: DefId) -> Lowered {
    let tree = db.body(def);
    let Some(root) = tree.root else { return Lowered::default() };
    if !tree.varying.is_empty() {
        return Lowered::default();
    }
    #[cfg(test)]
    let is_unchecked = db.is_unchecked;
    #[cfg(not(test))]
    let is_unchecked = false;
    if (Reported::earlier(&tree.diagnostics).is_some() && !is_unchecked) || has_error(db, &tree) {
        return Lowered::default();
    }
    let parsed = db.file_ast(db.def(def).file);
    let outcomes = Outcomes::of(db);
    let env = Some(db.env_of(def));
    let mut cx = Context {
        db,
        tree: &tree,
        env,
        parsed,
        outcomes,
        copies: HashMap::default(),
        drops: HashMap::default(),
        closures: Vec::new(),
        computed: Vec::new(),
        diagnostics: Vec::new(),
    };
    let is_constant = matches!(cx.db.def(def).kind, DefKind::Const | DefKind::Static);
    let is_comptime = is_constant || cx.db.runs_at_comptime(def);
    let body = Lowering::new(&mut cx, Owner::Def(def), tree.params.len(), is_comptime).function(root);
    // Each of these may lead to more of both.
    let mut closures: Vec<Option<Body>> = vec![None; tree.closures.len()];
    let mut computed = Vec::new();
    loop {
        if let Some((index, is_comptime)) = cx.closures.pop() {
            let closure = &tree.closures[index];
            if let (None, Some(root)) = (&closures[index], closure.body) {
                let owner = Owner::Closure(closure.id);
                let lowering = Lowering::new(&mut cx, owner, closure.params.len() + 1, is_comptime);
                closures[index] = Some(lowering.closure(index, root));
            }
        } else if let Some(&node) = cx.computed.get(computed.len()) {
            let owner = Owner::Computed { def, index: computed.len() as u32 };
            computed.push(Lowering::new(&mut cx, owner, 0, true).value_of(node, tree[node].ty));
        } else {
            break;
        }
    }
    let closures = closures.into_iter().flatten().collect();
    Lowered {
        body: Some(body),
        closures,
        computed,
        diagnostics: cx.diagnostics,
    }
}

/// Whether something in `tree` has an error that is reported elsewhere, as a
/// type whose declaration has one does.
fn has_error(db: &Db, tree: &Tree) -> bool {
    let failed = |ty: TyId| db.types.has_error(Arg::Ty(ty));
    failed(tree.result)
        || tree
            .exprs
            .iter()
            .any(|expr| matches!(expr.kind, Kind::Error) || failed(expr.ty))
        || tree.pats.iter().any(|pat| failed(pat.ty))
        || tree.locals.iter().any(|local| failed(local.ty))
}

/// The last character of `span`, where a block ends.
fn end_of(span: Span) -> Span {
    Span::new(span.end.saturating_sub(1).max(span.start), span.end)
}

impl Context<'_> {
    fn is_copy(&mut self, ty: TyId) -> bool {
        if let Some(&known) = self.copies.get(&ty) {
            return known;
        }
        let answer = match self.db.core_def("Copy") {
            Some(copy) => traits::solve(self.db, self.env, copy, List::EMPTY, ty).truth() == Some(true),
            None => true,
        };
        self.copies.insert(ty, answer);
        answer
    }

    fn needs_drop(&mut self, ty: TyId) -> bool {
        kinds::needs_drop(self.db, self.env, ty, &mut self.drops)
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    /// `&to` or `&mut to`.
    fn reference(&mut self, mutable: bool, to: TyId) -> TyId {
        let origin = self.db.types.erased;
        self.intern(TyKind::Ref { mutable, origin, to })
    }

    fn usize(&mut self) -> TyId {
        self.intern(TyKind::Size { signed: false })
    }

    fn outcome(&self, ty: TyId) -> Option<Outcome> {
        self.outcomes.get(&self.db.types, self.db.types.kind(ty))
    }
}

impl<'c, 'a> Lowering<'c, 'a> {
    fn new(cx: &'c mut Context<'a>, owner: Owner, params: usize, is_comptime: bool) -> Lowering<'c, 'a> {
        Lowering {
            tree: cx.tree,
            cx,
            b: Builder::new(owner, params),
            closure: None,
            is_comptime,
            names: IdMap::new(),
            cleanup: Vec::new(),
            loops: Vec::new(),
            early: HashMap::default(),
            shared: HashMap::default(),
            chained: Vec::new(),
            extended: Vec::new(),
            given: Vec::new(),
            chosen: HashMap::default(),
            matched: None,
            guard_refs: HashMap::default(),
            sinks: HashMap::default(),
            at: Span::default(),
        }
    }

    fn function(mut self, root: Node) -> Body {
        let tree = self.tree;
        self.at = tree[root].span;
        self.temp_local(tree.result);
        let params: Vec<(PatNode, TyId)> = tree
            .params
            .iter()
            .map(|&(pat, ty)| (pat, self.cx.db.types.erase(ty)))
            .collect();
        self.params(&params);
        self.body(root)
    }

    fn closure(mut self, index: usize, root: Node) -> Body {
        let tree = self.tree;
        let closure = &tree.closures[index];
        self.closure = Some(index);
        self.at = tree[root].span;
        let data = &self.cx.db.closures[closure.id.0 as usize];
        let (ret, params, kind) = (data.ret, data.params, data.kind.unwrap_or(CallKind::Call));
        self.temp_local(ret);
        // It is called with itself first, as its call trait takes it (spec
        // 10.14.8).
        let args = self.cx.db.erased_member_args(self.cx.tree.def);
        let own = self.cx.intern(TyKind::Closure { id: closure.id, args });
        let own = match kind {
            CallKind::Call => self.cx.reference(false, own),
            CallKind::CallMut => self.cx.reference(true, own),
            CallKind::CallOnce => own,
        };
        let env = self.temp_local(own);
        self.push(env);
        let params = self.cx.db.types.list(params).to_vec();
        let params: Vec<(PatNode, TyId)> = closure.params.iter().copied().zip(params).collect();
        self.params(&params);
        self.body(root)
    }

    /// The body that gives the value of `node`, for one with no parameters.
    fn value_of(mut self, node: Node, ty: TyId) -> Body {
        self.at = self.tree[node].span;
        self.temp_local(ty);
        self.body(node)
    }

    /// Makes a local for each parameter, and takes apart those that are given a
    /// pattern.
    fn params(&mut self, params: &[(PatNode, TyId)]) {
        let mut locals = Vec::with_capacity(params.len());
        for &(pat, ty) in params {
            self.at = self.tree[pat].span;
            let local = match self.tree[pat].kind {
                PatKind::Bind { local, .. } => self.declare(local),
                _ => self.temp_local(ty),
            };
            self.push(local);
            locals.push(local);
        }
        for (&(pat, _), &local) in params.iter().zip(&locals) {
            if !matches!(self.tree[pat].kind, PatKind::Bind { .. }) {
                self.at = self.tree[pat].span;
                let place = self.b.local_place(local);
                self.bind_all(pat, place);
            }
        }
    }

    /// Gives the value of `root` back, and ends the body.
    fn body(mut self, root: Node) -> Body {
        let result = self.b.local_place(LocalId::RESULT);
        self.write(root, Some(result));
        self.at = end_of(self.tree[root].span);
        self.pop_to(0);
        self.exit(Exit::Return);
        self.b.finish()
    }

    // ---------------------------------------------------------------------
    // Statements

    fn stmt(&mut self, stmt: Stmt) {
        let Some((to, ty)) = self.remade(stmt) else { return self.b.stmt(stmt, self.at) };
        let new = self.scratch(ty);
        let first = match stmt {
            Stmt::Set { value, .. } => Stmt::Set { to: new, value },
            Stmt::Call { callee, args, .. } => Stmt::Call { to: new, callee, args },
            _ => unreachable!("only these give a value"),
        };
        self.b.stmt(first, self.at);
        let new = self.read(new);
        self.b.stmt(Stmt::Set { to, value: Value::Use(new) }, self.at);
    }

    /// The whole local to which `stmt` gives a value that borrows and is made from
    /// the one it had, as in `r = &mut *r`. A temporary holds the new one first,
    /// so that no statement has both of them for the borrow check to tell apart.
    fn remade(&self, stmt: Stmt) -> Option<(PlaceId, TyId)> {
        let (Stmt::Set { to, .. } | Stmt::Call { to, .. }) = stmt else { return None };
        let body = self.b.body();
        let Step::Local(local) = body[to].step else { return None };
        let ty = self.ty(to);
        let types = &self.cx.db.types;
        if !types.has_slots(Arg::Ty(ty)) && !types.has_origins(Arg::Ty(ty)) {
            return None;
        }
        let mut is_remade = false;
        borrows::places(body, stmt, &mut |access, place| {
            let mut place = place;
            while let Some(parent) = body[place].parent {
                place = parent;
            }
            is_remade |= (access != Access::Write) && (body[place].step == Step::Local(local));
        });
        is_remade.then_some((to, ty))
    }

    fn set(&mut self, to: PlaceId, value: Value) {
        self.stmt(Stmt::Set { to, value });
    }

    fn exit(&mut self, exit: Exit) {
        self.b.exit(exit, self.at);
    }

    fn goto(&mut self, to: mir::BlockId) {
        self.exit(Exit::Goto(to));
    }

    fn constant(&mut self, kind: ConstKind, ty: TyId) -> Operand {
        Operand::Const(self.b.constant(kind, ty))
    }

    fn void(&mut self) -> Operand {
        let ty = self.cx.intern(TyKind::Void);
        self.constant(ConstKind::Void, ty)
    }

    fn drop_value(&mut self, place: PlaceId) {
        let parts = self.b.lists().parts.alloc(&[Part::Value(place)]);
        self.stmt(Stmt::Drop(parts));
    }

    // ---------------------------------------------------------------------
    // Locals

    /// The type of the value in `place`.
    fn ty(&self, place: PlaceId) -> TyId {
        self.b.body().tables[self.b.body()[place].ty]
    }

    /// The part of `parent` at `step`.
    fn part(&mut self, parent: PlaceId, step: Step, ty: TyId) -> PlaceId {
        let ty = self.b.ty(ty);
        self.b.place(Some(parent), step, ty)
    }

    /// The local that keeps the value of a name.
    fn declare(&mut self, name: Name) -> LocalId {
        let local = &self.tree.locals[name.index()];
        let ty = self.b.ty(local.ty);
        let declared = local.declared.map(|ty| self.b.ty(ty));
        let own = self.b.local(mir::Local {
            name: Some(local.name.name),
            ty,
            declared,
            mutable: local.mutable,
            late: local.late,
            span: local.name.span,
        });
        self.names.insert(name, Named::Local(own));
        own
    }

    fn temp_local(&mut self, ty: TyId) -> LocalId {
        self.b.temp(ty, self.at)
    }

    /// A place for a value that is used once and that nothing borrows.
    fn scratch(&mut self, ty: TyId) -> PlaceId {
        let local = self.temp_local(ty);
        self.b.local_place(local)
    }

    /// `value` in a place of its own.
    fn hold(&mut self, value: Value, ty: TyId) -> PlaceId {
        let place = self.scratch(ty);
        self.set(place, value);
        place
    }

    /// Drops the value in `place`, a whole local, when the scope is left, if it
    /// is still there.
    fn own(&mut self, place: PlaceId) {
        if self.cx.needs_drop(self.ty(place))
            && let Step::Local(local) = self.b.body()[place].step
        {
            self.push(local);
        }
    }

    // ---------------------------------------------------------------------
    // Cleanup

    fn push(&mut self, local: LocalId) {
        self.cleanup.push(Entry { what: Cleanup::Local(local), kept: false });
    }

    /// Runs what is above the first `depth` entries, which stay for the code
    /// that does not leave here.
    fn leave_to(&mut self, depth: usize, how: Leaving) {
        for index in (depth..self.cleanup.len()).rev() {
            if !self.b.is_open() {
                return;
            }
            self.end(self.cleanup[index].what, how);
        }
    }

    /// Runs what is above the first `depth` entries, and forgets it.
    fn pop_to(&mut self, depth: usize) {
        self.leave_to(depth, Leaving::Otherwise);
        self.cleanup.truncate(depth);
    }

    /// Ends the temporaries of a statement, all above the first `depth` entries
    /// but those that stay.
    fn end_statement(&mut self, depth: usize) {
        if !self.cleanup[depth..].iter().any(|entry| entry.kept) {
            self.pop_to(depth);
            return;
        }
        for index in (depth..self.cleanup.len()).rev() {
            if !self.cleanup[index].kept && self.b.is_open() {
                self.end(self.cleanup[index].what, Leaving::Otherwise);
            }
        }
        let kept: Vec<Entry> = self.cleanup.drain(depth..).filter(|entry| entry.kept).collect();
        self.cleanup
            .extend(kept.into_iter().map(|entry| Entry { kept: false, ..entry }));
    }

    fn end(&mut self, what: Cleanup, how: Leaving) {
        match what {
            Cleanup::Local(local) => {
                let place = self.b.local_place(local);
                if self.cx.needs_drop(self.ty(place)) {
                    self.drop_value(place);
                }
                self.stmt(Stmt::End(local));
            }
            Cleanup::Defer { on_error: true, .. } if how == Leaving::Otherwise => {}
            Cleanup::Defer { on_error: _, binding, body } => {
                let depth = self.cleanup.len();
                let at = self.at;
                if let Some(binding) = binding {
                    let result = self.b.local_place(LocalId::RESULT);
                    let ty = self.cx.reference(false, self.ty(result));
                    let place = self.hold(Value::Borrow { mutable: false, place: result, only: List::EMPTY }, ty);
                    self.bind_all(binding, place);
                }
                self.effect(body);
                self.at = at;
                self.pop_to(depth);
            }
        }
    }

    /// Whether leaving the function here may run an `errdefer`.
    fn has_errdefer(&self) -> bool {
        let is_errdefer = |entry: &Entry| matches!(entry.what, Cleanup::Defer { on_error: true, .. });
        self.cleanup.iter().any(is_errdefer)
    }
}
