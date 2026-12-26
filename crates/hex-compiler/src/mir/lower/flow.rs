//! Control flow: blocks and statements, branches, loops, and what tests a `?T`
//! or a `T?E` (spec 9.10, 9.11, 9.13).

use hex_syntax::{
    ast::{self, ExprId},
    list::List,
    stack,
};

use super::{Cleanup, Entry, Leaving, Loop, Lowering, Target, end_of, values::Owned};
use crate::{
    bodies::{
        outcomes::Outcome,
        tree::{Arm, Coercion, Cond, FnRef, Kind, Node, PatKind, PatNode, Stmt as TreeStmt},
    },
    mir::{BlockId, Callee, Exit, LocalId, Operand, PlaceId, Step, Stmt, Value},
    types::{
        kinds,
        ty::{Arg, TyId, TyKind},
        values::TAG_BITS,
    },
};

/// The two ways from a test, and where they join.
#[derive(Clone, Copy)]
pub struct Branches {
    pub yes: BlockId,
    pub no: BlockId,
    pub done: BlockId,
}

impl Lowering<'_, '_> {
    // ---------------------------------------------------------------------
    // Blocks and statements

    pub fn block(&mut self, stmts: &[TreeStmt], tail: Option<Node>, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        let end = end_of(self.at);
        for &stmt in stmts {
            self.statement(stmt);
        }
        match tail {
            Some(tail) => self.scoped(tail, dest),
            None => self.set_void(dest),
        }
        self.at = end;
        self.pop_to(depth);
    }

    /// `node`, whose temporaries end once it has its value, as those of a part
    /// that may not run do (spec 10.2.6).
    fn scoped(&mut self, node: Node, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        match dest {
            Some(_) => self.write(node, dest),
            None => self.effect(node),
        }
        self.pop_to(depth);
    }

    fn statement(&mut self, stmt: TreeStmt) {
        match stmt {
            TreeStmt::Let { pat, value, otherwise } => {
                self.at = self.tree[pat].span;
                self.declaration(pat, value, otherwise);
            }
            TreeStmt::Expr(node) => {
                self.at = self.tree[node].span;
                self.scoped(node, None);
            }
            TreeStmt::Defer { on_error, binding, body } => {
                let what = Cleanup::Defer { on_error, binding, body };
                self.cleanup.push(Entry { what, kept: false });
            }
        }
    }

    fn declaration(&mut self, pat: PatNode, value: Option<Node>, otherwise: Option<Node>) {
        let depth = self.cleanup.len();
        let Some(value) = value else {
            for name in self.bound_names(pat) {
                let local = self.declare(name);
                self.push(local);
            }
            return;
        };
        let extended = self.extended_borrows(value);
        let before = std::mem::replace(&mut self.extended, extended);
        let locals = match self.tree[pat].kind {
            PatKind::Bind { local, by_ref: None } => {
                let local = self.declare(local);
                let place = self.b.local_place(local);
                self.write(value, Some(place));
                vec![local]
            }
            _ => {
                let place = self.place(value);
                if let Some(otherwise) = otherwise {
                    let (hit, miss) = (self.b.block(), self.b.block());
                    let at = std::mem::replace(&mut self.at, self.tree[value].span);
                    self.test(pat, place, miss, false);
                    self.at = at;
                    self.goto(hit);
                    self.b.begin(miss);
                    self.leave_to(depth, Leaving::Otherwise);
                    let temps = self.cleanup.split_off(depth);
                    self.effect(otherwise);
                    self.cleanup.truncate(depth);
                    self.cleanup.extend(temps);
                    self.b.begin(hit);
                }
                if !self.is_own_temp(place) {
                    self.stmt(Stmt::Use(place));
                }
                self.bind(pat, place)
            }
        };
        self.extended = before;
        self.end_statement(depth);
        for local in locals {
            self.push(local);
        }
    }

    /// The borrows in the initializer `node` whose temporaries live as long as
    /// what it declares: `node` itself, or a field of the literal that it is
    /// (spec 10.2.6).
    fn extended_borrows(&self, node: Node) -> Vec<Node> {
        let tree = self.tree;
        let through = |node: Node| {
            let mut node = node;
            while let Kind::Coerce { how, value } = tree[node].kind
                && (how != Coercion::Never)
            {
                node = value;
            }
            node
        };
        let node = through(node);
        let is_borrow = |node: &Node| matches!(tree[*node].kind, Kind::Borrow { .. });
        match tree[node].kind {
            Kind::Struct(ref fields) => fields
                .iter()
                .map(|&(_, node)| through(node))
                .filter(is_borrow)
                .collect(),
            Kind::Array(ref elems) => elems.iter().map(|&node| through(node)).filter(is_borrow).collect(),
            _ => Some(node).filter(is_borrow).into_iter().collect(),
        }
    }

    // ---------------------------------------------------------------------
    // Branches

    /// Goes to `yes` when `on`, a `bool`, is `true`, and to `no` when it is not.
    pub fn choose(&mut self, on: Operand, yes: BlockId, no: BlockId) {
        let cases = self.b.lists().cases.alloc(&[(1, yes)]);
        self.exit(Exit::Switch { on, cases, otherwise: no });
    }

    pub fn branches(&mut self, on: Operand) -> Branches {
        let branches = Branches {
            yes: self.b.block(),
            no: self.b.block(),
            done: self.b.block(),
        };
        self.choose(on, branches.yes, branches.no);
        branches
    }

    /// `lhs and rhs` when `is_and`, or `lhs or rhs`. The right side runs only
    /// when it decides (spec 9.1.4).
    pub fn either(&mut self, lhs: Node, rhs: Node, is_and: bool, dest: Option<PlaceId>) {
        let place = match dest {
            Some(dest) => dest,
            None => self.scratch(self.tree[lhs].ty),
        };
        // The place may be one that `rhs` can see.
        let first = self.operand(lhs);
        let first = self.settled(first);
        self.set(place, Value::Use(first));
        let (more, done) = (self.b.block(), self.b.block());
        match is_and {
            true => self.choose(first, more, done),
            false => self.choose(first, done, more),
        }
        self.b.begin(more);
        self.scoped(rhs, Some(place));
        self.goto(done);
        self.b.begin(done);
    }

    /// Goes on at `yes` or `no`, by the value of the condition `node`.
    ///
    /// Its temporaries end as soon as it is decided, on each way out. Where a
    /// target keeps more of `cleanup`, they are still there after it.
    fn decide(&mut self, node: Node, yes: Target, no: Target) {
        if !self.b.is_open() {
            return;
        }
        let at = std::mem::replace(&mut self.at, self.tree[node].span);
        stack::deep(|| self.decide_kind(node, yes, no));
        self.at = at;
    }

    fn decide_kind(&mut self, node: Node, yes: Target, no: Target) {
        match self.tree[node].kind {
            Kind::Unary { op: ast::UnOp::Not, operand } => self.decide(operand, no, yes),
            Kind::Binary {
                op: op @ (ast::BinOp::And | ast::BinOp::Or),
                lhs,
                rhs,
            } => {
                let more = self.b.block();
                let kept = Target { block: more, depth: usize::MAX };
                match op {
                    ast::BinOp::And => self.decide(lhs, kept, no),
                    _ => self.decide(lhs, yes, kept),
                }
                self.b.begin(more);
                // The right side is a part that may not run, so its own end
                // with it.
                let depth = self.cleanup.len();
                let inside = |target: Target| Target { depth: target.depth.min(depth), ..target };
                self.decide(rhs, inside(yes), inside(no));
                self.cleanup.truncate(depth);
            }
            Kind::Bool(value) => {
                let target = if value { yes } else { no };
                self.leave_to(target.depth, Leaving::Otherwise);
                self.goto(target.block);
            }
            _ => {
                let on = self.operand(node);
                let len = self.cleanup.len();
                let mut way = |target: Target| match len > target.depth {
                    true => self.b.block(),
                    false => target.block,
                };
                let ways = [(way(yes), yes), (way(no), no)];
                self.choose(on, ways[0].0, ways[1].0);
                for (block, target) in ways {
                    if block != target.block {
                        self.b.begin(block);
                        self.leave_to(target.depth, Leaving::Otherwise);
                        self.goto(target.block);
                    }
                }
            }
        }
    }

    /// The parts of a condition, one after another (spec 9.11.10). When one does
    /// not hold, it goes on at `fail`, with only the first `depth` entries of
    /// `cleanup` left. After it, all hold, and what they bind is there.
    fn conditions(&mut self, parts: &[Cond], fail: BlockId, depth: usize) {
        for &part in parts {
            let next = self.b.block();
            match part {
                Cond::Expr(node) => {
                    let len = self.cleanup.len();
                    let (yes, no) = (Target { block: next, depth: len }, Target { block: fail, depth });
                    self.decide(node, yes, no);
                    self.cleanup.truncate(len);
                    self.b.begin(next);
                }
                Cond::Bind { pat, value } => {
                    self.at = self.tree[value].span;
                    let place = self.place(value);
                    let miss = match self.cleanup.len() > depth {
                        true => self.b.block(),
                        false => fail,
                    };
                    self.test(pat, place, miss, false);
                    self.goto(next);
                    if miss != fail {
                        self.b.begin(miss);
                        self.join(depth, fail);
                    }
                    self.b.begin(next);
                    self.bind_all(pat, place);
                }
            }
        }
    }

    pub fn if_else(&mut self, cond: &[Cond], then: Node, otherwise: Option<Node>, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        let at = self.at;
        let (fail, done) = (self.b.block(), self.b.block());
        self.conditions(cond, fail, depth);
        self.write(then, dest);
        self.join(depth, done);
        self.cleanup.truncate(depth);
        self.b.begin(fail);
        self.at = at;
        match otherwise {
            Some(otherwise) => self.scoped_write(otherwise, dest),
            None => self.set_void(dest),
        }
        self.goto(done);
        self.b.begin(done);
    }

    /// `scoped`, for a value that needs no drop when it has no `dest`.
    pub fn scoped_write(&mut self, node: Node, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        self.write(node, dest);
        self.pop_to(depth);
    }

    // ---------------------------------------------------------------------
    // Loops

    fn enter(&mut self, id: ExprId, on_break: BlockId, on_continue: BlockId, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        self.loops.push(Loop { id, on_break, on_continue, depth, dest });
    }

    pub fn while_loop(&mut self, id: ExprId, cond: &[Cond], body: Node, dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        let at = self.at;
        let (head, done) = (self.b.block(), self.b.block());
        self.goto(head);
        self.b.begin(head);
        self.enter(id, done, head, None);
        self.conditions(cond, done, depth);
        self.write(body, None);
        self.join(depth, head);
        self.cleanup.truncate(depth);
        self.loops.pop();
        self.b.begin(done);
        self.at = at;
        self.set_void(dest);
    }

    pub fn loop_forever(&mut self, id: ExprId, body: Node, dest: Option<PlaceId>) {
        let (head, done) = (self.b.block(), self.b.block());
        self.goto(head);
        self.b.begin(head);
        self.enter(id, done, head, dest);
        self.write(body, None);
        self.goto(head);
        self.loops.pop();
        self.b.begin(done);
    }

    /// The copies of the body of a `comptime for`: `continue` goes to the next, and
    /// `break` behind the last.
    pub fn copies(&mut self, id: ExprId, copies: &[Node], dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        let at = self.at;
        let done = self.b.block();
        for &copy in copies {
            let next = self.b.block();
            self.enter(id, done, next, None);
            self.write(copy, None);
            self.join(depth, next);
            self.cleanup.truncate(depth);
            self.loops.pop();
            self.b.begin(next);
        }
        self.goto(done);
        self.b.begin(done);
        self.at = at;
        self.set_void(dest);
    }

    /// `for pat in iter { body }`, as the loop of spec 9.11.5.
    pub fn for_loop(
        &mut self,
        id: ExprId,
        iter: Node,
        next: FnRef,
        (pat, body): (PatNode, Node),
        dest: Option<PlaceId>,
    ) {
        let outside = self.cleanup.len();
        let at = self.at;
        let iterator = self.temp(iter, false);
        let depth = self.cleanup.len();
        let (head, done) = (self.b.block(), self.b.block());
        self.goto(head);
        self.b.begin(head);
        self.enter(id, done, head, None);

        self.at = self.tree[iter].span;
        let item_ty = self.matched_ty(pat);
        let optional = self.optional(item_ty);
        let item = self.scratch(optional);
        let args = [self.borrow(true, iterator)];
        let args = self.b.lists().operands.alloc(&args);
        let callee = self.b.callee(Callee::Fn(next));
        self.stmt(Stmt::Call { to: item, callee, args });
        self.own(item);
        let (some, none) = (self.b.block(), self.b.block());
        let success = self.outcome_of(optional).success;
        self.test_variant(item, success, some, none);
        self.b.begin(none);
        self.join(depth, done);
        self.b.begin(some);
        let value = self.part(item, Step::Payload(success), item_ty);
        self.at = self.tree[pat].span;
        let locals = self.bind(pat, value);
        self.pop_to(depth);
        for local in locals {
            self.push(local);
        }

        self.at = at;
        self.write(body, None);
        self.join(depth, head);
        self.cleanup.truncate(depth);
        self.loops.pop();
        self.b.begin(done);
        self.at = at;
        self.pop_to(outside);
        self.set_void(dest);
    }

    /// The variants of the optional or the result `ty`.
    pub fn outcome_of(&self, ty: TyId) -> Outcome {
        self.cx
            .outcome(ty)
            .expect("only an optional or a result is asked for its value")
    }

    /// `?of`
    fn optional(&mut self, of: TyId) -> TyId {
        let option = self.cx.db.core_def("Option").expect("an optional is one");
        let args = self.cx.db.types.list_of(&[Arg::Ty(of)]);
        self.cx.intern(TyKind::Named { def: option, args })
    }

    fn loop_at(&self, id: ExprId) -> &Loop {
        match self.loops.iter().rev().find(|around| around.id == id) {
            Some(around) => around,
            None => unreachable!("a jump goes to a loop around it"),
        }
    }

    pub fn break_loop(&mut self, target: ExprId, value: Option<Node>) {
        let &Loop { on_break, depth, dest, .. } = self.loop_at(target);
        if let Some(value) = value {
            match dest {
                Some(_) => self.write(value, dest),
                None => self.effect(value),
            }
        }
        self.join(depth, on_break);
    }

    pub fn continue_loop(&mut self, target: ExprId) {
        let &Loop { on_continue, depth, .. } = self.loop_at(target);
        self.join(depth, on_continue);
    }

    // ---------------------------------------------------------------------
    // Leaving the function

    /// `return value` (spec 10.7.7).
    pub fn return_value(&mut self, value: Option<Node>) {
        let result = self.b.local_place(LocalId::RESULT);
        match value {
            Some(value) => self.write(value, Some(result)),
            None => self.set_void(Some(result)),
        }
        let outcome = match self.has_errdefer() {
            true => self.cx.outcome(self.ty(result)),
            false => None,
        };
        let Some(outcome) = outcome else { return self.leave(Leaving::Otherwise) };
        let known = value.and_then(|value| match self.tree[value].kind {
            Kind::Union { variant, .. } => Some(variant == outcome.failure),
            Kind::Coerce { how: Coercion::Success, .. } => Some(false),
            _ => None,
        });
        match known {
            Some(true) => self.leave(Leaving::Failing),
            Some(false) => self.leave(Leaving::Otherwise),
            None => {
                let (fails, succeeds) = (self.b.block(), self.b.block());
                self.test_variant(result, outcome.failure, fails, succeeds);
                self.b.begin(fails);
                self.leave(Leaving::Failing);
                self.b.begin(succeeds);
                self.leave(Leaving::Otherwise);
            }
        }
    }

    /// Runs all of `cleanup`, and gives the result back.
    fn leave(&mut self, how: Leaving) {
        self.leave_to(0, how);
        self.exit(Exit::Return);
    }

    /// `try value` (spec 9.13.2). `failure` is what is returned when there is no
    /// success value.
    pub fn try_value(&mut self, value: Node, failure: Node, dest: Option<PlaceId>) {
        let Owned { place, depth } = self.owned(value);
        let outcome = self.outcome_of(self.ty(place));
        let (found, failed) = (self.b.block(), self.b.block());
        self.test_variant(place, outcome.success, found, failed);

        self.b.begin(failed);
        self.shared.insert(value, place);
        let result = self.b.local_place(LocalId::RESULT);
        self.write(failure, Some(result));
        self.shared.remove(&value);
        self.leave(Leaving::Failing);

        self.b.begin(found);
        self.take_payload(place, outcome.success, outcome.value, dest);
        self.pop_to(depth);
    }

    /// The error in the value of the `try` that `node` is the failure of.
    pub fn failure_place(&mut self, value: Node, ty: TyId) -> PlaceId {
        let place = self.place(value);
        let failure = self.outcome_of(self.ty(place)).failure;
        self.part(place, Step::Payload(failure), ty)
    }

    /// Reads the payload of the variant `index` in `place` into `dest`.
    fn take_payload(&mut self, place: PlaceId, index: u32, ty: TyId, dest: Option<PlaceId>) {
        if let Some(dest) = dest {
            let payload = self.part(place, Step::Payload(index), ty);
            let payload = self.read(payload);
            self.set(dest, Value::Use(payload));
        }
    }

    /// `value catch |binding| handler` (spec 9.13.3).
    pub fn catch(&mut self, value: Node, binding: Option<PatNode>, handler: Node, dest: Option<PlaceId>) {
        let Owned { place, depth } = self.owned(value);
        let outcome = self.outcome_of(self.ty(place));
        let (found, failed, done) = (self.b.block(), self.b.block(), self.b.block());
        self.test_variant(place, outcome.success, found, failed);

        self.b.begin(found);
        self.take_payload(place, outcome.success, outcome.value, dest);
        self.join(depth, done);

        self.b.begin(failed);
        let inside = self.cleanup.len();
        if let (Some(binding), Some(error)) = (binding, outcome.error) {
            let error = self.part(place, Step::Payload(outcome.failure), error);
            self.bind_all(binding, error);
        }
        self.write(handler, dest);
        self.pop_to(inside);
        self.join(depth, done);
        self.cleanup.truncate(depth);
        self.b.begin(done);
    }

    /// `base?.body` (spec 9.10.3), where `body` reads the value as
    /// `OptValue(base)`.
    pub fn chain(&mut self, base: Node, body: Node, dest: Option<PlaceId>) {
        // A body that moves the value moves the whole optional, on both ways.
        let Owned { place, depth } = match self.moves_value(base, body) {
            true => self.owned(base),
            false => {
                let place = self.place(base);
                Owned { place, depth: self.cleanup.len() }
            }
        };
        let outcome = self.outcome_of(self.ty(place));
        let (found, missing, done) = (self.b.block(), self.b.block(), self.b.block());
        self.test_variant(place, outcome.success, found, missing);

        self.b.begin(missing);
        self.set_none(dest, outcome.failure);
        self.join(depth, done);

        self.b.begin(found);
        let inside = self.cleanup.len();
        // Until the value is used, what runs in between may not change it (spec
        // 9.10.5).
        let runs = matches!(self.tree[body].kind, Kind::Call { ref args, .. } if args.len() > 1);
        let guards = match runs {
            true => self.guard_borrows(place),
            false => Vec::new(),
        };
        self.chained.push((base, guards));
        self.shared.insert(base, place);
        let value = self.operand(body);
        self.shared.remove(&base);
        self.chained.pop();
        if let Some(dest) = dest {
            self.set(dest, Value::Variant { index: outcome.success, payload: value });
        }
        self.pop_to(inside);
        self.join(depth, done);
        self.cleanup.truncate(depth);
        self.b.begin(done);
    }

    /// Whether `body` moves the value in the optional `base`, or a part of it.
    fn moves_value(&mut self, base: Node, body: Node) -> bool {
        let tree = self.tree;
        let read = match tree[body].kind {
            Kind::Call { ref args, .. } => args.first().copied(),
            _ => Some(body),
        };
        let mut node = match read {
            Some(node) if !self.cx.is_copy(tree[node].ty) => node,
            _ => return false,
        };
        loop {
            node = match tree[node].kind {
                Kind::OptValue(own) => return own == base,
                Kind::Field { base, .. } | Kind::Payload { base, .. } => base,
                _ => return false,
            };
        }
    }

    /// `u.f` of a tagged union, read as an optional (spec 9.7.3).
    pub fn payload(&mut self, base: Node, variant: u32, dest: Option<PlaceId>) {
        let ty = self.payload_ty(self.tree[base].ty, variant);
        let Owned { place, depth } = match self.cx.is_copy(ty) {
            true => {
                let place = self.place(base);
                Owned { place, depth: self.cleanup.len() }
            }
            false => self.owned(base),
        };
        self.when_active(place, variant, depth, dest, |this| {
            let payload = this.part(place, Step::Payload(variant), ty);
            this.read(payload)
        });
    }

    /// `&u.f` or `&mut u.f`, as an optional.
    pub fn payload_ref(&mut self, mutable: bool, base: Node, variant: u32, ty: TyId, dest: Option<PlaceId>) {
        debug_assert!(self.cx.outcome(ty).is_some(), "it is an optional");
        let of = self.payload_ty(self.tree[base].ty, variant);
        let place = self.place(base);
        let depth = self.cleanup.len();
        self.when_active(place, variant, depth, dest, |this| {
            let payload = this.part(place, Step::Payload(variant), of);
            this.borrow(mutable, payload)
        });
    }

    /// What `value` gives as an optional when the union in `place` holds
    /// `variant`, and `.none` when not.
    fn when_active(
        &mut self,
        place: PlaceId,
        variant: u32,
        depth: usize,
        dest: Option<PlaceId>,
        value: impl FnOnce(&mut Self) -> Operand,
    ) {
        let (yes, no, done) = (self.b.block(), self.b.block(), self.b.block());
        self.test_variant(place, variant, yes, no);
        let outcome = dest.and_then(|dest| self.cx.outcome(self.ty(dest)));
        self.b.begin(yes);
        let payload = value(self);
        if let (Some(dest), Some(outcome)) = (dest, outcome) {
            self.set(dest, Value::Variant { index: outcome.success, payload });
        }
        self.join(depth, done);
        self.b.begin(no);
        if let Some(outcome) = outcome {
            self.set_none(dest, outcome.failure);
        }
        self.join(depth, done);
        self.cleanup.truncate(depth);
        self.b.begin(done);
    }

    // ---------------------------------------------------------------------
    // Tags

    /// The type of the tag of the union `ty`.
    pub fn tag_ty(&mut self, ty: TyId) -> TyId {
        let declared = match self.cx.db.types.kind(ty) {
            TyKind::Named { def, .. } => self.cx.db.fields(def).backing,
            _ => None,
        };
        let bits = TAG_BITS as u8;
        declared.unwrap_or_else(|| self.cx.intern(TyKind::Int { signed: false, bits }))
    }

    /// The value of the tag of the union `ty` when it holds `variant`.
    pub fn tag_value(&mut self, ty: TyId, variant: u32) -> i128 {
        match self.cx.db.types.kind(ty) {
            TyKind::Named { def, .. } => self.cx.db.fields(def).tags[variant as usize],
            _ => variant.into(),
        }
    }

    /// How many variants the union `ty` has. `None` for an open one, which may
    /// hold none of them.
    pub fn variants(&mut self, ty: TyId) -> Option<usize> {
        match self.cx.db.types.kind(ty) {
            TyKind::Named { def, .. } => {
                let fields = self.cx.db.fields(def);
                (!fields.open).then_some(fields.fields.len())
            }
            TyKind::Record { fields, .. } => Some(fields.len()),
            _ => None,
        }
    }

    pub fn payload_ty(&mut self, ty: TyId, variant: u32) -> TyId {
        let held = kinds::held_by_value(self.cx.db, self.cx.env, ty);
        held[variant as usize]
    }

    /// The tag of the union in `place`.
    pub fn tag(&mut self, place: PlaceId) -> Operand {
        let ty = self.tag_ty(self.ty(place));
        Operand::Copy(self.hold(Value::Tag(place), ty))
    }

    /// Goes to `yes` when the union in `place` holds `variant`, and to `no` when
    /// not.
    pub fn test_variant(&mut self, place: PlaceId, variant: u32, yes: BlockId, no: BlockId) {
        let ty = self.ty(place);
        if self.variants(ty) == Some(1) {
            return self.goto(yes);
        }
        let on = self.tag(place);
        let value = self.tag_value(ty, variant);
        let cases = self.b.lists().cases.alloc(&[(value, yes)]);
        self.exit(Exit::Switch { on, cases, otherwise: no });
    }

    // ---------------------------------------------------------------------
    // Match

    /// Borrows what is matched, `place` and each pointer that it is reached
    /// through, until an arm is chosen, so that a guard changes neither (spec
    /// 10.11.12). The borrows are used once it is.
    fn guard_borrows(&mut self, place: PlaceId) -> Vec<PlaceId> {
        let mut places = vec![place];
        let mut part = self.b.body()[place];
        while let Some(parent) = part.parent {
            if part.step == Step::Deref {
                places.push(parent);
            }
            part = self.b.body()[parent];
        }
        for place in &mut places {
            *place = self.with_address(*place);
            let ty = self.cx.reference(false, self.ty(*place));
            let borrow = Value::Borrow { mutable: false, place: *place, only: List::EMPTY };
            *place = self.hold(borrow, ty);
        }
        places
    }

    pub fn use_all(&mut self, places: &[PlaceId]) {
        for &place in places {
            self.stmt(Stmt::Use(place));
        }
    }

    /// `match` tests its arms in order. When several test the same tag or
    /// number, the first test goes straight to the first arm that takes it.
    pub fn match_arms(&mut self, scrutinee: Node, arms: &[Arm], dest: Option<PlaceId>) {
        let depth = self.cleanup.len();
        let at = self.at;
        let place = self.place(scrutinee);
        self.at = self.tree[scrutinee].span;
        let has_guard = arms.iter().any(|arm| arm.guard.is_some());
        let guards = match has_guard {
            true => self.guard_borrows(place),
            false => Vec::new(),
        };
        let done = self.b.block();
        // `tests[k]` tests all of the `k`th arm, and the last is reached by no
        // value. `inside[k]` tests what is left once its tag or number is known.
        let mut tests: Vec<BlockId> = Vec::with_capacity(arms.len() + 1);
        for _ in 0..=arms.len() {
            tests.push(self.b.block());
        }
        let inside = self.switch_arms(place, arms, &tests);
        for (index, arm) in arms.iter().enumerate() {
            self.at = self.tree[scrutinee].span;
            let is_guarded = arm.guard.is_some();
            let miss = tests[index + 1];
            if (index > 0) || inside.is_some() {
                self.b.begin(tests[index]);
            }
            match &inside {
                Some(inside) => {
                    self.test_head(arm.pat, place, miss);
                    self.goto(inside[index]);
                    self.b.begin(inside[index]);
                    self.test_inside(arm.pat, place, miss, is_guarded);
                }
                None => self.test(arm.pat, place, miss, is_guarded),
            }
            if let Some(guard) = arm.guard {
                self.name_parts(arm.pat, place);
                let chosen = self.b.block();
                let depth = self.cleanup.len();
                self.decide(guard, Target { block: chosen, depth }, Target { block: miss, depth });
                self.b.begin(chosen);
            }
            self.use_all(&guards);
            let inner = self.cleanup.len();
            self.bind_all(arm.pat, place);
            self.scoped_write(arm.body, dest);
            self.at = end_of(at);
            self.pop_to(inner);
            self.join(depth, done);
        }
        if !arms.is_empty() {
            self.b.begin(tests[arms.len()]);
        }
        self.exit(Exit::Unreachable);
        self.cleanup.truncate(depth);
        self.b.begin(done);
        self.at = at;
    }
}
