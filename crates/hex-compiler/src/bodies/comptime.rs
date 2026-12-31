//! `comptime if` and `comptime match` (spec 7.5), the values that they are decided
//! by, and what code that runs at compile time asks of types.
//!
//! What decides one is computed while the body is checked, as a constant of its
//! own (`Checker::value`), and then only the branch that is taken is checked.
//! When it depends on parameters of the body, none is: the expression is left as a
//! `Kind::Varying`, and it is decided in each instance, which has the arguments for
//! those parameters filled in (`instance`). A type among them needs `Reflect`,
//! since the code in a branch then sees what it is (spec 7.2.5).

use hex_syntax::{
    ast::{self, BinOp, Block, ExprId, ExprKind, ItemKind, PatId, SetPart},
    fx::HashMap,
    index::Idx,
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Outside, Want,
    copies::copied_arm,
    tree::{Arm, Deciding, FnRef, Kind, Later, Local, Names, Node, Stands, Stmt, Varying},
};
use crate::{
    blocks::Blocks,
    db::Db,
    diagnostics::{Diagnostic, Reported},
    eval::DataId,
    mir::{Callee, ConstKind, instance::Code},
    resolve::{DefId, DefKind, LocalId, PatRes},
    types::{
        kinds, traits,
        ty::{Arg, Bounds, GenericId, TyId, TyKind},
    },
};

impl Checker<'_> {
    /// The value that `f` gives a node for, computed on its own. It may name only
    /// what is declared within `span`. `None` when it has an error, which is
    /// reported.
    pub fn value(&mut self, span: Span, f: impl FnOnce(&mut Checker) -> Node) -> Option<FnRef> {
        // What it declares is of its own body.
        self.skip(span);
        self.value_apart(span, f)
    }

    /// `value` of only some of `span`, the rest of which is checked here.
    fn value_apart(&mut self, span: Span, f: impl FnOnce(&mut Checker) -> Node) -> Option<FnRef> {
        let def = self.db.make_value(self.def, span);
        let own = self.names_in(span);
        let outside = Outside {
            part: span,
            names: self.names.clone(),
            locals: std::mem::take(&mut self.body.locals),
            table: std::mem::take(&mut self.table),
            inside: std::mem::take(&mut self.inside),
            around: self.outside.take(),
        };
        let env = self.env;
        let around = self.db.solver.enter_body(env);
        let mut inner = Checker::new(self.db, def);
        inner.scopes = self.scopes.clone();
        inner.names = self.names.clone();
        for name in own {
            let local = inner.declare(name);
            Names::make_mut(&mut inner.names).insert(name, Stands::Local(local));
        }
        inner.in_unsafe = self.in_unsafe;
        inner.in_comptime = true;
        inner.outside = Some(Box::new(outside));
        inner.at = self.at;
        inner.in_typeof = self.in_typeof;
        let root = f(&mut inner);
        inner.body.root = Some(root);
        inner.body.ret = inner.body[root].ty;
        inner.body.result = inner.body.ret;
        inner.finish();
        let Checker { mut body, outside, .. } = inner;
        if let Some(outside) = outside {
            let Outside { locals, table, inside, around, .. } = *outside;
            self.body.locals = locals;
            self.table = table;
            self.inside = inside;
            self.outside = around;
        }
        self.db.solver.enter_body(around);
        let has_error = Reported::earlier(&body.diagnostics).is_some();
        // Its messages are those of this body.
        self.body.diagnostics.append(&mut body.diagnostics);
        if has_error {
            return None;
        }
        let is_varying = !body.varying.is_empty();
        self.db.set_value(def, body);
        if !is_varying {
            let lowered = self.db.mir(def);
            self.body.diagnostics.extend_from_slice(&lowered.diagnostics);
            if lowered.body.is_none() || !lowered.diagnostics.is_empty() {
                return None;
            }
        }
        let args = self.db.erased_member_args(self.def);
        Some(self.db.settled(FnRef { def, args }).0)
    }

    /// Whether a value that was computed depends on a parameter.
    pub fn is_open(&self, of: FnRef) -> bool {
        self.db
            .types
            .list(of.args)
            .iter()
            .any(|&arg| self.db.types.has_params(arg))
    }

    /// The parameters that `deciding` depends on, whose values are settled.
    pub fn open_in(&mut self, deciding: &mut Deciding) -> Vec<u32> {
        let mut on = Vec::new();
        for of in deciding.values() {
            let (settled, own) = self.db.settled(*of);
            *of = settled;
            on.extend(own);
        }
        on.sort_unstable();
        on.dedup();
        on
    }

    /// The data of the value `of`, which depends on no parameter.
    pub fn computed(&mut self, of: FnRef) -> Option<DataId> {
        self.db.value_of(Code::Fn(of))
    }

    /// The `usize` of the program that `data` is
    fn index_in(&self, data: DataId) -> usize {
        let size = self.db.target().word_bytes() as usize;
        self.db.data(data).number(0, size).expect("it is a `usize`") as usize
    }

    fn is_true(&mut self, of: FnRef) -> Option<bool> {
        let data = self.computed(of)?;
        Some(self.db.data(data).bytes()[0] != 0)
    }

    /// Nothing in `span` is checked here, so what it declares needs no type.
    pub fn skip(&mut self, span: Span) {
        let void = self.void();
        for local in self.declared_in(span) {
            self.body.locals[local.index()].ty = void;
        }
    }

    /// What decides `expr` was computed on its own, with all that it declares.
    pub fn skip_decided(&mut self, expr: ExprId) {
        let parsed = self.parsed.clone();
        match parsed.ast[expr].kind {
            ExprKind::If { cond, .. } => {
                for cond in parsed.ast.list(cond) {
                    if let ast::Cond::Expr(cond) = *cond {
                        self.skip(self.span(cond));
                    }
                }
            }
            ExprKind::Match { scrutinee: by, .. } | ExprKind::For { iter: by, .. } => self.skip(self.span(by)),
            _ => {}
        }
    }

    /// The locals of the body that `span` declares.
    pub fn declared_in(&self, span: Span) -> Vec<LocalId> {
        let names = self.names_in(span).into_iter();
        let locals = names.filter_map(|name| match self.stands_for(name) {
            Stands::Local(local) => Some(local),
            Stands::Value(_) | Stands::Failed(_) => None,
        });
        locals.collect()
    }

    /// The names that `span` declares, as the source counts them.
    pub fn names_in(&self, span: Span) -> Vec<LocalId> {
        let locals = self.res.locals.iter().enumerate();
        let own = locals.filter(|(_, local)| within(local.name.span, span));
        own.map(|(index, _)| Idx::from_index(index)).collect()
    }

    /// Leaves `expr` to be checked in each instance, by what `deciding` gives there,
    /// which depends on the parameters `on`. Its type is `ty`, the one that is expected
    /// of it, or `void` without one.
    pub fn vary(&mut self, expr: ExprId, deciding: Deciding, on: Vec<u32>, ty: Option<TyId>, span: Span) -> Node {
        debug_assert!(!on.is_empty(), "it is decided here");
        self.skip(span);
        // What decides it is written in a small part of it.
        let mut own = deciding;
        let by = own.values().first().map(|by| by.def);
        let at = by.map_or(span, |by| self.db.def_span(by));
        if !self.may_look_at(&on, at) {
            return self.failed_here(span);
        }
        let on = self.filled_in();
        let is_expected = ty.is_some();
        let ty = ty.unwrap_or_else(|| self.void());
        let index = self.body.varying.len() as u32;
        let node = self.node(Kind::Varying(index), ty, span);
        self.body.varying.push(Varying {
            node,
            expr,
            is_expected,
            is_unused: false,
            deciding,
            on,
            names: self.names.clone(),
            scopes: self.scopes.clone(),
            in_unsafe: self.in_unsafe,
            in_comptime: self.in_comptime,
            in_closure: self.in_closure,
            around: self.around.last().map(|around| around.ret),
            loops: self.loops.keys().copied().collect(),
        });
        node
    }

    /// The parameters that are filled in wherever one is: all but the types that nothing
    /// may look at, which stay what their bounds say (spec 7.2.5).
    fn filled_in(&mut self) -> Vec<u32> {
        let own = self.db.member_args(self.def);
        let reflect = self.db.core_def("Reflect");
        let mut on = Vec::with_capacity(own.len());
        for index in 0..own.len() {
            let is_filled = match (self.db.types.at(own, index), reflect) {
                (Arg::Ty(ty), Some(reflect)) => {
                    let is_open = self.db.types.has_params(Arg::Ty(ty));
                    is_open && (traits::solve(self.db, self.env, reflect, List::EMPTY, ty).truth() == Some(true))
                }
                (arg @ Arg::Value(_), _) => self.db.types.has_params(arg),
                _ => false,
            };
            if is_filled {
                on.push(index as u32);
            }
        }
        on
    }

    /// Whether each type among the parameters `on` has the bound `Reflect`, which is
    /// reported at `span` when not.
    fn may_look_at(&mut self, on: &[u32], span: Span) -> bool {
        let Some(reflect) = self.db.core_def("Reflect") else { return true };
        let own = self.db.member_args(self.def);
        for &index in on {
            let Arg::Ty(param) = self.db.types.at(own, index as usize) else { continue };
            if traits::solve(self.db, self.env, reflect, List::EMPTY, param).truth() != Some(true) {
                let param = self.show(param);
                self.error(span, BodyErrorKind::NeedsReflect { param });
                return false;
            }
        }
        true
    }

    // ---------------------------------------------------------------------
    // `comptime if`

    /// `expr`, a `comptime` before the `if` or `match` that is `operand`.
    pub fn chosen(&mut self, expr: ExprId, operand: ExprId, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let deciding = match parsed.ast[operand].kind {
            ExprKind::If { cond, .. } => self.condition(cond, span).map(Deciding::If),
            ExprKind::Match { scrutinee, arms } => self.matching(scrutinee, arms, span),
            _ => None,
        };
        let Some(mut deciding) = deciding else {
            self.skip(span);
            return self.failed_here(span);
        };
        let on = self.open_in(&mut deciding);
        if on.is_empty() {
            return self.taken(operand, deciding, want, span);
        }
        // Its type is what is expected, since its branches are not looked at.
        let is_if = matches!(parsed.ast[operand].kind, ExprKind::If { otherwise: None, .. });
        let ty = match is_if {
            true => Some(self.void()),
            false => want.ty(),
        };
        self.vary(expr, deciding, on, ty, span)
    }

    /// What `operand` is by `deciding`, whose values depend on no parameter.
    pub fn taken(&mut self, operand: ExprId, deciding: Deciding, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        match (deciding, parsed.ast[operand].kind) {
            (Deciding::If(by), ExprKind::If { then, otherwise, .. }) => {
                let Some(is_then) = self.is_true(by) else {
                    self.skip(span);
                    return self.failed_here(span);
                };
                self.branch_taken(is_then, &then, otherwise, want, span)
            }
            (Deciding::Match { matched, arm }, ExprKind::Match { arms, .. }) => {
                self.arm_taken(matched, arm, arms, want, span)
            }
            (Deciding::For(items), ExprKind::For { pat, body, .. }) => self.copied(operand, items, pat, &body, span),
            _ => unreachable!("each is decided by its own"),
        }
    }

    /// The condition of a `comptime if`.
    fn condition(&mut self, cond: List<ast::Cond>, span: Span) -> Option<FnRef> {
        let parsed = self.parsed.clone();
        let &[ast::Cond::Expr(cond)] = parsed.ast.list(cond) else {
            self.error(span, BodyErrorKind::ComptimeCondition);
            return None;
        };
        let at = self.span(cond);
        self.value(at, |inner| {
            let ty = inner.bool();
            inner.expr(cond, Want::To(ty))
        })
    }

    fn branch_taken(&mut self, is_then: bool, then: &Block, otherwise: Option<ExprId>, want: Want, span: Span) -> Node {
        let void = self.void();
        // Without an `else` it has no value, as at run time.
        let want = if otherwise.is_none() { Want::To(void) } else { want };
        if is_then {
            if let Some(otherwise) = otherwise {
                self.skip(self.span(otherwise));
            }
            return self.block(then, false, want);
        }
        self.skip(then.span);
        let Some(otherwise) = otherwise else { return self.node(Kind::Void, void, span) };
        let at = self.span(otherwise);
        match self.parsed.ast[otherwise].kind {
            // An `else if` is `comptime` too.
            ExprKind::If { cond, then, otherwise: last } => {
                let Some(by) = self.condition(cond, at) else {
                    self.skip(at);
                    return self.failed_here(at);
                };
                let mut deciding = Deciding::If(by);
                let on = self.open_in(&mut deciding);
                if !on.is_empty() {
                    let ty = if last.is_none() { Some(void) } else { want.ty() };
                    return self.vary(otherwise, deciding, on, ty, at);
                }
                match self.is_true(by) {
                    Some(is_then) => self.branch_taken(is_then, &then, last, want, at),
                    None => {
                        self.skip(at);
                        self.failed_here(at)
                    }
                }
            }
            _ => self.expr(otherwise, want),
        }
    }

    // ---------------------------------------------------------------------
    // `comptime match`

    /// The value that a `comptime match` matches, and the number of the arm that
    /// does. Every pattern and every guard is checked for it, as at run time.
    fn matching(&mut self, scrutinee: ExprId, arms: List<ast::MatchArm>, span: Span) -> Option<Deciding> {
        let parsed = self.parsed.clone();
        let at = self.span(scrutinee);
        let matched = self.value(at, |inner| inner.expr(scrutinee, Want::Nothing))?;
        for arm in parsed.ast.list(arms) {
            let around = parsed.ast[arm.pat].span;
            if copied_arm(&parsed.ast, arm.pat).is_some() {
                self.error(around, BodyErrorKind::ComptimePatternHere);
                return None;
            }
            for local in self.names_in(around) {
                let local = self.res.locals[local.index()];
                if local.mutable {
                    self.error(local.name.span, BodyErrorKind::ComptimeMut);
                    return None;
                }
            }
        }
        let arm = self.value_apart(span, |inner| {
            // It is computed already, with what it declares.
            inner.skip(at);
            let value = inner.constant_use(matched, at);
            let number = inner.usize();
            let mut out = Vec::with_capacity(arms.len());
            for (index, arm) in parsed.ast.list(arms).iter().enumerate() {
                let pat = inner.matched(arm.pat, value);
                let bool_ty = inner.bool();
                let guard = arm.guard.map(|guard| inner.expr(guard, Want::To(bool_ty)));
                let at = parsed.ast[arm.body].span;
                inner.skip(at);
                let body = inner.node(Kind::Int(index as i128), number, at);
                out.push(Arm { pat, guard, body });
            }
            let node = inner.node(Kind::Match { scrutinee: value, arms: out }, number, span);
            inner.after.matches.push(node);
            node
        })?;
        Some(Deciding::Match { matched, arm })
    }

    fn arm_taken(&mut self, matched: FnRef, arm: FnRef, arms: List<ast::MatchArm>, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let Some(data) = self.computed(arm) else {
            self.skip(span);
            return self.failed_here(span);
        };
        let index = self.index_in(data);
        let arms = parsed.ast.list(arms);
        for (other, arm) in arms.iter().enumerate() {
            // The names of its pattern are values from here on, and no locals.
            self.skip(parsed.ast[arm.pat].span);
            if let Some(guard) = arm.guard {
                self.skip(parsed.ast[guard].span);
            }
            if other != index {
                self.skip(parsed.ast[arm.body].span);
            }
        }
        let arm = arms[index];
        let around = self.names.clone();
        let node = match self.stand_for(arm.pat, matched) {
            true => self.expr(arm.body, want),
            false => {
                self.skip(parsed.ast[arm.body].span);
                self.failed_here(span)
            }
        };
        self.names = around;
        node
    }

    /// Has each name in `pat`, which matches the value `matched`, stand for what it is bound to
    /// in it. `false` when that has an error, which is reported.
    fn stand_for(&mut self, pat: PatId, matched: FnRef) -> bool {
        let at = self.parsed.ast[pat].span;
        let mut names = self.names.clone();
        for name in self.names_in(at) {
            let value = self.value(at, |inner| {
                let value = inner.constant_use(matched, at);
                let pat = inner.matched(pat, value);
                let local = inner.local(name);
                let Local { ty, name, .. } = inner.body.locals[local.index()];
                let body = inner.node(Kind::Local(local), ty, name.span);
                let arms = vec![Arm { pat, guard: None, body }];
                inner.node(Kind::Match { scrutinee: value, arms }, ty, at)
            });
            let Some(value) = value else { return false };
            self.name_value(&mut names, name, value);
        }
        self.names = names;
        true
    }

    /// Has `name` stand for `value` in `names`. The value is shown by the name where nothing
    /// else is known of it.
    fn name_value(&mut self, names: &mut Names, name: LocalId, value: FnRef) {
        self.db.defs[value.def.index()].name = Some(self.res.locals[name.index()].name);
        Names::make_mut(names).insert(name, Stands::Value(value));
    }

    // ---------------------------------------------------------------------
    // `comptime` declarations

    /// `comptime pat: ty = value;` (spec 7.5.10). From here on the names in `pat` stand for
    /// what they are bound to. Gives a node for one with an error, and for one that depends
    /// on parameters, since each instance computes it, whether or not a name is used.
    pub fn comptime_decl(&mut self, pat: PatId, ty: Option<ExprId>, value: ExprId, span: Span) -> Option<Node> {
        match self.declared_value(pat, ty, value) {
            Some(found) if self.is_open(found) => {
                let node = self.constant_use(found, span);
                let void = self.void();
                let kind = Kind::Block { stmts: vec![Stmt::Expr(node)], tail: None };
                let node = self.node(kind, void, span);
                Some(self.node(Kind::Comptime(node), void, span))
            }
            Some(found) if self.computed(found).is_some() => None,
            _ => {
                self.skip(span);
                let reported = self.failed_already(span);
                let mut names = self.names.clone();
                for name in self.names_in(self.parsed.ast[pat].span) {
                    Names::make_mut(&mut names).insert(name, Stands::Failed(reported));
                }
                self.names = names;
                Some(self.failed_here(span))
            }
        }
    }

    fn declared_value(&mut self, pat: PatId, ty: Option<ExprId>, value: ExprId) -> Option<FnRef> {
        let parsed = self.parsed.clone();
        let (at, own) = (parsed.ast[pat].span, self.span(value));
        if copied_arm(&parsed.ast, pat).is_some() {
            self.error(at, BodyErrorKind::ComptimePatternHere);
            return None;
        }
        let whole = ty.map_or(own, |ty| self.span(ty).to(own));
        let found = self.value(whole, |inner| {
            let want = ty.map_or(Want::Nothing, |ty| Want::To(inner.written_ty(ty).0));
            inner.expr(value, want)
        })?;
        if let (ast::PatKind::Bind { .. }, Some(&PatRes::Binding(name))) =
            (parsed.ast[pat].kind, self.res.pats.get(&pat))
        {
            self.skip(at);
            let mut names = self.names.clone();
            self.name_value(&mut names, name, found);
            self.names = names;
            return Some(found);
        }
        // It has to match whatever the value is, as that of any declaration does.
        self.value(at, |inner| {
            let value = inner.constant_use(found, at);
            let pat = inner.matched(pat, value);
            inner.after.irrefutable.push(pat);
            let void = inner.void();
            let stmts = vec![Stmt::Let { pat, value: Some(value), otherwise: None }];
            inner.node(Kind::Block { stmts, tail: None }, void, at)
        })?;
        self.skip(at);
        self.stand_for(pat, found).then_some(found)
    }

    // ---------------------------------------------------------------------
    // Types

    /// `lhs == rhs` or `lhs != rhs` for two types (spec 9.4.2).
    pub fn same_type(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let type_ty = self.type_ty();
        let lhs = self.expr(lhs, Want::To(type_ty));
        let rhs = self.expr(rhs, Want::To(type_ty));
        if let Some(failed) = self.failed_operand(&[lhs, rhs], span) {
            return failed;
        }
        self.compared_types(op, lhs, rhs, span)
    }

    /// `op` on the types `lhs` and `rhs`.
    pub fn compared_types(&mut self, op: BinOp, lhs: Node, rhs: Node, span: Span) -> Node {
        for operand in [lhs, rhs] {
            if let Kind::Type(ty) = self.body[operand].kind {
                self.looks_at(ty, self.body[operand].span);
            }
        }
        let ty = self.bool();
        self.node(Kind::Binary { op, lhs, rhs }, ty, span)
    }

    /// The type of every type value.
    pub fn type_ty(&mut self) -> TyId {
        self.intern(TyKind::Type(Bounds::default()))
    }

    /// The type that `expr` is, as a value.
    pub fn type_value(&mut self, expr: ExprId) -> Node {
        if !self.in_comptime || !self.lower(|lower| lower.is_type_expr(expr)) {
            return self.not_a_value(expr);
        }
        let span = self.span(expr);
        let ty = self.lower(|lower| lower.ty(expr));
        let ty = self.db.types.as_value(ty);
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let type_ty = self.type_ty();
        self.node(Kind::Type(ty), type_ty, span)
    }

    /// `subject is constraint` (spec 7.3.1).
    pub fn satisfies(&mut self, subject: ExprId, set: List<SetPart>, span: Span) -> Node {
        let [SetPart::One(constraint)] = *self.parsed.clone().ast.list(set) else {
            unreachable!("any other makes a pattern type");
        };
        // A type that the code computes is asked about when it runs.
        let mut later = Vec::new();
        let ty = match self.is_later(subject) {
            true => match self.type_arg(subject, 0, &mut later) {
                Some(_) => self.void(),
                None => return self.failed_here(span),
            },
            false => self.asked_ty(subject),
        };
        let bounds = self.lower(|lower| lower.constraint(constraint));
        let Some(bounds) = bounds.filter(|_| !self.is_error(ty)) else { return self.failed_here(span) };
        if !bounds.outlives.is_empty() {
            return self.fail(self.span(constraint), BodyErrorKind::OriginAsked);
        }
        let bounds = self.intern(TyKind::Type(Bounds { outlives: List::EMPTY, ..bounds }));
        let bounds = self.db.types.erase(bounds);
        // An impl for some arguments alone would tell what they are.
        let mut parts = Vec::new();
        self.db
            .types
            .each_ty_part(self.db.types.kind(bounds), &mut |part| parts.push(part));
        for part in parts {
            self.looks_at(part, self.span(constraint));
        }
        let bool_ty = self.bool();
        let kind = match later[..] {
            [(_, node)] => Kind::Later {
                what: Later::Satisfies { bounds },
                args: vec![node],
            },
            _ => Kind::Satisfies { ty, bounds },
        };
        self.node(kind, bool_ty, span)
    }

    /// The type that `expr` is, for code that asks what it is. No value of it is had,
    /// so it may have no size.
    pub fn asked_ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.lower(|lower| lower.ty(expr));
        let ty = self.db.types.erase(ty);
        self.looks_at(ty, self.span(expr));
        ty
    }

    /// Code that looks at what `ty` is needs `Reflect` of it when it has a
    /// parameter in it (spec 7.2.7).
    pub fn looks_at(&mut self, ty: TyId, span: Span) {
        if !self.db.types.has_params(Arg::Ty(ty)) {
            return;
        }
        if let Some(reflect) = self.db.core_def("Reflect") {
            self.implements(ty, reflect, List::EMPTY, span);
        }
    }

    /// `@error(message)` (spec 7.7.24).
    pub fn error_call(&mut self, message: ExprId, span: Span) -> Node {
        let at = self.span(message);
        let Some(text) = self.known_text(message) else { return self.failed_here(span) };
        if self.is_open(text) {
            return self.fail(at, BodyErrorKind::ErrorDepends);
        }
        match self.computed(text) {
            Some(data) => {
                let text = self.db.text_at(data.into());
                self.fail(span, BodyErrorKind::Written { text });
                let never = self.never();
                self.node(Kind::Error, never, span)
            }
            None => self.failed_here(span),
        }
    }

    /// The text `expr`, which is known at compile time. `None` when it has an error.
    fn known_text(&mut self, expr: ExprId) -> Option<FnRef> {
        self.value(self.span(expr), |inner| {
            let ty = inner.intern(TyKind::Str);
            let ty = inner.reference(false, ty);
            inner.expr(expr, Want::To(ty))
        })
    }

    /// `@embed(path)`: the bytes of a file, whose path is relative to the one that the
    /// call is in (spec 7.7.33).
    pub fn embed_file(&mut self, expr: ExprId, path: ExprId, span: Span) -> Node {
        let byte = self.intern(TyKind::Int { signed: false, bits: 8 });
        let bytes = self.intern(TyKind::Slice(byte));
        let ty = self.reference(false, bytes);
        let Some(text) = self.known_text(path) else { return self.failed_here(span) };
        if self.is_open(text) {
            let on = self.db.settled(text).1;
            return self.vary(expr, Deciding::Again, on, Some(ty), span);
        }
        let Some(text) = self.computed(text) else { return self.failed_here(span) };
        let text = self.db.text_at(text.into());
        let own = self.db.types.erase(ty);
        match self.db.embedded(self.file, &text, own) {
            Some(data) => {
                let of = self.db.constant_of(data);
                self.node(Kind::Const(of), ty, span)
            }
            None => self.fail(self.span(path), BodyErrorKind::NoFile { path: text }),
        }
    }
}

/// The first branch or arm of `expr`, when it is an `if` or a `match` whose branches
/// are expressions alone, as they are where a type is written.
pub(crate) fn branch_of(ast: &ast::Ast, expr: ExprId) -> Option<ExprId> {
    match ast[expr].kind {
        ExprKind::If { then, .. } => only(&then),
        ExprKind::Match { arms, .. } => Some(ast.list(arms).first()?.body),
        _ => None,
    }
}

/// The expression that `block` is, when it has no statements.
fn only(block: &Block) -> Option<ExprId> {
    block.tail.filter(|_| block.stmts.is_empty())
}

/// What `expr` gives where `def` writes a type: a value of the type `ty`, or for `None`,
/// a type.
pub(crate) fn computed(db: &mut Db, def: DefId, expr: ExprId, ty: Option<TyId>) -> Result<Arg, Vec<Diagnostic>> {
    let env = Some(db.env_of(def));
    let around = db.solver.enter_body(env);
    let mut checker = Checker::with_names(db, def);
    let found = checker.computed_arg(expr, ty);
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    found.map_err(|_| body.diagnostics)
}

/// The `comptime` blocks of the type `def`, each checked with its parameters.
pub(crate) fn blocks(db: &mut Db, def: DefId) -> Blocks {
    let Some((parsed, ItemKind::Struct(decl) | ItemKind::Union(decl))) = db.decl(def) else {
        return Blocks::default();
    };
    if decl.blocks.is_empty() {
        return Blocks::default();
    }
    let around = db.solver.enter_body(Some(def));
    let mut checker = Checker::with_names(db, def);
    let mut values = Vec::new();
    for &block in parsed.ast.list(decl.blocks) {
        let value = checker.value(parsed.ast[block].span, |inner| {
            let ty = inner.void();
            inner.expr(block, Want::To(ty))
        });
        values.extend(value.map(|value| checker.db.settled(value).0));
    }
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    Blocks { values, diagnostics: body.diagnostics }
}

/// The user attributes `all` of `def`, each list with the type of what it is attached to:
/// `None` when that has an error.
pub(crate) fn attributes(
    db: &mut Db,
    def: DefId,
    all: &[(List<ExprId>, Option<TyId>)],
) -> (Vec<Vec<Option<FnRef>>>, Vec<Diagnostic>) {
    let env = Some(db.env_of(def));
    let around = db.solver.enter_body(env);
    let mut checker = Checker::with_names(db, def);
    let parsed = checker.parsed.clone();
    let mut out = Vec::with_capacity(all.len());
    for &(exprs, to) in all {
        let exprs = parsed.ast.list(exprs).iter();
        let values = exprs.map(|&expr| to.and_then(|to| checker.attribute(expr, to)));
        out.push(values.collect());
    }
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    (out, body.diagnostics)
}

/// The branch or the arm that is taken of `expr`, an `if` or a `match` after a
/// `comptime` where `def` writes a type. `None` when that depends on a parameter, or
/// the branch is not an expression alone.
pub(crate) fn taken(db: &mut Db, def: DefId, expr: ExprId) -> Result<Option<ExprId>, Vec<Diagnostic>> {
    let env = Some(db.env_of(def));
    let around = db.solver.enter_body(env);
    let mut checker = Checker::with_names(db, def);
    let taken = checker.taken_type(expr);
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    match Reported::earlier(&body.diagnostics) {
        Some(_) => Err(body.diagnostics),
        None => Ok(taken),
    }
}

impl Checker<'_> {
    /// The value of the user attribute `expr`, attached to something of the type `to` (spec
    /// 4.6.9). `None` when it has an error, which is reported.
    fn attribute(&mut self, expr: ExprId, to: TyId) -> Option<FnRef> {
        let span = self.span(expr);
        let to = self.db.types.erase(to);
        let value = self.value(span, |inner| {
            let value = inner.expr(expr, Want::Nothing);
            let ty = inner.body[value].ty;
            let Ok(def) = inner.core_trait("Attribute") else { return inner.failed_here(span) };
            let args = inner.db.types.list_of(&[Arg::Ty(to)]);
            inner.implements(ty, def, args, span);
            value
        })?;
        let (value, _) = self.db.settled(value);
        let is_type = matches!(self.db.def(self.def).kind, DefKind::Struct | DefKind::Union);
        let mut args = self.db.types.list(value.args).iter();
        if !is_type && args.any(|&arg| self.db.types.has_params(arg)) {
            self.error(span, BodyErrorKind::AttributeDepends);
            return None;
        }
        let ty = self.db.body(value.def).ret;
        let drops = kinds::needs_drop(self.db, self.env, ty, &mut HashMap::default());
        if drops || kinds::holds_cell(self.db, self.env, ty) {
            let ty = self.show(ty);
            self.error(span, BodyErrorKind::AttributeStatic { ty });
            return None;
        }
        Some(value)
    }

    fn taken_type(&mut self, expr: ExprId) -> Option<ExprId> {
        let parsed = self.parsed.clone();
        let span = self.span(expr);
        match parsed.ast[expr].kind {
            ExprKind::If { cond, then, otherwise } => {
                let by = self.condition(cond, span)?;
                if self.is_open(by) {
                    return None;
                }
                match (self.is_true(by)?, otherwise) {
                    (true, _) => only(&then),
                    (false, Some(otherwise)) => self.taken_type(otherwise),
                    (false, None) => None,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let deciding = self.matching(scrutinee, arms, span)?;
                let Deciding::Match { matched, arm } = deciding else { return None };
                if self.is_open(matched) || self.is_open(arm) {
                    return None;
                }
                let data = self.computed(arm)?;
                let index = self.index_in(data);
                let arm = parsed.ast.list(arms)[index];
                let at = parsed.ast[arm.pat].span;
                self.names_in(at).is_empty().then_some(arm.body)
            }
            ExprKind::Block(block) => only(&block),
            _ => Some(expr),
        }
    }
}

pub fn within(inner: Span, outer: Span) -> bool {
    (outer.start <= inner.start) && (inner.end <= outer.end)
}

/// Something that a body names which may have parameters in it.
enum Named {
    Arg(Arg),
    /// A value that was computed for the body.
    Value(FnRef),
}

impl Db {
    /// `of`, a value that was computed for a body, with the parameters in its arguments
    /// that it depends on, by their places in `member_args`. An argument that it does
    /// not depend on is one that nothing reads. So the value is known when no argument
    /// has a parameter in it.
    pub(crate) fn settled(&mut self, of: FnRef) -> (FnRef, Vec<u32>) {
        let (of, on, is_sure) = self.settle(of);
        if !is_sure {
            return (of, on);
        }
        let mut args = self.types.list(of.args).to_vec();
        for (index, arg) in args.iter_mut().enumerate() {
            if self.types.has_params(*arg) && !on.contains(&(index as u32)) {
                *arg = self.unread(*arg);
            }
        }
        (FnRef { args: self.types.list_of(&args), ..of }, on)
    }

    /// `settled`, but for the arguments. The last is whether there is nothing else
    /// that it may depend on, once what is found is known.
    fn settle(&mut self, of: FnRef) -> (FnRef, Vec<u32>, bool) {
        let is_open = |db: &Db, of: FnRef| db.types.list(of.args).iter().any(|&arg| db.types.has_params(arg));
        if !is_open(self, of) {
            return (of, Vec::new(), true);
        }
        let of = self.solid(of);
        let args = self.types.list(of.args).to_vec();
        let mut on = Vec::new();
        let mut is_sure = true;
        let left = self.body(of.def).depends_on();
        if left.is_empty() {
            let subst = self.member_subst(of.def, of.args);
            let mut found = Vec::new();
            for named in self.named_in(of.def) {
                match named {
                    Named::Arg(arg) => {
                        let arg = subst.arg(self, None, arg);
                        self.params_in(arg, of.def, &mut found);
                    }
                    Named::Value(value) => {
                        let own = self.types.list(value.args).to_vec();
                        let own: Vec<Arg> = own.into_iter().map(|arg| subst.arg(self, None, arg)).collect();
                        let own = self.types.list_of(&own);
                        let (_, inner, is_known) = self.settle(FnRef { args: own, ..value });
                        on.extend(inner);
                        is_sure &= is_known;
                    }
                }
            }
            on.extend(found.into_iter().filter_map(|param| self.member_index(of.def, param)));
        } else {
            is_sure = false;
            let mut found = Vec::new();
            for index in left {
                self.params_in(args[index as usize], of.def, &mut found);
            }
            on.extend(found.into_iter().filter_map(|param| self.member_index(of.def, param)));
        }
        on.sort_unstable();
        on.dedup();
        (of, on, is_sure)
    }

    /// Adds the parameters in `arg` to `out`, but not those that are only in the type
    /// of a closure of `own`, whose body is looked at itself.
    pub(crate) fn params_in(&self, arg: Arg, own: DefId, out: &mut Vec<GenericId>) {
        if !self.types.has_params(arg) {
            return;
        }
        let mut add = |param: GenericId| {
            if !out.contains(&param) {
                out.push(param);
            }
        };
        match arg {
            Arg::Ty(ty) => match self.types.kind(ty) {
                TyKind::Param(param) => add(param),
                TyKind::Closure { id, .. } if self.closures[id.0 as usize].def == own => {}
                kind => self.types.each_part(kind, &mut |part| self.params_in(part, own, out)),
            },
            Arg::Value(value) => self.types.each_param_of(value, &mut add),
            Arg::Origin(_) => {}
        }
    }

    /// What the code of the made value `def`, which has no error, names.
    fn named_in(&mut self, def: DefId) -> Vec<Named> {
        let lowered = self.mir(def);
        let mut out = Vec::new();
        let ty = |ty: TyId| Named::Arg(Arg::Ty(ty));
        let of = |out: &mut Vec<Named>, of: FnRef| {
            if self.is_made_value(of.def) {
                out.push(Named::Value(of));
            } else {
                out.extend(self.types.list(of.args).iter().map(|&arg| Named::Arg(arg)));
            }
        };
        let bodies = lowered.body.iter().chain(&lowered.closures).chain(&lowered.computed);
        for tables in bodies.map(|body| &body.tables) {
            out.extend(tables.tys.iter().map(|&own| ty(own)));
            for &callee in &tables.calls {
                match callee {
                    Callee::Fn(callee) => of(&mut out, callee),
                    Callee::Value { ty: own, .. } | Callee::Compare { ty: own, .. } => out.push(ty(own)),
                    Callee::Later(Later::Apply { of: own, .. }) => of(&mut out, own),
                    Callee::Later(Later::Satisfies { bounds }) => out.push(ty(bounds)),
                    Callee::Later(Later::TypeInfo { .. }) => {}
                }
            }
            for constant in &tables.consts {
                out.push(ty(constant.ty));
                match constant.kind {
                    ConstKind::Value(value) => out.push(Named::Arg(Arg::Value(value))),
                    ConstKind::Item { of: own, .. } | ConstKind::Fn(own) => of(&mut out, own),
                    ConstKind::TypeId(own)
                    | ConstKind::Closure(own)
                    | ConstKind::Type(own)
                    | ConstKind::TypeInfo { ty: own, .. }
                    | ConstKind::Offset { ty: own, .. } => out.push(ty(own)),
                    ConstKind::Satisfies { ty: own, bounds } => out.extend([ty(own), ty(bounds)]),
                    ConstKind::Void
                    | ConstKind::Int(_)
                    | ConstKind::Float(_)
                    | ConstKind::Str(_)
                    | ConstKind::CStr(_)
                    // It is among the bodies.
                    | ConstKind::Computed { .. } => {}
                }
            }
        }
        out
    }
}
