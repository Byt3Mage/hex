//! `comptime if` and `comptime match` (spec 7.5), and the values that they are
//! decided by.
//!
//! What decides one is computed while the body is checked, as a constant of its
//! own (`Checker::value`), and then only the branch that is taken is checked.
//! When it depends on the parameters of the body, none is: the expression is left
//! as a `Kind::Varying`, and it is decided in each instance (`instance`).

use hex_syntax::{
    ast::{self, Block, ExprId, ExprKind, UnOp},
    index::Idx,
    list::List,
    span::Span,
};

use super::{
    BodyErrorKind, Checker, Want,
    tree::{Arm, Deciding, FnRef, Kind, Node, Varying},
};
use crate::{
    db::Db,
    diagnostics::{Diagnostic, Reported},
    eval::DataId,
    mir::{Callee, ConstKind, instance::Code},
    resolve::{DefId, Local},
    types::ty::{Arg, Bounds, TyId, TyKind},
};

impl Checker<'_> {
    /// The value that `f` gives a node for, computed on its own. It may name only
    /// what is declared within `span`. `None` when it has an error, which is
    /// reported.
    pub fn value(&mut self, span: Span, f: impl FnOnce(&mut Checker) -> Node) -> Option<FnRef> {
        // What it declares is of its own body.
        self.skip(span);
        let def = self.db.make_value(self.def, span);
        let mut locals = self.body.locals.clone();
        for local in &mut locals {
            local.ty = self.resolve(local.ty);
        }
        let env = self.env;
        let around = self.db.solver.enter_body(env);
        let mut inner = Checker::new(self.db, def);
        for local in &mut locals {
            // What is not known out there yet is not known in here.
            if inner.db.types.has_vars(Arg::Ty(local.ty)) {
                local.ty = inner.fresh();
            }
        }
        inner.body.locals = locals;
        inner.scopes = self.scopes.clone();
        inner.values = self.values.clone();
        inner.in_unsafe = self.in_unsafe;
        inner.in_comptime = true;
        inner.only_within = Some(span);
        inner.at = self.at;
        let root = f(&mut inner);
        inner.body.root = Some(root);
        inner.body.ret = inner.body[root].ty;
        inner.body.result = inner.body.ret;
        inner.finish();
        inner.names_only_within(root, span);
        let mut body = inner.body;
        self.db.solver.enter_body(around);
        let has_error = Reported::earlier(&body.diagnostics).is_some();
        // Its messages are those of this body.
        self.body.diagnostics.append(&mut body.diagnostics);
        if has_error {
            return None;
        }
        let is_varying = !body.varying.is_empty();
        self.db.set_value(def, body);
        if is_varying {
            return Some(FnRef { def, args: self.db.erased_member_args(self.def) });
        }
        let lowered = self.db.mir(def);
        self.body.diagnostics.extend_from_slice(&lowered.diagnostics);
        if lowered.body.is_none() || !lowered.diagnostics.is_empty() {
            return None;
        }
        let args = match self.db.varies_with_args(def) {
            true => self.db.erased_member_args(self.def),
            false => List::EMPTY,
        };
        Some(FnRef { def, args })
    }

    /// The data of the value `of`, which depends on no parameter.
    pub fn computed(&mut self, of: FnRef) -> Option<DataId> {
        self.db.value_of(Code::Fn(of))
    }

    fn is_true(&mut self, of: FnRef) -> Option<bool> {
        let data = self.computed(of)?;
        Some(self.db.data(data).block.bytes[0] != 0)
    }

    /// A node for something whose error may be in another body.
    fn failed_value(&mut self, span: Span) -> Node {
        let reported = self.reported().or_else(|| self.db.late_reported());
        let ty = match reported {
            Some(reported) => self.db.types.error(reported),
            None => self.void(),
        };
        self.node(Kind::Error, ty, span)
    }

    /// Nothing in `span` is checked, so what it declares has no type.
    fn skip(&mut self, span: Span) {
        self.skipped.push(span);
    }

    // ---------------------------------------------------------------------
    // `comptime if`

    /// `expr`, a `comptime` before the `if` or `match` that is `operand`.
    pub fn chosen(&mut self, expr: ExprId, operand: ExprId, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let deciding = match parsed.ast[operand].kind {
            ExprKind::If { cond, .. } => self.condition(cond, span),
            ExprKind::Match { scrutinee, arms } => self.matching(scrutinee, arms, span),
            _ => None,
        };
        let Some(deciding) = deciding else {
            self.skip(span);
            return self.failed_value(span);
        };
        if deciding.by.args.is_empty() {
            return self.taken(operand, deciding, want, span);
        }
        // Its type is what is expected, since its branches are not looked at.
        let is_if = matches!(parsed.ast[operand].kind, ExprKind::If { otherwise: None, .. });
        let ty = match want.ty() {
            Some(ty) if !is_if => ty,
            _ => self.void(),
        };
        self.skip(span);
        let index = self.body.varying.len() as u32;
        let node = self.node(Kind::Varying(index), ty, span);
        self.body.varying.push(Varying {
            node,
            expr,
            is_expected: want.ty().is_some() || is_if,
            deciding,
            values: self.values.iter().map(|(&local, &of)| (local, of)).collect(),
            scopes: self.scopes.clone(),
            in_unsafe: self.in_unsafe,
            in_closure: self.in_closure,
            around: self.around.last().map(|around| around.ret),
            loops: self.loops.keys().copied().collect(),
        });
        node
    }

    /// The branch or the arm of `operand` that `deciding` tells to take.
    pub fn taken(&mut self, operand: ExprId, deciding: Deciding, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        match parsed.ast[operand].kind {
            ExprKind::If { then, otherwise, .. } => {
                let Some(is_then) = self.is_true(deciding.by) else {
                    self.skip(span);
                    return self.failed_value(span);
                };
                self.branch_taken(is_then, &then, otherwise, want, span)
            }
            ExprKind::Match { arms, .. } => self.arm_taken(deciding, arms, want, span),
            _ => unreachable!("nothing else is chosen from"),
        }
    }

    /// The condition of a `comptime if`.
    fn condition(&mut self, cond: List<ast::Cond>, span: Span) -> Option<Deciding> {
        let parsed = self.parsed.clone();
        let &[ast::Cond::Expr(cond)] = parsed.ast.list(cond) else {
            self.error(span, BodyErrorKind::ComptimeCondition);
            return None;
        };
        let at = self.span(cond);
        let by = self.value(at, |inner| {
            let ty = inner.bool();
            inner.expr(cond, Want::To(ty))
        })?;
        Some(Deciding { by, matched: None })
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
                let is_then = self.condition(cond, at).and_then(|deciding| {
                    debug_assert!(deciding.by.args.is_empty(), "what comes before it has no parameters");
                    self.is_true(deciding.by)
                });
                match is_then {
                    Some(is_then) => self.branch_taken(is_then, &then, last, want, at),
                    None => {
                        self.skip(at);
                        self.failed_value(at)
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
            let is_mut = |local: &&Local| local.mutable && within(local.name.span, around);
            if let Some(local) = self.res.locals.iter().find(is_mut) {
                let span = local.name.span;
                self.error(span, BodyErrorKind::ComptimeMut);
                return None;
            }
        }
        let by = self.value(span, |inner| {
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
        // The number may depend on nothing though the value does.
        let by = match matched.args.is_empty() {
            true => by,
            false => FnRef { args: matched.args, ..by },
        };
        Some(Deciding { by, matched: Some(matched) })
    }

    fn arm_taken(&mut self, deciding: Deciding, arms: List<ast::MatchArm>, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        let (Some(data), Some(matched)) = (self.computed(deciding.by), deciding.matched) else {
            self.skip(span);
            return self.failed_value(span);
        };
        let index = self.db.data(data).block.number(0, 8).unwrap_or_default() as usize;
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
        let at = parsed.ast[arm.pat].span;
        for index in 0..self.res.locals.len() {
            let name = self.res.locals[index].name;
            if !within(name.span, at) {
                continue;
            }
            let local = Idx::from_index(index);
            // What the name is bound to in the value.
            let value = self.value(at, |inner| {
                let value = inner.constant_use(matched, at);
                let pat = inner.matched(arm.pat, value);
                let ty = inner.body.locals[index].ty;
                let body = inner.node(Kind::Local(local), ty, name.span);
                let arms = vec![Arm { pat, guard: None, body }];
                inner.node(Kind::Match { scrutinee: value, arms }, ty, at)
            });
            let Some(value) = value else {
                self.skip(parsed.ast[arm.body].span);
                return self.failed_value(span);
            };
            self.values.insert(local, value);
        }
        self.expr(arm.body, want)
    }

    // ---------------------------------------------------------------------
    // Types

    /// `lhs == rhs` for two types, or with `is_not`, `lhs != rhs` (spec 9.4.2).
    pub fn same_type(&mut self, lhs: ExprId, rhs: ExprId, is_not: bool, span: Span) -> Node {
        let (a, b) = (self.asked_ty(lhs), self.asked_ty(rhs));
        let ty = self.bool();
        if let Some(reported) = self.db.types.error_in(a).or_else(|| self.db.types.error_in(b)) {
            let ty = self.db.types.error(reported);
            return self.node(Kind::Error, ty, span);
        }
        self.looks_at(a, self.span(lhs));
        self.looks_at(b, self.span(rhs));
        let node = self.node(Kind::SameType(a, b), ty, span);
        match is_not {
            true => self.node(Kind::Unary { op: UnOp::Not, operand: node }, ty, span),
            false => node,
        }
    }

    /// `subject is constraint` (spec 7.3.1).
    pub fn satisfies(&mut self, subject: ExprId, constraint: ExprId, span: Span) -> Node {
        let ty = self.asked_ty(subject);
        let bounds = self.lower(|lower| lower.constraint(constraint));
        let Some(bounds) = bounds.filter(|_| !self.is_error(ty)) else { return self.failed_here(span) };
        if !bounds.outlives.is_empty() {
            return self.fail(self.span(constraint), BodyErrorKind::OriginAsked);
        }
        self.looks_at(ty, self.span(subject));
        let bounds = self.intern(TyKind::Type(Bounds { outlives: List::EMPTY, ..bounds }));
        let bounds = self.db.types.erase(bounds);
        // An impl for some arguments alone would tell what they are.
        let mut parts = Vec::new();
        self.db.types.each_part(self.db.types.kind(bounds), &mut |part| {
            if let Arg::Ty(part) = part {
                parts.push(part);
            }
        });
        for part in parts {
            self.looks_at(part, self.span(constraint));
        }
        let bool_ty = self.bool();
        self.node(Kind::Satisfies { ty, bounds }, bool_ty, span)
    }

    /// The type that `expr` is, of which no value is had, so it may have no size.
    fn asked_ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.lower(|lower| lower.ty(expr));
        self.db.types.erase(ty)
    }

    /// Code that looks at what `ty` is needs `Reflect` of it when it has a
    /// parameter in it (spec 7.2.7).
    fn looks_at(&mut self, ty: TyId, span: Span) {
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
        let text = self.value(at, |inner| {
            let ty = inner.intern(TyKind::Str);
            let ty = inner.reference(false, ty);
            inner.expr(message, Want::To(ty))
        });
        let Some(text) = text else { return self.failed_value(span) };
        if !text.args.is_empty() {
            return self.fail(at, BodyErrorKind::ErrorDepends);
        }
        match self.computed(text) {
            Some(data) => {
                let text = self.db.text_of_data(data);
                self.fail(span, BodyErrorKind::Written { text });
                let never = self.never();
                self.node(Kind::Error, never, span)
            }
            None => self.failed_value(span),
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

/// The branch or the arm that is taken of `expr`, an `if` or a `match` after a
/// `comptime` where `def` writes a type. `None` when that depends on a parameter, or
/// the branch is not an expression alone.
pub(crate) fn taken(db: &mut Db, def: DefId, expr: ExprId) -> Result<Option<ExprId>, Vec<Diagnostic>> {
    let env = Some(db.env_of(def));
    let around = db.solver.enter_body(env);
    let mut checker = Checker::new(db, def);
    let taken = checker.taken_type(expr);
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    match Reported::earlier(&body.diagnostics) {
        Some(_) => Err(body.diagnostics),
        None => Ok(taken),
    }
}

impl Checker<'_> {
    fn taken_type(&mut self, expr: ExprId) -> Option<ExprId> {
        let parsed = self.parsed.clone();
        let span = self.span(expr);
        match parsed.ast[expr].kind {
            ExprKind::If { cond, then, otherwise } => {
                let deciding = self.condition(cond, span)?;
                if !deciding.by.args.is_empty() {
                    return None;
                }
                match (self.is_true(deciding.by)?, otherwise) {
                    (true, _) => only(&then),
                    (false, Some(otherwise)) => self.taken_type(otherwise),
                    (false, None) => None,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let deciding = self.matching(scrutinee, arms, span)?;
                if !deciding.by.args.is_empty() {
                    return None;
                }
                let data = self.computed(deciding.by)?;
                let index = self.db.data(data).block.number(0, 8).unwrap_or_default() as usize;
                let arm = parsed.ast.list(arms)[index];
                let at = parsed.ast[arm.pat].span;
                let binds = self.res.locals.iter().any(|local| within(local.name.span, at));
                (!binds).then_some(arm.body)
            }
            ExprKind::Block(block) => only(&block),
            _ => Some(expr),
        }
    }
}

pub fn within(inner: Span, outer: Span) -> bool {
    (outer.start <= inner.start) && (inner.end <= outer.end)
}

impl Db {
    /// Whether what the made value `def` computes depends on the parameters of the
    /// declaration around it.
    fn varies_with_args(&mut self, def: DefId) -> bool {
        let lowered = self.mir(def);
        let types = &self.types;
        let is_open = |ty: TyId| types.has_params(Arg::Ty(ty));
        let has_open = |of: FnRef| types.list(of.args).iter().any(|&arg| types.has_params(arg));
        let bodies = lowered.body.iter().chain(&lowered.closures).chain(&lowered.computed);
        bodies.map(|body| &body.tables).any(|tables| {
            tables.tys.iter().any(|&ty| is_open(ty))
                || tables.calls.iter().any(|&callee| match callee {
                    Callee::Fn(of) => has_open(of),
                    Callee::Value { ty, .. } | Callee::Compare { ty, .. } => is_open(ty),
                })
                || tables.consts.iter().any(|constant| {
                    is_open(constant.ty)
                        || match constant.kind {
                            ConstKind::Value(_) => true,
                            ConstKind::Item { of, .. } | ConstKind::Fn(of) => has_open(of),
                            ConstKind::TypeId(ty) | ConstKind::Closure(ty) => is_open(ty),
                            ConstKind::SameType(a, b) => is_open(a) || is_open(b),
                            ConstKind::Satisfies { ty, bounds } => is_open(ty) || is_open(bounds),
                            ConstKind::Void
                            | ConstKind::Int(_)
                            | ConstKind::Float(_)
                            | ConstKind::Str(_)
                            | ConstKind::CStr(_)
                            | ConstKind::Computed { .. } => false,
                        }
                })
        })
    }
}
