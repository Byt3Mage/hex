//! The bodies that are checked for each set of arguments (spec 7.2.5, 10.15.4).
//!
//! A body with a `comptime if` that depends on its parameters is checked once as
//! it stands, but for that. For each set of arguments it is then taken again with
//! the arguments in place of the parameters, and what was left out is decided and
//! checked in it, with every name around it at the type it was found to have. So
//! what the first check found holds in each instance.

use std::rc::Rc;

use hex_syntax::{
    ast::ExprKind,
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
};

use super::{
    Around, BodyErrorKind, Checker, Loop, Want,
    coerce::Join,
    comptime::within,
    empty,
    tree::{Body, Coercion, Deciding, FnRef, Kind, Node, Varying},
};
use crate::{
    db::Db,
    diagnostics::Reported,
    made::Made,
    resolve::{DefId, DefKind},
    types::{
        closures::Closure,
        subst::{Subst, param_value},
        ty::{Arg, Bounds, ClosureId, Fold, Origin, TyId, TyKind, Types, fold_kind},
    },
};

/// What the types of the declared body become in the instance.
struct Put {
    /// The arguments, with their origins erased as those of a body are.
    plain: Subst,
    /// The arguments with origins that nothing is known of, for what is written
    /// with origins.
    given: Rc<Subst>,
    /// The closures of the instance, by those of the declared body.
    closures: HashMap<ClosureId, ClosureId>,
}

impl Put {
    fn ty(&self, db: &mut Db, ty: TyId) -> TyId {
        let ty = self.plain.ty(db, None, ty);
        self.renewed(db, ty)
    }

    /// `ty` as it is written.
    fn written(&self, db: &mut Db, ty: TyId) -> TyId {
        let ty = self.given.ty(db, None, ty);
        self.renewed(db, ty)
    }

    fn renewed(&self, db: &mut Db, ty: TyId) -> TyId {
        match db.types.has_closures(Arg::Ty(ty)) {
            true => Renew { types: &mut db.types, closures: &self.closures }.fold_ty(ty),
            false => ty,
        }
    }

    fn of(&self, db: &mut Db, of: FnRef) -> FnRef {
        let mut args = db.types.list(of.args).to_vec();
        for arg in &mut args {
            let subst = if db.types.has_origins(*arg) { &*self.given } else { &self.plain };
            *arg = match subst.arg(db, None, *arg) {
                Arg::Ty(ty) => Arg::Ty(self.renewed(db, ty)),
                arg => arg,
            };
        }
        FnRef { def: of.def, args: db.types.list_of(&args) }
    }
}

struct Renew<'a> {
    types: &'a mut Types,
    closures: &'a HashMap<ClosureId, ClosureId>,
}

impl Fold for Renew<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.has_closures(Arg::Ty(ty)) {
            return ty;
        }
        let kind = self.types.kind(ty);
        let kind = match kind {
            // The instance has no parameters for it to have arguments for.
            TyKind::Closure { id, .. } if let Some(&id) = self.closures.get(&id) => {
                TyKind::Closure { id, args: List::EMPTY }
            }
            kind => fold_kind(self, kind),
        };
        self.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}

/// The body of the instance `def`.
pub(crate) fn body(db: &mut Db, def: DefId) -> Body {
    let Some(Made::Instance { of, given }) = db.made(def).cloned() else {
        unreachable!("a value has its body from the start");
    };
    let declared = db.body(of.def);
    if Reported::earlier(&declared.diagnostics).is_some() {
        return empty(db, def);
    }
    let mut put = Put {
        plain: db.member_subst(of.def, of.args),
        given,
        closures: HashMap::default(),
    };
    let first = db.closures.len() as u32;
    for (index, closure) in declared.closures.iter().enumerate() {
        put.closures.insert(closure.id, ClosureId(first + (index as u32)));
        // It is filled in once each has its number.
        let own = db.closures[closure.id.0 as usize].clone();
        db.closures.push(own);
    }
    let around = db.solver.enter_body(Some(def));
    let mut checker = Checker::new(db, def);
    checker.take(&declared, &put);
    for varying in &declared.varying {
        checker.decide(&declared, varying, of, &put);
    }
    checker.finish();
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    body
}

impl Checker<'_> {
    /// Makes the body that of `declared` with the arguments put in.
    fn take(&mut self, declared: &Body, put: &Put) {
        let mut body = declared.clone();
        body.def = self.def;
        body.varying.clear();
        for (_, ty) in &mut body.params {
            *ty = put.written(self.db, *ty);
        }
        body.ret = put.written(self.db, body.ret);
        body.result = put.ty(self.db, body.result);
        for local in &mut body.locals {
            local.ty = put.ty(self.db, local.ty);
            local.declared = local.declared.map(|ty| put.written(self.db, ty));
        }
        for expr in &mut body.exprs {
            expr.ty = put.ty(self.db, expr.ty);
            match &mut expr.kind {
                Kind::Const(of)
                | Kind::Fn(of)
                | Kind::Call { callee: of, .. }
                | Kind::For { next: of, .. }
                | Kind::AssignOp { method: Some(of), .. }
                | Kind::Range { add: Some(of), .. } => *of = put.of(self.db, *of),
                Kind::Repeat { len, .. } => {
                    if let Arg::Value(value) = put.plain.arg(self.db, None, Arg::Value(*len)) {
                        *len = value;
                    }
                }
                Kind::Generic(id) => {
                    let value = param_value(&mut self.db.types, *id);
                    let value = put.plain.arg(self.db, None, Arg::Value(value));
                    let known = match value {
                        Arg::Value(value) => self.db.types.value(value).as_constant(),
                        _ => None,
                    };
                    expr.kind = known.map_or(Kind::Error, Kind::Int);
                }
                Kind::Stated { written, .. } => *written = put.written(self.db, *written),
                Kind::SameType(a, b) | Kind::Satisfies { ty: a, bounds: b } => {
                    *a = put.ty(self.db, *a);
                    *b = put.ty(self.db, *b);
                }
                _ => {}
            }
        }
        for pat in &mut body.pats {
            pat.ty = put.ty(self.db, pat.ty);
        }
        for ty in &mut body.opaques {
            *ty = put.ty(self.db, *ty);
        }
        let varied = varied_closures(declared);
        for (index, closure) in body.closures.iter_mut().enumerate() {
            closure.id = put.closures[&closure.id];
            for capture in &mut closure.captures {
                capture.ty = put.ty(self.db, capture.ty);
            }
            let own = closure.id.0 as usize;
            let Closure { params, ret, kind, captures, .. } = self.db.closures[own].clone();
            let params: Vec<TyId> = self.db.types.list(params).to_vec();
            let params: Vec<TyId> = params.into_iter().map(|ty| put.ty(self.db, ty)).collect();
            let params = self.db.types.list_of(&params);
            let ret = put.ty(self.db, ret);
            let captures = captures.map(|captures| captures.into_iter().map(|ty| put.ty(self.db, ty)).collect());
            let is_varied = varied.contains(&index);
            self.db.closures[own] = Closure {
                def: self.def,
                params,
                ret,
                // What a branch in it does is not known yet.
                kind: kind.filter(|_| !is_varied),
                captures: captures.filter(|_| !is_varied),
                ..self.db.closures[own]
            };
            self.closure_around.insert(closure.expr, closure.around);
            // One that moves takes each whole place, whatever is done with it.
            if is_varied && !closure.moves {
                self.captured.insert(index, std::mem::take(&mut closure.captures));
            }
        }
        self.body = body;
        if !varied.is_empty() {
            self.recheck();
        }
    }

    /// Asks again for what was asked of the closures of the body, since what a
    /// branch in one does tells how it can be called.
    fn recheck(&mut self) {
        for index in 0..self.body.exprs.len() {
            let span = self.body.exprs[index].span;
            let node = Node(index as u32);
            let ty = self.body[node].ty;
            match self.body[node].kind {
                Kind::Const(of) | Kind::Fn(of) | Kind::Call { callee: of, .. } => self.require_of(of, span),
                Kind::CallTrait { callee, .. } if matches!(self.kind_of(callee), TyKind::Closure { .. }) => {
                    if let Kind::CallTrait { kind, .. } = &mut self.body[node].kind {
                        *kind = None;
                    }
                    self.after.closure_calls.push(callee);
                }
                Kind::Coerce { how: Coercion::Function, value } => {
                    if let TyKind::Closure { id, .. } = self.kind_of(value) {
                        self.after.fn_values.push((id, span));
                    }
                }
                Kind::Coerce { how: Coercion::Object, value } => {
                    let (from, to) = (self.pointee(self.body[value].ty), self.pointee(ty));
                    if let TyKind::Any { traits, .. } = self.kind(to) {
                        let bounds = Bounds { traits, outlives: List::EMPTY };
                        self.bounds(from, bounds, &Subst::default(), span);
                    }
                }
                _ => {}
            }
            self.require_ty(ty, span);
        }
    }

    fn pointee(&self, ty: TyId) -> TyId {
        match self.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => to,
            _ => ty,
        }
    }

    /// What the declaration of `of` asks of its arguments, when a closure is in
    /// them.
    fn require_of(&mut self, of: FnRef, span: Span) {
        let has_closures = |&arg: &Arg| self.db.types.has_closures(arg);
        if !self.db.types.list(of.args).iter().any(has_closures) {
            return;
        }
        let subst = self.db.member_subst(of.def, of.args);
        let args = self.db.types.list(of.args).to_vec();
        let mut rest = &args[..];
        if let Some(parent) = self.db.impl_or_trait(of.def) {
            let mut self_ty = None;
            if let (DefKind::Trait, Some((&Arg::Ty(ty), more))) = (self.db.def(parent).kind, rest.split_first()) {
                self_ty = Some(ty);
                rest = more;
            }
            let count = self.db.param_shapes(parent).len().min(rest.len());
            let (own, more) = rest.split_at(count);
            rest = more;
            let own = self.db.types.list_of(own);
            if let Some(ty) = self_ty {
                self.implements(ty, parent, own, span);
            }
            self.require(parent, own, &subst, span);
        }
        let own = self.db.types.list_of(rest);
        self.require(of.def, own, &subst, span);
    }

    fn require_ty(&mut self, ty: TyId, span: Span) {
        if !self.db.types.has_closures(Arg::Ty(ty)) {
            return;
        }
        let kind = self.db.types.kind(ty);
        if let TyKind::Named { def, args } = kind {
            self.require(def, args, &Subst::of(def, args), span);
        }
        let mut parts = Vec::new();
        self.db.types.each_part(kind, &mut |part| parts.push(part));
        for part in parts {
            if let Arg::Ty(part) = part {
                self.require_ty(part, span);
            }
        }
    }

    /// Decides `varying`, and puts the branch that is taken in its place.
    fn decide(&mut self, declared: &Body, varying: &Varying, of: FnRef, put: &Put) {
        let parsed = self.parsed.clone();
        let span = parsed.ast[varying.expr].span;
        let ExprKind::Unary { operand, .. } = parsed.ast[varying.expr].kind else {
            unreachable!("it starts with `comptime`");
        };
        self.scopes = varying.scopes.clone();
        self.in_unsafe = varying.in_unsafe;
        self.in_closure = varying.in_closure;
        self.at = span;
        let ret = varying.around.map(|ret| ret.map(|ret| put.ty(self.db, ret)));
        self.around = ret.map(|ret| Around { ret }).into_iter().collect();
        self.values.clear();
        for &(local, value) in &varying.values {
            self.values.insert(local, put.of(self.db, value));
        }
        self.loops.clear();
        for &target in &varying.loops {
            let ty = declared
                .exprs
                .iter()
                .position(|expr| matches!(expr.kind, Kind::Loop { id, .. } if id == target));
            let values = ty.map(|index| {
                let ty = self.body.exprs[index].ty;
                Join::new(self, Some(ty))
            });
            self.loops.insert(target, Loop { values });
        }
        for index in 0..self.body.locals.len() {
            if within(self.res.locals[index].name.span, span) {
                self.body.locals[index].ty = self.fresh();
            }
        }
        // The declared body computed them for its own parameters.
        let solid = |own: FnRef| match own.args.is_empty() {
            true => own,
            false => FnRef { args: of.args, ..own },
        };
        let deciding = Deciding {
            by: solid(varying.deciding.by),
            matched: varying.deciding.matched.map(solid),
        };
        let ty = self.body[varying.node].ty;
        let want = match varying.is_expected {
            true => Want::To(ty),
            false => Want::Nothing,
        };
        let mut node = self.taken(operand, deciding, want, span);
        let found = self.body[node].ty;
        let has_value = !matches!(self.kind(found), TyKind::Void | TyKind::Never | TyKind::Error(_));
        if has_value && !varying.is_expected {
            let found = match self.kind(found) {
                // A number that nothing tells more of.
                TyKind::Var { class, .. } => self.default_number(class),
                _ => found,
            };
            let found = self.show(found);
            node = self.fail(span, BodyErrorKind::VaryingType { found });
        }
        let node = self.coerce(node, ty);
        self.body[varying.node].kind = Kind::Block { stmts: Vec::new(), tail: Some(node) };
        self.around.clear();
        self.loops.clear();
    }
}

/// The closures of `body`, by index, with a branch in them that is not decided.
fn varied_closures(body: &Body) -> HashSet<usize> {
    let mut varied = HashSet::default();
    if body.varying.iter().all(|varying| varying.in_closure.is_none()) {
        return varied;
    }
    for varying in &body.varying {
        let mut around = varying.in_closure;
        while let Some(expr) = around {
            let Some(index) = body.closures.iter().position(|closure| closure.expr == expr) else { break };
            varied.insert(index);
            around = body.closures[index].around;
        }
    }
    varied
}
