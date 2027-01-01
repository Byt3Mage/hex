//! The bodies that are checked again with arguments filled in (spec 7.2.5, 10.15.4).
//!
//! A body with a `comptime if` that depends on its parameters is checked once as
//! it stands, but for that. It is then taken again with the arguments for those
//! parameters in their place, and what was left out is decided and checked in it,
//! with every name around it at the type it was found to have. So what the first
//! check found holds in each instance. The other parameters stay, and what depends
//! on those is left out again, for an instance of the instance.

use std::rc::Rc;

use hex_syntax::{
    ast::ExprKind,
    fx::{HashMap, HashSet},
    list::List,
};

use super::{
    Around, BodyErrorKind, Checker, Loop, Want,
    coerce::Join,
    empty,
    tree::{AskedTrait, Body, Coercion, Deciding, FnRef, Kind, Later, Names, Node, PatKind, Stands, Stmt, Varying},
};
use crate::{
    db::Db,
    diagnostics::Reported,
    made::Made,
    resolve::DefId,
    types::{
        closures::{CallKind, Closure},
        subst::{Subst, param_value},
        traits,
        ty::{Arg, ClosureId, Fold, Origin, TyId, TyKind, Types, fold_kind},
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
    /// The arguments that the types of its closures have.
    own: List<Arg>,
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
            true => Renew {
                types: &mut db.types,
                closures: &self.closures,
                own: self.own,
            }
            .fold_ty(ty),
            false => ty,
        }
    }

    fn arg(&self, db: &mut Db, arg: Arg) -> Arg {
        let subst = if db.types.has_origins(arg) { &*self.given } else { &self.plain };
        match subst.arg(db, None, arg) {
            Arg::Ty(ty) => Arg::Ty(self.renewed(db, ty)),
            arg => arg,
        }
    }

    fn of(&self, db: &mut Db, of: FnRef) -> FnRef {
        let mut args = db.types.list(of.args).to_vec();
        for arg in &mut args {
            *arg = self.arg(db, *arg);
        }
        FnRef { def: of.def, args: db.types.list_of(&args) }
    }
}

struct Renew<'a> {
    types: &'a mut Types,
    closures: &'a HashMap<ClosureId, ClosureId>,
    own: List<Arg>,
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
            TyKind::Closure { id, .. } if let Some(&id) = self.closures.get(&id) => {
                TyKind::Closure { id, args: self.own }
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
    let Some(Made::Instance(instance)) = db.made(def).cloned() else {
        unreachable!("a value has its body from the start");
    };
    let of = instance.from;
    let declared = db.body(of.def);
    if Reported::earlier(&declared.diagnostics).is_some() {
        return empty(db, def);
    }
    let mut put = Put {
        plain: db.member_subst(of.def, of.args),
        given: instance.given.clone(),
        closures: HashMap::default(),
        own: db.erased_member_args(def),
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
    checker.called_as = called_as(checker.db, of);
    checker.take(&declared, &put);
    for varying in &declared.varying {
        checker.decide(&declared, varying, &put);
    }
    checker.finish();
    let Checker { db, body, .. } = checker;
    db.solver.enter_body(around);
    body
}

/// How each closure among the arguments of `of` is called: as the bounds of its
/// parameter say, so that this is the same for all arguments.
fn called_as(db: &mut Db, of: FnRef) -> HashMap<ClosureId, CallKind> {
    let mut found = HashMap::default();
    let params = db.member_args(of.def);
    for index in 0..of.args.len() {
        let (Arg::Ty(param), Arg::Ty(given)) = (db.types.at(params, index), db.types.at(of.args, index)) else {
            continue;
        };
        let TyKind::Closure { id, .. } = db.types.kind(given) else { continue };
        let env = Some(of.def);
        let bounds = traits::bounds_of(db, env, param).unwrap_or_default();
        for bound in traits::elaborate(db, env, bounds.traits, param) {
            if let Some(name @ ("Call" | "CallMut" | "CallOnce")) = db.core_name(bound.def) {
                let kind = CallKind::of_trait(name);
                let known = found.entry(id).or_insert(kind);
                *known = kind.min(*known);
            }
        }
    }
    found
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
                    if let Some(known) = self.known_argument(value) {
                        expr.kind = known;
                    }
                }
                Kind::Stated { written, .. } => *written = put.written(self.db, *written),
                Kind::Type(ty) | Kind::TypeInfo { ty, .. } | Kind::Offset { ty, .. } => *ty = put.ty(self.db, *ty),
                Kind::Asm { widths, .. } => widths.iter_mut().for_each(|ty| *ty = put.ty(self.db, *ty)),
                Kind::Later { what, .. } => match what {
                    Later::Apply { of, .. } => *of = put.of(self.db, *of),
                    Later::Satisfies { bounds } => *bounds = put.ty(self.db, *bounds),
                    Later::TypeInfo { .. } => {}
                },
                Kind::Satisfies { ty, bounds } => {
                    *ty = put.ty(self.db, *ty);
                    *bounds = put.ty(self.db, *bounds);
                }
                _ => {}
            }
        }
        for pat in &mut body.pats {
            pat.ty = put.ty(self.db, pat.ty);
            if let PatKind::Type(ty) = &mut pat.kind {
                *ty = put.ty(self.db, *ty);
            }
        }
        for ty in &mut body.opaques {
            *ty = put.ty(self.db, *ty);
        }
        for asked in &mut body.asked.traits {
            let args = self.db.types.list(asked.args).to_vec();
            let args: Vec<Arg> = args.into_iter().map(|arg| put.arg(self.db, arg)).collect();
            asked.args = self.db.types.list_of(&args);
            asked.ty = put.ty(self.db, asked.ty);
        }
        for (_, written) in &mut body.asked.written {
            *written = written.map(self.db, &mut |db, arg| put.arg(db, arg));
        }
        let varied = varied_closures(declared);
        for (index, closure) in body.closures.iter_mut().enumerate() {
            closure.id = put.closures[&closure.id];
            for capture in &mut closure.captures {
                capture.ty = put.ty(self.db, capture.ty);
            }
            let own = closure.id.0 as usize;
            let Closure { params, ret, kind, captures, is_c, .. } = self.db.closures[own].clone();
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
                is_c,
            };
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
        let asked = std::mem::take(&mut self.body.asked);
        for AskedTrait { ty, def, args, span } in asked.traits {
            self.implements(ty, def, args, span);
        }
        self.after.open_written.extend(asked.written);
        for index in 0..self.body.exprs.len() {
            let span = self.body.exprs[index].span;
            match self.body.exprs[index].kind {
                Kind::CallTrait { callee, .. } if matches!(self.kind_of(callee), TyKind::Closure { .. }) => {
                    if let Kind::CallTrait { kind, .. } = &mut self.body.exprs[index].kind {
                        *kind = None;
                    }
                    self.after.closure_calls.push(callee);
                }
                Kind::Coerce { how: Coercion::Function, value } => {
                    if let TyKind::Closure { id, .. } = self.kind_of(value) {
                        self.after.fn_values.push((id, span));
                    }
                }
                _ => {}
            }
        }
    }

    /// `node` as a statement, whose value nothing uses.
    fn unused(&mut self, node: Node) -> Node {
        if let Kind::Varying(index) = self.body[node].kind {
            self.body.varying[index as usize].is_unused = true;
            return node;
        }
        self.after.thrown.push(node);
        let (void, span) = (self.void(), self.body[node].span);
        let kind = Kind::Block { stmts: vec![Stmt::Expr(node)], tail: None };
        self.node(kind, void, span)
    }

    /// Decides `varying`, and puts the branch that is taken in its place.
    fn decide(&mut self, declared: &Body, varying: &Varying, put: &Put) {
        let parsed = self.parsed.clone();
        let span = parsed.ast[varying.expr].span;
        self.scopes = varying.scopes.clone();
        self.in_unsafe = varying.in_unsafe;
        self.in_comptime = varying.in_comptime;
        self.in_closure = varying.in_closure;
        self.at = span;
        let ret = varying.around.map(|ret| ret.map(|ret| put.ty(self.db, ret)));
        self.around = ret.map(|ret| Around { ret }).into_iter().collect();
        self.names = varying.names.clone();
        for stands in Names::make_mut(&mut self.names).values_mut() {
            if let Stands::Value(value) = stands {
                let own = put.of(self.db, *value);
                *value = self.db.settled(own).0;
            }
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
        for local in self.declared_in(span) {
            self.body.locals[local.index()].ty = self.fresh();
        }
        // The declared body computed them for its own parameters.
        let mut deciding = varying.deciding;
        for value in deciding.values() {
            *value = put.of(self.db, *value);
        }
        let on = self.open_in(&mut deciding);
        let ty = self.body[varying.node].ty;
        let want = match varying.is_expected {
            true => Want::To(ty),
            false => Want::Nothing,
        };
        let mut node = match (deciding, parsed.ast[varying.expr].kind) {
            (Deciding::Again, _) => self.expr(varying.expr, want),
            // It depends on more of them, now that some are known.
            _ if !on.is_empty() => self.vary(varying.expr, deciding, on, want.ty(), span),
            (_, kind) => {
                // An `else if` is `comptime` as the first one is.
                let own = match kind {
                    ExprKind::Unary { operand, .. } => operand,
                    _ => varying.expr,
                };
                self.skip_decided(own);
                self.taken(own, deciding, want, span)
            }
        };
        if varying.is_unused {
            node = self.unused(node);
        }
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
        while let Some(index) = around.map(|index| index as usize) {
            varied.insert(index);
            around = body.closures[index].around;
        }
    }
    varied
}
