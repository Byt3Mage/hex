//! Closures: `|a, b| body` and `|a: int|: int { body }`.
//!
//! Each closure has a type of its own, `TyKind::Closure`, holding its
//! parameter and return types and the types of the locals it captures.
//! Untyped parameters take their types from the function type the context
//! expects, if any; otherwise the closure is checked after the rest of the
//! body (see `later`), and what is still unknown then is inferred from its
//! body.
//!
//! A closure's body is part of the tree of the function that holds it,
//! as a `ClosureDecl`: it reads the locals it captures as the function's
//! own, which lowering turns into fields of the closure's environment.

use super::{Checker, Decision};
use crate::{
    sema::{
        infer::VarKind,
        items,
        thir::{ClosureDecl, ClosureIndex, TExprId, TExprKind, TPatId},
        ty::{Arg, ClosureId, Field, List, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    pub(super) fn closure(
        &mut self,
        expr: ExprId,
        params: &[Param],
        ret: Option<ExprId>,
        hint: Option<TyId>,
    ) -> TExprId {
        let expected = hint.and_then(|hint| self.expected_signature(hint));
        let mut param_tys = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            let hinted = expected
                .as_ref()
                .filter(|(hinted, _)| hinted.len() == params.len())
                .map(|(hinted, _)| hinted[index]);
            let ty = match (param.ty, hinted) {
                (Some(written), _) => self.lower_ty(written),
                (None, Some(hinted)) => hinted,
                (None, None) => self.fresh(),
            };
            param_tys.push(ty);
        }
        let ret_ty = match (ret, &expected) {
            (Some(written), _) => self.lower_ty(written),
            (None, Some((_, hinted))) => *hinted,
            (None, None) => self.fresh(),
        };
        let captured = self.res.captures.get(&expr).cloned().unwrap_or_default();
        // Each capture is read where the closure is made: an outer local,
        // or the item of an unrolled `comptime for`, which is static data.
        let span = self.span(expr);
        let captured: Vec<TExprId> = captured
            .iter()
            .map(|&local| match self.item_of(local) {
                Some(item) => {
                    let ty = self.db.statics.get(item).ty;
                    self.node(TExprKind::Static(item), ty, span)
                }
                None => {
                    let local = self.declare(local);
                    self.local_node(local, span)
                }
            })
            .collect();
        let capture_tys: Vec<TyId> = captured.iter().map(|&capture| self.ty_of(capture)).collect();
        let captures = self.db.types.intern_list(&capture_tys);
        let index = self.out.closures.len();
        let params_list = self.db.types.intern_list(&param_tys);
        let ty = self.intern(TyKind::Closure {
            id: ClosureId { owner: self.owner, index: index as u32 },
            args: self.args,
            params: params_list,
            ret: ret_ty,
            captures,
        });
        let node = self.node(TExprKind::Closure(ClosureIndex::new(index)), ty, span);
        // The parameters and body are filled in once they are checked; until
        // then the body is the closure's own node.
        let captures = self.list(&captured);
        let closure = self.new_closure(ClosureDecl {
            ty,
            params: List::EMPTY,
            body: node,
            captures,
            span,
        });
        // A parameter whose type is neither written nor known from the
        // context waits for the code after the closure to decide it.
        let waits = params
            .iter()
            .zip(&param_tys)
            .any(|(param, &ty)| param.ty.is_none() && self.unknown(ty));
        match waits {
            true => self.defer_closure(expr, closure),
            false => self.closure_body(expr, closure),
        }
        node
    }

    /// Checks the parameters and body of the closure written as `expr`
    /// against the types of its declaration `closure`.
    pub(super) fn closure_body(&mut self, expr: ExprId, closure: ClosureIndex) {
        let ast = self.ast();
        let span = self.span(expr);
        let ExprKind::Closure { params, body, .. } = &ast.ast[expr].kind else {
            let _ = self.internal(span, "a closure is written as something other than a closure");
            return;
        };
        let TyKind::Closure { params: param_tys, ret, .. } = self.kind(self.out[closure].ty) else {
            let _ = self.internal(span, "a closure has a type other than a closure type");
            return;
        };
        let mut pats: Vec<TPatId> = Vec::with_capacity(param_tys.len());
        for (index, param) in ast.ast.list(*params).iter().enumerate() {
            let ty = self.db.types.at(param_tys, index);
            let pat = self.pattern(param.pat, ty);
            self.decisions.push(Decision::Irrefutable { pat, in_let: false });
            pats.push(pat);
        }
        // The body returns from the closure, and cannot reach the loops
        // around it; a `defer` around it does not hold its body.
        let outer_ret = self.ret.replace(ret);
        let outer_loops = std::mem::take(&mut self.loops);
        let outer_defer = std::mem::replace(&mut self.in_defer, false);
        let outer_captured = self.captured.len();
        let captures = self.out[closure].captures;
        let locals: Vec<_> = (self.out.list(captures).iter())
            .filter_map(|&capture| match self.out[capture].kind {
                TExprKind::Local(local) => Some(local),
                _ => None,
            })
            .collect();
        self.captured.extend(locals);
        let body = self.check_expr(*body, ret);
        self.captured.truncate(outer_captured);
        self.ret = outer_ret;
        self.loops = outer_loops;
        self.in_defer = outer_defer;
        let pats = self.list(&pats);
        let decl = &mut self.out[closure];
        decl.params = pats;
        decl.body = body;
    }

    /// The parameter and return types a closure is expected to have: from
    /// a function type, from a generic parameter bounded by one, as in
    /// `F: type(fn(int): bool)`, or, for the argument of a generic
    /// parameter, from that parameter's `Call` bound, which waits on it.
    fn expected_signature(&mut self, hint: TyId) -> Option<(Vec<TyId>, TyId)> {
        match self.kind(hint) {
            TyKind::Var(_, VarKind::Any) => {
                // What is known by now may fix the bound's arguments, as the
                // receiver of `it.map(f)` fixes `Self::Item`.
                self.settle(false);
                let call = self.db.lang.call.def;
                let hint = self.shallow(hint);
                let waiting = self
                    .pending
                    .iter()
                    .find(|o| (o.bound.def == call) && (self.shallow(o.ty) == hint))?;
                let (bound, span) = (waiting.bound, waiting.span);
                let &Arg::Ty(args) = self.db.types.list(bound.args).first()? else { return None };
                let TyKind::Record { fields, .. } = self.kind(args) else { return None };
                let fields: Vec<TyId> = self.db.types.list(fields).iter().map(|&(_, t)| t).collect();
                // `I::Item` of a type still being inferred becomes a variable
                // its impl fixes, so the closure's body can use it.
                let params = fields.into_iter().map(|t| self.normalize(t, span)).collect();
                let ret = match self.db.types.list(bound.assoc).first() {
                    Some(&(_, ret)) => self.normalize(ret, span),
                    None => self.fresh(),
                };
                Some((params, ret))
            }
            TyKind::Fn { params, ret } => Some((self.db.types.list(params).to_vec(), ret)),
            TyKind::Param(param) => {
                let call = self.db.lang.call.def;
                let bounds = items::param_bounds(self.db, param);
                let bounds = crate::sema::traits::elaborate(self.db, bounds, hint);
                let bound = bounds.into_iter().find(|b| b.def == call)?;
                let &Arg::Ty(args) = self.db.types.list(bound.args).first()? else { return None };
                let TyKind::Record { fields, .. } = self.kind(args) else { return None };
                let params = self
                    .db
                    .types
                    .list(fields)
                    .iter()
                    .map(|&(_, t): &(Field, TyId)| t)
                    .collect();
                let ret = self.db.types.list(bound.assoc).first().map(|&(_, t)| t)?;
                Some((params, ret))
            }
            _ => None,
        }
    }
}
