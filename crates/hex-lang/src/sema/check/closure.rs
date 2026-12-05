//! Closures: `|a, b| body` and `|a: int|: int { body }`.
//!
//! Each closure has a type of its own, `TyKind::Closure`, holding its
//! parameter and return types and the types of the locals it captures.
//! Untyped parameters take their types from the function type the context
//! expects, if any, or are inferred from the body.
//!
//! A closure's body is part of the tree of the function that holds it,
//! as a `ClosureDecl`: it reads the locals it captures as the function's
//! own, which lowering turns into fields of the closure's environment.

use super::{Checker, Decision};
use crate::{
    sema::{
        items,
        thir::{ClosureDecl, TExprId, TExprKind, TPatId},
        ty::{ClosureId, Field, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    pub(super) fn closure(
        &mut self,
        expr: ExprId,
        params: &[Param],
        ret: Option<ExprId>,
        body: ExprId,
        hint: Option<TyId>,
    ) -> TExprId {
        let expected = hint.and_then(|hint| self.expected_signature(hint));
        let mut param_tys = Vec::with_capacity(params.len());
        let mut param_pats: Vec<TPatId> = Vec::with_capacity(params.len());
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
            let pat = self.pattern(param.pat, ty);
            self.decisions.push(Decision::Irrefutable(pat));
            param_pats.push(pat);
            param_tys.push(ty);
        }
        let ret_ty = match (ret, &expected) {
            (Some(written), _) => self.lower_ty(written),
            (None, Some((_, hinted))) => *hinted,
            (None, None) => self.fresh(),
        };
        // The body returns from the closure, and cannot reach the loops
        // around it.
        let outer_ret = std::mem::replace(&mut self.ret, ret_ty);
        let outer_loops = std::mem::take(&mut self.loops);
        let body = self.check_expr(body, ret_ty);
        self.ret = outer_ret;
        self.loops = outer_loops;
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
        let params = self.db.types.intern_list(&param_tys);
        let index = self.out.closures.len() as u32;
        let ty = self.intern(TyKind::Closure {
            id: ClosureId { owner: self.owner, index },
            args: self.args,
            params,
            ret: ret_ty,
            captures,
        });
        let (params, captures) = (self.list(&param_pats), self.list(&captured));
        let closure = self.new_closure(ClosureDecl { ty, params, body, captures, span });
        self.node(TExprKind::Closure(closure), ty, span)
    }

    /// The parameter and return types a closure is expected to have: from
    /// a function type, or from a generic parameter bounded by one, as in
    /// `F: type(fn(int): bool)`.
    fn expected_signature(&mut self, hint: TyId) -> Option<(Vec<TyId>, TyId)> {
        match self.kind(hint) {
            TyKind::Fn { params, ret } => Some((self.db.types.list(params).to_vec(), ret)),
            TyKind::Param(param) => {
                let call = self.core("Call");
                let bounds = items::param_bounds(self.db, param);
                let bounds = crate::sema::traits::elaborate(self.db, bounds, hint);
                let bound = bounds.into_iter().find(|b| b.def == call)?;
                let &crate::sema::ty::Arg::Ty(args) = self.db.types.list(bound.args).first()? else { return None };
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
