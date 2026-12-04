//! Closures: `|a, b| body` and `|a: int|: int { body }`.
//!
//! Each closure has a type of its own, `TyKind::Closure`, holding its
//! parameter and return types and the types of the locals it captures.
//! Untyped parameters take their types from the function type the context
//! expects, if any, or are inferred from the body.

use super::{Checker, IrrefutableUse};
use crate::{
    sema::{
        items,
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
    ) -> TyId {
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
            self.pattern(param.pat, ty);
            self.irrefutable
                .push(IrrefutableUse { frame: self.frame, pat: param.pat, ty });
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
        let outer_breaks = std::mem::take(&mut self.breaks);
        self.check_expr(body, ret_ty);
        self.ret = outer_ret;
        self.breaks = outer_breaks;
        let captured = self.res.captures.get(&expr).cloned().unwrap_or_default();
        let captures: Box<[TyId]> = captured.iter().map(|&local| self.local_ty(local)).collect();
        let args = self.args.clone();
        self.intern(TyKind::Closure {
            id: ClosureId { owner: self.owner, expr, frame: self.frame },
            args,
            params: param_tys.into(),
            ret: ret_ty,
            captures,
        })
    }

    /// The parameter and return types a closure is expected to have: from
    /// a function type, or from a generic parameter bounded by one, as in
    /// `F: type(fn(int): bool)`.
    fn expected_signature(&mut self, hint: TyId) -> Option<(Vec<TyId>, TyId)> {
        match self.kind(hint) {
            TyKind::Fn { params, ret } => Some((params.to_vec(), ret)),
            TyKind::Param(param) => {
                let call = self.core("Call");
                let bounds = items::param_bounds(self.db, param);
                let bounds = crate::sema::traits::elaborate(self.db, &bounds, hint);
                let bound = bounds.into_iter().find(|b| b.def == call)?;
                let crate::sema::ty::Arg::Ty(args) = bound.args.first()? else { return None };
                let TyKind::Record { fields, .. } = self.kind(*args) else { return None };
                let params = fields.iter().map(|&(_, t): &(Field, TyId)| t).collect();
                let ret = bound.assoc.first().map(|&(_, t)| t)?;
                Some((params, ret))
            }
            _ => None,
        }
    }
}
