//! Deferred checking (section 7.2 of the language definition).
//!
//! A closure with a parameter whose type is neither written nor known from
//! the context, and a `.{ ... }` literal with named fields or no values and
//! no type known from the context, are not checked where they are written:
//! the code after them often decides the types they need, as a call of the
//! closure decides its parameters' types and a use of the literal decides
//! its struct. Each is given its type at once, the closure a closure type
//! of unknown parameter types and the literal an unknown type, and waits in
//! `Checker::later` with the state of the checker where it is written.
//!
//! Once the rest of the body is checked, the waiting items are checked one
//! at a time: the first, in source order, whose types are now known, since
//! checking it may decide the types another needs. When none is ready, the
//! first remaining one is checked as it stands: a closure's parameters are
//! inferred from its body, and a literal with no type is an error.

use crate::fx::HashMap;

use super::{Checker, LoopTarget};
use crate::{
    comptime::statics::StaticId,
    resolve::LocalId,
    sema::{
        errors::SemaErrorKind,
        thir::{ClosureIndex, TExprId, TLocal},
        ty::{TyId, TyKind},
    },
    syntax::ast::*,
};

/// A closure or literal waiting to be checked.
pub(super) struct Later {
    /// Where it is written, which orders the waiting items.
    start: u32,
    what: Waiting,
    context: Context,
}

/// What waits to be checked.
enum Waiting {
    /// The closure written as `expr`, whose parameters and body are
    /// checked into its `ClosureDecl`.
    Closure { expr: ExprId, closure: ClosureIndex },
    /// The struct literal written as `expr`, whose node `node` has the
    /// unknown type the literal is checked against.
    Literal { expr: ExprId, node: TExprId },
}

/// The state of the checker where a waiting item is written, restored to
/// check it.
pub(super) struct Context {
    ret: Option<TyId>,
    loops: HashMap<ExprId, LoopTarget>,
    unsafe_depth: u32,
    unevaluated: u32,
    unrolled: u32,
    in_defer: bool,
    /// Inside an unrolled `comptime for` copy, the locals in scope and the
    /// loops' items, which are the copy's own; `None` elsewhere, where the
    /// body's are the same at its end.
    copy: Option<Box<(HashMap<LocalId, TLocal>, HashMap<LocalId, StaticId>)>>,
}

impl Checker<'_> {
    /// Defers the closure written as `expr`, already given its type and
    /// declaration as `closure`.
    pub(super) fn defer_closure(&mut self, expr: ExprId, closure: ClosureIndex) {
        // The body returns from the closure and cannot reach the loops
        // around it, so the loops are not kept.
        let context = self.context(HashMap::default());
        let start = self.span(expr).start;
        self.later.push(Later {
            start,
            what: Waiting::Closure { expr, closure },
            context,
        });
    }

    /// Defers the struct literal written as `expr`, giving the node that
    /// stands for it.
    pub(super) fn defer_literal(&mut self, expr: ExprId) -> TExprId {
        let ty = self.fresh();
        let node = self.node_at(expr, super::TExprKind::Waiting, ty);
        let context = self.context(self.loops.clone());
        let start = self.span(expr).start;
        self.later.push(Later {
            start,
            what: Waiting::Literal { expr, node },
            context,
        });
        node
    }

    /// Checks every waiting item, as the module's documentation says.
    pub(super) fn check_later(&mut self) {
        while !self.later.is_empty() {
            self.settle(false);
            let mut pick = None;
            let mut first = 0;
            for i in 0..self.later.len() {
                let start = self.later[i].start;
                if start < self.later[first].start {
                    first = i;
                }
                let earlier = pick.is_none_or(|p: usize| start < self.later[p].start);
                if earlier && self.ready(i) {
                    pick = Some(i);
                }
            }
            let pick = pick.unwrap_or(first);
            let Later { what, context, .. } = self.later.swap_remove(pick);
            let outer = self.swap_context(context);
            match what {
                Waiting::Closure { expr, closure } => self.closure_body(expr, closure),
                Waiting::Literal { expr, node } => self.literal_later(expr, node),
            }
            self.swap_context(outer);
        }
    }

    /// Whether the types the waiting item `index` waits on are known.
    fn ready(&mut self, index: usize) -> bool {
        match self.later[index].what {
            Waiting::Closure { closure, .. } => {
                // Not a closure type: `closure_body` reports it once checked.
                let TyKind::Closure { params, .. } = self.kind(self.out[closure].ty) else { return true };
                (0..params.len()).all(|i| {
                    let ty = self.db.types.at(params, i);
                    !self.unknown(ty)
                })
            }
            Waiting::Literal { node, .. } => !self.unknown(self.out[node].ty),
        }
    }

    /// Checks the literal written as `expr` against the type of `node`, the
    /// node standing for it, which becomes the checked literal.
    fn literal_later(&mut self, expr: ExprId, node: TExprId) {
        let ty = self.out[node].ty;
        let ast = self.ast();
        let ExprKind::StructLit { fields, .. } = &ast.ast[expr].kind else {
            let span = self.span(expr);
            let reported = self.internal(span, "something other than a struct literal waits for its type");
            self.out[node].kind = super::TExprKind::Error(reported);
            return;
        };
        let inits = ast.ast.list(*fields);
        let checked = match self.unknown(ty) {
            false => {
                let checked = self.struct_lit(expr, None, inits, Some(ty));
                self.coerce_to(checked, ty)
            }
            true => {
                self.check_loosely(inits);
                let span = self.span(expr);
                let reported = self.error(span, SemaErrorKind::TypeAnnotationsNeeded);
                // Uses of the literal's value are not reported again.
                let error = self.error_ty(reported);
                let _ = self.infer.unify(&mut self.db.types, ty, error);
                self.error_node(span, reported)
            }
        };
        self.out[node] = self.out[checked];
    }

    /// The state of the checker here, with `loops` as the loops around.
    fn context(&self, loops: HashMap<ExprId, LoopTarget>) -> Context {
        let copy = (self.unrolled > 0).then(|| Box::new((self.scope.clone(), self.items.clone())));
        Context {
            ret: self.ret,
            loops,
            unsafe_depth: self.unsafe_depth,
            unevaluated: self.unevaluated,
            unrolled: self.unrolled,
            in_defer: self.in_defer,
            copy,
        }
    }

    /// Puts `context` in place, giving the state it replaces.
    fn swap_context(&mut self, context: Context) -> Context {
        let copy = context.copy.map(|copy| {
            let (scope, items) = *copy;
            let scope = std::mem::replace(&mut self.scope, scope);
            let items = std::mem::replace(&mut self.items, items);
            Box::new((scope, items))
        });
        Context {
            ret: std::mem::replace(&mut self.ret, context.ret),
            loops: std::mem::replace(&mut self.loops, context.loops),
            unsafe_depth: std::mem::replace(&mut self.unsafe_depth, context.unsafe_depth),
            unevaluated: std::mem::replace(&mut self.unevaluated, context.unevaluated),
            unrolled: std::mem::replace(&mut self.unrolled, context.unrolled),
            in_defer: std::mem::replace(&mut self.in_defer, context.in_defer),
            copy,
        }
    }
}
