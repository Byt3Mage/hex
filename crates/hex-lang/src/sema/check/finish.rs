//! The end of a body: what is left to decide once every expression has
//! been seen. Waiting requirements are decided, literals take their default
//! types and have their ranges checked, operators get their callees,
//! patterns are checked for exhaustiveness, and every type in the tree is
//! resolved, with any type still unknown reported once.

use super::{Checker, Decision};
use crate::{
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        exhaust,
        infer::Infer,
        items, predicates,
        subst::Subst,
        thir::{Callee, ConstRef, TExprId, TExprKind, TPatId, Thir},
        traits::{self, Answer, Source},
        ty::{Arg, Fold, List, PolyId, Prim, TyId, TyKind, Types, fold_kind},
    },
    syntax::{ast::Lit, span::Span},
};

impl Checker<'_> {
    /// Finishes the body: checks the deferred closures and literals, decides
    /// what is left, gives literals their
    /// default types, checks literal ranges and exhaustiveness, and resolves
    /// every type in the tree.
    pub(super) fn finish(mut self) -> Thir {
        self.check_later();
        self.settle(false);
        self.infer.apply_defaults(&mut self.db.types);
        self.settle(true);
        for decision in std::mem::take(&mut self.decisions) {
            match decision {
                Decision::Operator { node, trait_def, method, lhs, args } => {
                    self.decide_operator(node, trait_def, method, lhs, args)
                }
                Decision::Literal { node, value } => self.check_literal(node, value),
                Decision::Irrefutable(pat) => self.check_irrefutable(pat),
                Decision::Match { node, scrutinee, arms } => self.check_match(node, scrutinee, &arms),
            }
        }
        self.resolve_tree();
        self.check_predicates();
        self.out
    }

    /// Computes the `where` predicates of every function this body calls
    /// or uses as a value with concrete arguments, reporting a failure at
    /// the use. Uses whose arguments depend on the body's own parameters
    /// are checked for each instance (see `mir::mono`).
    fn check_predicates(&mut self) {
        if !self.out.diagnostics.is_empty() {
            return;
        }
        let mut uses: Vec<(Span, DefId, List<Arg>)> = Vec::new();
        self.out.walk(|node| {
            if let TExprKind::Fn(Callee::Fn { def, args }) | TExprKind::Call { callee: Callee::Fn { def, args }, .. } =
                self.out[node].kind
            {
                uses.push((self.out[node].span, def, args));
            }
        });
        uses.sort_by_key(|(span, _, _)| span.start);
        for (span, def, args) in uses {
            if let Some(failed) = predicates::check(self.db, def, args, Some((self.file, span))) {
                self.report(failed);
            }
        }
    }

    /// Reports the integer literal `node`, of value `value`, when it does
    /// not fit its type.
    fn check_literal(&mut self, node: TExprId, value: u64) {
        let node = &self.out[node];
        let (ty, span) = (node.ty, node.span);
        let negative = matches!(node.kind, TExprKind::Lit { lit: Lit::Int(_), negative: true });
        let TyKind::Prim(prim) = self.kind(ty) else { return };
        let Some((min, max)) = int_range(prim) else { return };
        let value = i128::from(value);
        let value = if negative { -value } else { value };
        if (value < min) || (value > max) {
            let text = value.to_string();
            let ty = prim.name().to_string();
            self.error(span, SemaErrorKind::LiteralOutOfRange { value: text, ty });
        }
    }

    /// Decides what the operator `node` calls, now that its operand types
    /// are known, and sets it on the node.
    fn decide_operator(&mut self, node: TExprId, trait_def: DefId, method: &str, lhs: TyId, args: List<Arg>) {
        let lhs = self.resolved(lhs);
        let args = self.resolve_args(args);
        let name = self.db.interner.intern(method);
        let Some(method) = items::child_named(self.db, trait_def, name, DefKind::Fn) else { return };
        let decided = match traits::solve(self.db, trait_def, args, lhs) {
            Answer::Yes(found) if found.source == Source::Builtin => Callee::Primitive,
            Answer::Yes(found) => Callee::Trait {
                method,
                self_ty: lhs,
                trait_args: found.trait_args,
                args: List::EMPTY,
            },
            // Already reported as unsatisfied or needing an annotation.
            Answer::No | Answer::Unknown => return,
        };
        match &mut self.out[node].kind {
            TExprKind::Unary { callee, .. }
            | TExprKind::Binary { callee, .. }
            | TExprKind::CompoundAssign { callee, .. } => *callee = decided,
            _ => unreachable!("operators are decided for operator nodes"),
        }
    }

    /// Reports the pattern of a `let`, a parameter, a `for` or a `catch`
    /// binding that does not match every value.
    fn check_irrefutable(&mut self, pat: TPatId) {
        let ty = self.out[pat].ty;
        let ty = self.resolved(ty);
        if let Some(missing) = exhaust::missing(self.db, &self.out, &[pat], ty) {
            let span = self.out[pat].span;
            self.error(span, SemaErrorKind::RefutablePattern { missing });
        }
    }

    /// Reports the `match` `node` when its unguarded arms miss a value of
    /// `scrutinee`.
    fn check_match(&mut self, node: TExprId, scrutinee: TyId, arms: &[(TPatId, bool)]) {
        let ty = self.resolved(scrutinee);
        let pats: Vec<TPatId> = arms.iter().filter(|(_, guarded)| !guarded).map(|&(p, _)| p).collect();
        if let Some(missing) = exhaust::missing(self.db, &self.out, &pats, ty) {
            let span = self.out[node].span;
            self.error(span, SemaErrorKind::NonExhaustive { missing });
        }
    }

    /// Replaces every inference variable in the tree with what it stands
    /// for. A type still unknown becomes the error type, reported once, at
    /// the first place it occurs, unless the body has errors already: an
    /// error leaves the types around it unknown, and saying so again only
    /// repeats it. A per-instance check moves its locals as
    /// the body checked for every instance declares them.
    fn resolve_tree(&mut self) {
        let mut out = std::mem::take(&mut self.out);
        let mut unknown: Option<Span> = None;
        for node in &mut out.exprs {
            let (ty, known) = self.finalize(node.ty);
            if !known && unknown.is_none_or(|first| node.span.start < first.start) {
                unknown = Some(node.span);
            }
            node.ty = ty;
            node.kind = match node.kind {
                TExprKind::Fn(callee) => TExprKind::Fn(self.finalize_callee(callee)),
                TExprKind::Call { callee, args } => TExprKind::Call { callee: self.finalize_callee(callee), args },
                TExprKind::Unary { op, callee, operand } => {
                    TExprKind::Unary { op, callee: self.finalize_callee(callee), operand }
                }
                TExprKind::Binary { op, callee, lhs, rhs } => {
                    TExprKind::Binary { op, callee: self.finalize_callee(callee), lhs, rhs }
                }
                TExprKind::CompoundAssign { op, callee, place, value } => TExprKind::CompoundAssign {
                    op,
                    callee: self.finalize_callee(callee),
                    place,
                    value,
                },
                TExprKind::AssocConst(constant) => TExprKind::AssocConst(self.finalize_const(constant)),
                TExprKind::Type(ty) => TExprKind::Type(self.finalize(ty).0),
                TExprKind::Is { ty, bounds } => TExprKind::Is { ty: self.finalize(ty).0, bounds },
                kind => kind,
            };
        }
        for pat in &mut out.pats {
            pat.ty = self.finalize(pat.ty).0;
        }
        for closure in &mut out.closures {
            closure.ty = self.finalize(closure.ty).0;
        }
        for local in &mut out.locals {
            local.ty = self.finalize(local.ty).0;
            local.move_ty = local
                .source
                .zip(self.generic.as_ref())
                .and_then(|(source, generic)| generic.root_local(source).map(|found| generic[found].ty))
                .unwrap_or(local.ty);
        }
        out.value_ty = self.finalize(out.value_ty).0;
        let has_errors = !out.diagnostics.is_empty() || !self.out.diagnostics.is_empty();
        if let Some(span) = unknown
            && !has_errors
        {
            self.error(span, SemaErrorKind::TypeAnnotationsNeeded);
        }
        out.diagnostics.append(&mut self.out.diagnostics);
        out.diagnostics.sort_by_key(|d| d.span.start);
        self.out = out;
    }

    /// `ty` resolved, with any variable left replaced by the error type,
    /// and whether it was fully known.
    fn finalize(&mut self, ty: TyId) -> (TyId, bool) {
        let ty = self.resolved(ty);
        let mut fold = Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            found: false,
        };
        let ty = fold.fold_ty(ty);
        let found = fold.found;
        (Subst::normalize(self.db, ty), !found)
    }

    fn finalize_args(&mut self, args: List<Arg>) -> List<Arg> {
        let mark = self.db.types.begin();
        for i in 0..args.len() {
            let arg = match self.db.types.at(args, i) {
                Arg::Ty(ty) => Arg::Ty(self.finalize(ty).0),
                Arg::Value(value) => Arg::Value(self.infer.resolve_value(&mut self.db.types, value)),
            };
            self.db.types.push(arg);
        }
        self.db.types.finish(mark)
    }

    fn finalize_callee(&mut self, callee: Callee) -> Callee {
        match callee {
            Callee::Fn { def, args } => Callee::Fn { def, args: self.finalize_args(args) },
            Callee::Trait { method, self_ty, trait_args, args } => Callee::Trait {
                method,
                self_ty: self.finalize(self_ty).0,
                trait_args: self.finalize_args(trait_args),
                args: self.finalize_args(args),
            },
            Callee::Intrinsic { which, args } => Callee::Intrinsic { which, args: self.finalize_args(args) },
            other => other,
        }
    }

    fn finalize_const(&mut self, constant: ConstRef) -> ConstRef {
        match constant {
            ConstRef::Item { def, args } => ConstRef::Item { def, args: self.finalize_args(args) },
            ConstRef::Trait { item, self_ty, trait_args } => ConstRef::Trait {
                item,
                self_ty: self.finalize(self_ty).0,
                trait_args: self.finalize_args(trait_args),
            },
        }
    }
}

/// The inclusive range of an integer primitive, or `None` for other types.
fn int_range(prim: Prim) -> Option<(i128, i128)> {
    Some(match prim {
        Prim::I8 => (i128::from(i8::MIN), i128::from(i8::MAX)),
        Prim::I16 => (i128::from(i16::MIN), i128::from(i16::MAX)),
        Prim::I32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        Prim::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
        Prim::U8 => (0, i128::from(u8::MAX)),
        Prim::U16 => (0, i128::from(u16::MAX)),
        Prim::U32 => (0, i128::from(u32::MAX)),
        Prim::U64 => (0, i128::from(u64::MAX)),
        _ => return None,
    })
}

/// The fold that replaces variables left unbound with the error type,
/// noting that it did.
pub(super) struct Unknowns<'a> {
    pub checker_types: &'a mut Types,
    pub infer: &'a Infer,
    pub found: bool,
}

impl Fold for Unknowns<'_> {
    fn types(&mut self) -> &mut Types {
        self.checker_types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if let TyKind::Var(..) = self.checker_types.kind(ty) {
            self.found = true;
            return TyId::ERROR;
        }
        let folded = fold_kind(self.checker_types.kind(ty), self);
        self.checker_types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        let value = self.infer.resolve_value(self.checker_types, value);
        if self.infer.has_value_var(self.checker_types, value) {
            self.found = true;
        }
        value
    }
}
