//! The end of a body: what is left to decide once every expression has
//! been seen. Waiting requirements are decided, literals take their default
//! types and have their ranges checked, operators get their callees,
//! patterns are checked for exhaustiveness, and every type in the tree is
//! resolved, with any type still unknown reported once.

use std::rc::Rc;

use super::{Checker, Decision};
use crate::{
    diagnostics::Reported,
    resolve::DefId,
    sema::{
        errors::SemaErrorKind,
        exhaust,
        infer::Infer,
        poly::{OpTerm, Poly},
        predicates,
        subst::{self, Subst},
        tables::casts,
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
        // Defaults can let waiting requirements decide one another, as an
        // `Add` impl found for an `int` fixes the `Output` a `Format`
        // requirement waits on, so they are tried until none moves before
        // the last pass reports what is still unknown.
        self.settle(false);
        self.settle(true);
        let mut undecided = Vec::new();
        for decision in std::mem::take(&mut self.decisions) {
            match decision {
                Decision::Operator { node, op, lhs, args } => {
                    if !self.decide_operator(node, op, lhs, args) {
                        undecided.push(node);
                    }
                }
                Decision::Literal { node, lit } => self.check_literal(node, lit),
                Decision::Cast { node, value, from, to } => self.decide_cast(node, value, from, to),
                Decision::Irrefutable { pat, in_let } => self.check_irrefutable(pat, in_let),
                Decision::Match { node, scrutinee, arms } => self.check_match(node, scrutinee, &arms),
                Decision::Equal { span, owner, pred, assoc, to } => self.check_equal(span, owner, pred, assoc, to),
            }
        }
        self.resolve_tree();
        self.check_predicates();
        // An operator no trait answers is reported, as unsatisfied or as
        // unknown, by now: it becomes an error node, so no stand-in callee
        // is ever lowered.
        if !undecided.is_empty() {
            let diagnostics = std::mem::take(&mut self.out.diagnostics);
            let reported = self.db.reported_in(&diagnostics);
            self.out.diagnostics = diagnostics;
            for node in undecided {
                let reported = match reported {
                    Some(reported) => reported,
                    None => {
                        let span = self.out[node].span;
                        self.internal(span, "an operator no trait answers is left unreported")
                    }
                };
                self.out[node].kind = TExprKind::Error(reported);
            }
        }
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
        let mut methods: Vec<(Span, DefId, Vec<Arg>)> = Vec::new();
        self.out.walk(|node| {
            let (TExprKind::Fn(callee) | TExprKind::Call { callee, .. }) = self.out[node].kind else { return };
            let span = self.out[node].span;
            match callee {
                Callee::Fn { def, args } => uses.push((span, def, args)),
                // A trait method's instance lists the trait's arguments,
                // then `Self`, then its own (see `items::instance_params`).
                Callee::Trait { method, self_ty, trait_args, args } => {
                    let mut all = self.db.types.list(trait_args).to_vec();
                    all.push(Arg::Ty(self_ty));
                    all.extend_from_slice(self.db.types.list(args));
                    methods.push((span, method, all));
                }
                _ => {}
            }
        });
        for (span, method, all) in methods {
            let all = self.db.types.intern_list(&all);
            uses.push((span, method, all));
        }
        uses.sort_by_key(|(span, _, _)| span.start);
        for (span, def, args) in uses {
            if let Some(failed) = predicates::check(self.db, def, args, Some((self.file, span))) {
                let _ = self.report(failed);
            }
        }
    }

    /// Reports the number literal `node`, `lit`, when it does not fit its
    /// type (spec 9.3.2). A float fits when it rounds to a finite value of
    /// its type: one too small to tell from zero rounds to zero, as any
    /// float arithmetic does, and fits.
    fn check_literal(&mut self, node: TExprId, lit: Lit) {
        let node = &self.out[node];
        let (ty, span) = (node.ty, node.span);
        let negative = matches!(node.kind, TExprKind::Lit { negative: true, .. });
        let TyKind::Prim(prim) = self.kind(ty) else { return };
        let fits = match lit {
            Lit::Int(value) => {
                let Some((min, max)) = crate::sema::values::int_range(prim) else { return };
                let value = i128::from(value);
                let value = if negative { -value } else { value };
                (min..=max).contains(&value)
            }
            // The lexer refuses a literal too large for an `f64`, so only
            // an `f32` can be too small for one.
            Lit::Float(bits) => (prim != Prim::F32) || (f64::from_bits(bits) as f32).is_finite(),
            _ => true,
        };
        if !fits {
            let kind = match lit {
                Lit::Float(_) => "float",
                _ => "integer",
            };
            let value = match lit {
                // The value, `-` included, as the integer's range is.
                Lit::Int(value) if negative => format!("-{value}"),
                Lit::Int(value) => value.to_string(),
                _ => self.db.sources.get(self.file).text[span.range()].to_string(),
            };
            let ty = prim.name().to_string();
            let _ = self.error(span, SemaErrorKind::LiteralOutOfRange { kind, value, ty });
        }
    }

    /// Decides the operation of the cast `node` of `value` from `from` to
    /// `to` again, now that `from` is known.
    fn decide_cast(&mut self, node: TExprId, value: TExprId, from: TyId, to: TyId) {
        let (from, to) = (self.resolved(from), self.resolved(to));
        // `from` was an integer or float literal's type, which inference
        // makes an integer or float type, `i64` or `f64` by default, and
        // `to` is a type written out. The table allows a cast by the classes
        // of the two types, and the literal's class is among those of the
        // type it became, so the rule that allowed the cast still does.
        self.out[node].kind = match casts::cast(self.db, from, to) {
            Some(rule) => TExprKind::Cast { value, cast: rule.cast },
            None => {
                let span = self.out[node].span;
                TExprKind::Error(self.internal(
                    span,
                    "a cast allowed for a number literal is not once its type is known",
                ))
            }
        };
    }

    /// Decides what the operator `node` calls, now that its operand types
    /// are known, and sets it on the node.
    /// Whether a trait answered: `false` leaves the node to be made an
    /// error once the body's errors are all reported.
    fn decide_operator(&mut self, node: TExprId, op: crate::lang::OpTrait, lhs: TyId, args: List<Arg>) -> bool {
        let lhs = self.resolved(lhs);
        let args = self.resolve_args(args);
        let operator = self.db.lang.operator(op);
        let (trait_def, method) = (operator.def, operator.method);
        let decided = match traits::solve(self.db, trait_def, args, lhs) {
            Answer::Yes(found) if found.source == Source::Builtin => Callee::Primitive,
            Answer::Yes(found) => Callee::Trait {
                method,
                self_ty: lhs,
                trait_args: found.trait_args,
                args: List::EMPTY,
            },
            Answer::No | Answer::Unknown => return false,
        };
        let span = self.out[node].span;
        match &mut self.out[node].kind {
            TExprKind::Unary { callee, .. }
            | TExprKind::Binary { callee, .. }
            | TExprKind::CompoundAssign { callee, .. } => *callee = decided,
            _ => {
                let reported = self.internal(span, "an operator is decided for a node that is none");
                self.out[node].kind = TExprKind::Error(reported);
            }
        }
        true
    }

    /// Reports a use at `span` for which the two types that a `where` fact
    /// of `owner`, written as `pred`, says are one differ. Types still
    /// unknown are reported where they are.
    fn check_equal(&mut self, span: Span, owner: DefId, pred: crate::syntax::ast::ExprId, assoc: TyId, to: TyId) {
        let (a, b) = (self.resolved(assoc), self.resolved(to));
        if (a == b) || self.is_error(a) || self.is_error(b) || self.has_vars(a) || self.has_vars(b) {
            return;
        }
        let file = self.db.def(owner).file;
        let written = self.db.file_ast(file).ast[pred].span;
        let predicate = self.db.sources.get(file).text[written.range()].to_string();
        let values = format!(": `{}` is not `{}`", self.show(a), self.show(b));
        let _ = self.error(span, SemaErrorKind::WhereFailed { predicate, values });
    }

    /// Reports the pattern of a `let`, a parameter, a `for` or a `catch`
    /// binding that does not match every value. A `let`'s error offers
    /// `let ... else` too.
    fn check_irrefutable(&mut self, pat: TPatId, in_let: bool) {
        let ty = self.out[pat].ty;
        let ty = self.resolved(ty);
        let span = self.out[pat].span;
        match exhaust::missing(self.db, &self.out, &[pat], ty) {
            Ok(Some(missing)) => {
                let instead = match in_let {
                    true => "`let ... else`, `if let`, or `match`",
                    false => "`if let` or `match`",
                };
                let _ = self.error(span, SemaErrorKind::RefutablePattern { missing, instead });
            }
            Ok(None) => {}
            Err(what) => {
                let _ = self.internal(span, what);
            }
        }
    }

    /// Reports the `match` `node` when its unguarded arms miss a value of
    /// `scrutinee`.
    fn check_match(&mut self, node: TExprId, scrutinee: TyId, arms: &[(TPatId, bool)]) {
        let ty = self.resolved(scrutinee);
        let pats: Vec<TPatId> = arms.iter().filter(|(_, guarded)| !guarded).map(|&(p, _)| p).collect();
        let span = self.out[node].span;
        match exhaust::missing(self.db, &self.out, &pats, ty) {
            Ok(Some(missing)) => {
                let _ = self.error(span, SemaErrorKind::NonExhaustive { missing });
            }
            Ok(None) => {}
            Err(what) => {
                let _ = self.internal(span, what);
            }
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
        // An error the body has already leaves the types around it unknown.
        self.unknown_stand_in = self.db.reported_in(&out.diagnostics);
        let mut unknown: Option<Span> = None;
        for node in &mut out.exprs {
            self.finalizing_at = node.span;
            if let TExprKind::Waiting = node.kind {
                let what = "a struct literal is left waiting for its type";
                node.kind = TExprKind::Error(self.internal(node.span, what));
            }
            let (ty, mut known) = self.finalize(node.ty);
            node.ty = ty;
            // A generic argument still unknown, as the `T` of `W::K` for an
            // impl `W(T)`, leaves what the node names unknown.
            node.kind = match node.kind {
                TExprKind::Fn(callee) => TExprKind::Fn(self.finalize_callee(callee, &mut known)),
                TExprKind::Call { callee, args } => TExprKind::Call {
                    callee: self.finalize_callee(callee, &mut known),
                    args,
                },
                TExprKind::Unary { op, callee, operand } => TExprKind::Unary {
                    op,
                    callee: self.finalize_callee(callee, &mut known),
                    operand,
                },
                TExprKind::Binary { op, callee, lhs, rhs } => TExprKind::Binary {
                    op,
                    callee: self.finalize_callee(callee, &mut known),
                    lhs,
                    rhs,
                },
                TExprKind::CompoundAssign { op, callee, place, value } => TExprKind::CompoundAssign {
                    op,
                    callee: self.finalize_callee(callee, &mut known),
                    place,
                    value,
                },
                TExprKind::AssocConst(constant) => TExprKind::AssocConst(self.finalize_const(constant, &mut known)),
                TExprKind::Type(ty) => TExprKind::Type(self.finalize_into(ty, &mut known)),
                TExprKind::Is { ty, bounds } => TExprKind::Is { ty: self.finalize_into(ty, &mut known), bounds },
                kind => kind,
            };
            if !known && unknown.is_none_or(|first| node.span.start < first.start) {
                unknown = Some(node.span);
            }
        }
        for pat in &mut out.pats {
            self.finalizing_at = pat.span;
            pat.ty = self.finalize(pat.ty).0;
        }
        // A closure, a local or the body's value has no span of its own
        // here; one left unknown is reported at the body.
        let body_span = out.body.map_or_else(
            || self.db.def(self.owner).name_span,
            |body| out.exprs[body.index()].span,
        );
        self.finalizing_at = body_span;
        for closure in &mut out.closures {
            closure.ty = self.finalize(closure.ty).0;
        }
        for local in &mut out.locals {
            local.ty = self.finalize(local.ty).0;
        }
        out.value_ty = out.value_ty.map(|ty| self.finalize(ty).0);
        // A value left unknown, with no type unknown around it, is
        // reported at the first place it occurs.
        if let Some(span) = unknown
            && self.unknown_stand_in.is_none()
            && out.diagnostics.is_empty()
            && self.out.diagnostics.is_empty()
        {
            let _ = self.report_unknown(span);
        }
        self.unknown_stand_in = None;
        out.diagnostics.append(&mut self.out.diagnostics);
        out.diagnostics.sort_by_key(|d| d.span.start);
        self.out = out;
    }

    /// `ty` resolved, with any type variable left replaced by the error
    /// type, and whether it was fully known. The first type left unknown
    /// is reported at `finalizing_at`, unless the body has an error already.
    fn finalize(&mut self, ty: TyId) -> (TyId, bool) {
        let ty = self.resolved(ty);
        let ty = self.settle_values(ty);
        let (mut folded, found) = self.unknowns(ty);
        if self.db.types.contains_var(folded) {
            let reported = self.report_unknown(self.finalizing_at);
            self.unknown_stand_in = Some(reported);
            folded = self.unknowns(ty).0;
        }
        (Subst::normalize(self.db, folded), !found)
    }

    /// `ty` with each type variable left replaced by the error type made
    /// from `unknown_stand_in`, or kept when there is none yet, and
    /// whether any variable was left.
    fn unknowns(&mut self, ty: TyId) -> (TyId, bool) {
        let stand_in = self.unknown_stand_in.map(|reported| self.db.types.error(reported));
        let mut fold = Unknowns {
            checker_types: &mut self.db.types,
            infer: &self.infer,
            stand_in,
            found: false,
            failed: None,
        };
        let ty = fold.fold_ty(ty);
        let found = fold.found;
        if self.value_failure.is_none() {
            self.value_failure = fold.failed;
        }
        (ty, found)
    }

    /// Reports what is left unknown at `span`: a value that cannot be
    /// computed is named where it is written, and anything else is a type
    /// that needs an annotation.
    fn report_unknown(&mut self, span: Span) -> Reported {
        let failed = self
            .value_failure
            .take()
            .and_then(|(term, lhs, rhs)| subst::value_failed(self.db, &term, &lhs, &rhs));
        match failed {
            Some(diagnostic) => self.db.report(&mut self.out.diagnostics, diagnostic),
            None => self.error(span, SemaErrorKind::TypeAnnotationsNeeded),
        }
    }

    /// `finalize`, clearing `known` when the type is not fully known.
    fn finalize_into(&mut self, ty: TyId, known: &mut bool) -> TyId {
        let (ty, found) = self.finalize(ty);
        *known &= found;
        ty
    }

    fn finalize_args(&mut self, args: List<Arg>, known: &mut bool) -> List<Arg> {
        let mark = self.db.types.begin();
        for i in 0..args.len() {
            let arg = match self.db.types.at(args, i) {
                Arg::Ty(ty) => Arg::Ty(self.finalize_into(ty, known)),
                Arg::Value(value) => {
                    let value = self.infer.resolve_value(&mut self.db.types, value);
                    *known &= !self.infer.has_value_var(&self.db.types, value);
                    Arg::Value(value)
                }
            };
            self.db.types.push(arg);
        }
        self.db.types.finish(mark)
    }

    fn finalize_callee(&mut self, callee: Callee, known: &mut bool) -> Callee {
        match callee {
            Callee::Fn { def, args } => Callee::Fn { def, args: self.finalize_args(args, known) },
            Callee::Trait { method, self_ty, trait_args, args } => Callee::Trait {
                method,
                self_ty: self.finalize_into(self_ty, known),
                trait_args: self.finalize_args(trait_args, known),
                args: self.finalize_args(args, known),
            },
            Callee::Intrinsic { which, def, args } => {
                Callee::Intrinsic { which, def, args: self.finalize_args(args, known) }
            }
            other => other,
        }
    }

    fn finalize_const(&mut self, constant: ConstRef, known: &mut bool) -> ConstRef {
        match constant {
            ConstRef::Item { def, args } => ConstRef::Item { def, args: self.finalize_args(args, known) },
            ConstRef::Trait { item, self_ty, trait_args } => ConstRef::Trait {
                item,
                self_ty: self.finalize_into(self_ty, known),
                trait_args: self.finalize_args(trait_args, known),
            },
        }
    }
}

/// The fold that replaces type variables left unbound with `stand_in`,
/// the error type, noting that it found any variable left. Without a
/// stand-in, variables are kept: a search only asks whether there are any.
pub(super) struct Unknowns<'a> {
    pub checker_types: &'a mut Types,
    pub infer: &'a Infer,
    pub stand_in: Option<TyId>,
    pub found: bool,
    /// The first value left unresolved because an opaque term in it, such
    /// as `A / B` with `B` bound to 0, cannot be computed.
    pub failed: Option<(Rc<OpTerm>, Poly, Poly)>,
}

impl Fold for Unknowns<'_> {
    fn types(&mut self) -> &mut Types {
        self.checker_types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        // Nothing left unknown.
        if !self.checker_types.has_vars(ty) {
            return ty;
        }
        if let TyKind::Var(..) = self.checker_types.kind(ty) {
            self.found = true;
            return self.stand_in.unwrap_or(ty);
        }
        let folded = fold_kind(self.checker_types.kind(ty), self);
        self.checker_types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        let resolved = self.infer.resolve_value(self.checker_types, value);
        // A comptime term whose arguments are still unknown is unknown.
        if self.checker_types.poly(resolved).has_var_terms() {
            self.found = true;
            return resolved;
        }
        if self.infer.has_value_var(self.checker_types, resolved) {
            self.found = true;
            if self.failed.is_none() {
                self.failed = self.infer.failing_value(self.checker_types, value);
            }
        }
        resolved
    }
}
