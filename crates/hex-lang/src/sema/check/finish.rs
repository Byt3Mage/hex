//! The end of a body: what is left to decide once every expression has
//! been seen. Waiting requirements are decided, literals take their default
//! types and have their ranges checked, operators get their callees,
//! patterns are checked for exhaustiveness, and every recorded type is
//! resolved, with any type still unknown reported once.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        exhaust,
        infer::Infer,
        items,
        poly::Poly,
        predicates,
        thir::{Callee, TypedBody, Value},
        traits::{self, Answer, Source},
        ty::{Arg, Fold, Prim, TyId, TyKind, Types},
    },
    syntax::{ast::*, span::Span},
};

impl Checker<'_> {
    /// Finishes the body: decides what is left, gives literals their
    /// default types, checks literal ranges and exhaustiveness, and resolves
    /// every recorded type.
    pub(super) fn finish(mut self) -> TypedBody {
        self.settle(false);
        self.infer.apply_defaults(&mut self.db.types);
        self.settle(true);
        self.check_literals();
        self.decide_operators();
        self.check_patterns();
        self.resolve_tables();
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
        let mut uses: Vec<(ExprId, DefId, Box<[Arg]>)> = Vec::new();
        for frame in &self.out.frames {
            let tables = &frame.tables;
            for (&expr, callee) in &tables.calls {
                if let Callee::Fn { def, args } = callee {
                    uses.push((expr, *def, args.clone()));
                }
            }
            // A function that is called is checked at the call.
            let callees: Vec<ExprId> = tables
                .calls
                .keys()
                .filter_map(|&call| match self.parsed.ast[call].kind {
                    ExprKind::Call { callee, .. } => Some(callee),
                    _ => None,
                })
                .collect();
            for (&expr, value) in &tables.values {
                if let Value::Item(Callee::Fn { def, args }) = value
                    && !callees.contains(&expr)
                {
                    uses.push((expr, *def, args.clone()));
                }
            }
        }
        uses.sort_by_key(|(expr, _, _)| self.span(*expr).start);
        for (expr, def, args) in uses {
            let at = (self.file, self.span(expr));
            if let Some(failed) = predicates::check(self.db, def, &args, Some(at)) {
                self.report(failed);
            }
        }
    }

    /// Reports integer literals that do not fit their type.
    fn check_literals(&mut self) {
        for literal in std::mem::take(&mut self.literals) {
            let ty = self.out.tables(literal.frame).expr_ty[&literal.expr];
            let TyKind::Prim(prim) = self.kind(ty) else { continue };
            let Some((min, max)) = int_range(prim) else { continue };
            let value = i128::from(literal.value);
            let value = if literal.negative { -value } else { value };
            if (value < min) || (value > max) {
                let text = value.to_string();
                let ty = prim.name().to_string();
                let span = self.span(literal.expr);
                self.error(span, SemaErrorKind::LiteralOutOfRange { value: text, ty });
            }
        }
    }

    /// Decides what each overloadable operator calls, now that its operand
    /// types are known.
    fn decide_operators(&mut self) {
        for operator in std::mem::take(&mut self.operators) {
            let lhs = self.resolved(operator.lhs);
            let args: Box<[Arg]> = operator.args.iter().map(|a| self.resolve_arg(a)).collect();
            let name = self.db.interner.intern(operator.method);
            let Some(method) = items::child_named(self.db, operator.trait_def, name, DefKind::Fn) else {
                continue;
            };
            let callee = match traits::solve(self.db, operator.trait_def, &args, lhs) {
                Answer::Yes(found) if found.source == Source::Builtin => Callee::Primitive,
                Answer::Yes(found) => Callee::Trait {
                    method,
                    self_ty: lhs,
                    trait_args: found.trait_args,
                    args: Box::new([]),
                },
                // Already reported as unsatisfied or needing an annotation.
                Answer::No | Answer::Unknown => continue,
            };
            self.out.frames[operator.frame.index()]
                .tables
                .calls
                .insert(operator.expr, callee);
        }
    }

    /// Checks that every `match` is exhaustive and every `let`, parameter
    /// and `for` pattern is irrefutable.
    fn check_patterns(&mut self) {
        for check in std::mem::take(&mut self.irrefutable) {
            let ty = self.resolved(check.ty);
            let tables = self.out.tables(check.frame);
            if let Some(missing) = exhaust::missing(self.db, &self.parsed.ast, &self.res, tables, &[check.pat], ty) {
                let span = self.pat_span(check.pat);
                self.error(span, SemaErrorKind::RefutablePattern { missing });
            }
        }
        for check in std::mem::take(&mut self.matches) {
            let ty = self.resolved(check.scrutinee);
            let pats: Vec<PatId> = check
                .arms
                .iter()
                .filter(|(_, guarded)| !guarded)
                .map(|&(p, _)| p)
                .collect();
            let tables = self.out.tables(check.frame);
            if let Some(missing) = exhaust::missing(self.db, &self.parsed.ast, &self.res, tables, &pats, ty) {
                let span = self.span(check.expr);
                self.error(span, SemaErrorKind::NonExhaustive { missing });
            }
        }
    }

    /// Replaces every inference variable in the tables with what it stands
    /// for. A type still unknown becomes the error type, reported once, at
    /// the first place it occurs.
    fn resolve_tables(&mut self) {
        let mut out = std::mem::take(&mut self.out);
        let mut unknown: Option<Span> = None;
        for frame in &mut out.frames {
            let tables = &mut frame.tables;
            let mut by_span: Vec<(ExprId, TyId)> = tables.expr_ty.iter().map(|(&e, &t)| (e, t)).collect();
            by_span.sort_by_key(|(expr, _)| self.span(*expr).start);
            for (expr, ty) in by_span {
                let (ty, known) = self.finalize(ty);
                if !known && unknown.is_none_or(|first| self.span(expr).start < first.start) {
                    unknown = Some(self.span(expr));
                }
                tables.expr_ty.insert(expr, ty);
            }
            for ty in tables.pat_ty.values_mut().chain(tables.local_ty.values_mut()) {
                *ty = self.finalize(*ty).0;
            }
            for (_, ty) in tables.coerced.values_mut() {
                *ty = self.finalize(*ty).0;
            }
            for callee in tables.calls.values_mut() {
                *callee = self.finalize_callee(callee.clone());
            }
            for value in tables.values.values_mut() {
                *value = match value.clone() {
                    Value::Item(callee) => Value::Item(self.finalize_callee(callee)),
                    Value::Variant { ty, index } => Value::Variant { ty: self.finalize(ty).0, index },
                    Value::Type(ty) => Value::Type(self.finalize(ty).0),
                    other => other,
                };
            }
            for test in tables.tests.values_mut() {
                test.ty = self.finalize(test.ty).0;
            }
        }
        out.value_ty = self.finalize(out.value_ty).0;
        if let Some(span) = unknown {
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
        (ty, !fold.found)
    }

    fn finalize_args(&mut self, args: &[Arg]) -> Box<[Arg]> {
        args.iter()
            .map(|arg| match arg {
                Arg::Ty(ty) => Arg::Ty(self.finalize(*ty).0),
                Arg::Value(value) => Arg::Value(self.infer.resolve_value(value)),
            })
            .collect()
    }

    fn finalize_callee(&mut self, callee: Callee) -> Callee {
        match callee {
            Callee::Fn { def, args } => Callee::Fn { def, args: self.finalize_args(&args) },
            Callee::Trait { method, self_ty, trait_args, args } => Callee::Trait {
                method,
                self_ty: self.finalize(self_ty).0,
                trait_args: self.finalize_args(&trait_args),
                args: self.finalize_args(&args),
            },
            Callee::Intrinsic { which, args } => Callee::Intrinsic { which, args: self.finalize_args(&args) },
            other => other,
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
    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if let TyKind::Var(..) = self.checker_types.kind(ty) {
            self.found = true;
            return TyId::ERROR;
        }
        let folded = self.checker_types.kind(ty).clone().fold(self);
        self.checker_types.intern(folded)
    }

    fn fold_value(&mut self, value: &Poly) -> Poly {
        let value = self.infer.resolve_value(value);
        if self.infer.has_value_var(&value) {
            self.found = true;
        }
        value
    }
}
