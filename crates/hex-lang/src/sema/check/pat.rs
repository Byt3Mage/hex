//! Patterns, in `let`, parameters, `match`, `if let`, `while let`, `for`,
//! and `catch`.
//!
//! A pattern is checked against the type of the value it matches. Matching
//! a struct, variant or optional through a reference looks through the
//! reference, and the bindings inside then bind by reference: `&` or
//! `&mut` as the reference was. A union's payload is never bound by
//! reference: through a reference, each binding inside the payload's
//! pattern copies its part, and a binding whose type is `Move` is an
//! error. A payload pattern that binds nothing only tests the payload.

use super::Checker;
use crate::{
    resolve::{LocalId, PatRes},
    sema::{
        errors::SemaErrorKind,
        thir::BindMode,
        traits,
        ty::{Field, TyId, TyKind, VarKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    /// Checks `pat` against `expected`, the type of the value it matches.
    pub(super) fn pattern(&mut self, pat: PatId, expected: TyId) {
        self.pattern_in(pat, expected, BindMode::Value);
    }

    fn pattern_in(&mut self, pat: PatId, expected: TyId, mode: BindMode) {
        let ast = self.ast();
        let kind = &ast.ast[pat].kind;
        // Patterns that look inside a value look through references first.
        let looks_inside = matches!(
            kind,
            PatKind::Struct { .. } | PatKind::EnumVariant(_) | PatKind::Present(_) | PatKind::Path(_)
        );
        if looks_inside && let TyKind::Ref { mutable, to } = self.kind(expected) {
            self.t().pat_ty.insert(pat, expected);
            let mode = match (mode, mutable) {
                (BindMode::Value | BindMode::RefMut, true) => BindMode::RefMut,
                _ => BindMode::Ref,
            };
            return self.pattern_in(pat, to, mode);
        }
        self.t().pat_ty.insert(pat, expected);
        let span = self.pat_span(pat);
        match kind {
            PatKind::Wild | PatKind::Error => {}
            PatKind::Bind { .. } => match self.res.pats.get(&pat).copied() {
                Some(PatRes::Binding(local)) => {
                    let ty = match mode {
                        BindMode::Value => expected,
                        BindMode::Ref => self.intern(TyKind::Ref { mutable: false, to: expected }),
                        BindMode::RefMut => self.intern(TyKind::Ref { mutable: true, to: expected }),
                    };
                    let local_ty = self.local_ty(local);
                    self.unify(span, local_ty, ty);
                    self.t().binds.insert(pat, mode);
                }
                Some(PatRes::Const(def)) => match self.db.const_type(def) {
                    Some(ty) => {
                        self.unify(span, expected, ty);
                    }
                    None => {
                        let name = self
                            .db
                            .name(self.db.def(def).name.expect("constants are named"))
                            .to_string();
                        self.error(span, SemaErrorKind::CyclicConstant { name });
                    }
                },
                None => {}
            },
            PatKind::Lit(value) => self.check_expr(*value, expected),
            PatKind::Path(path) => {
                let ty = self.expr(*path, Some(expected));
                self.unify(span, expected, ty);
            }
            PatKind::Range { start, end, .. } => {
                self.check_expr(*start, expected);
                self.check_expr(*end, expected);
            }
            PatKind::Struct { ty, fields, rest } => self.struct_pattern(pat, *ty, fields, *rest, expected, mode),
            PatKind::EnumVariant(name) => self.variant_pattern(pat, *name, expected),
            PatKind::Or(alternatives) => {
                for &alternative in alternatives {
                    self.pattern_in(alternative, expected, mode);
                }
            }
            PatKind::Present(inner) => match self.kind(expected) {
                TyKind::Optional(inner_ty) => self.pattern_in(*inner, inner_ty, mode),
                TyKind::Error => self.pattern_in(*inner, TyId::ERROR, mode),
                _ => {
                    let inner_ty = self.fresh();
                    let optional = self.intern(TyKind::Optional(inner_ty));
                    self.unify(span, expected, optional);
                    self.pattern_in(*inner, inner_ty, mode);
                }
            },
        }
    }

    fn variant_pattern(&mut self, pat: PatId, name: Ident, expected: TyId) {
        let span = self.pat_span(pat);
        match self.enum_variants(expected) {
            Some(variants) if variants.contains(&name.name) => {}
            Some(_) => {
                let (name, ty) = (self.db.name(name.name).to_string(), self.show(expected));
                self.error(span, SemaErrorKind::NoVariant { name, ty });
            }
            None => match self.kind(expected) {
                TyKind::Error => {}
                TyKind::Var(_, VarKind::Any) => self.error(span, SemaErrorKind::TypeAnnotationsNeeded),
                _ => self.mismatch_text(span, expected, "an enum"),
            },
        }
    }

    fn struct_pattern(
        &mut self,
        pat: PatId,
        ty: Option<ExprId>,
        fields: &[FieldPat],
        rest: bool,
        expected: TyId,
        mode: BindMode,
    ) {
        let span = self.pat_span(pat);
        let target = match ty {
            Some(ty) => {
                let named = self.named_type(ty);
                self.unify(span, expected, named);
                named
            }
            None => expected,
        };
        let Some(layout) = self.layout(span, target) else {
            for field in fields {
                let (FieldPat::Named { pat, .. } | FieldPat::Positional(pat)) = *field;
                self.pattern_in(pat, TyId::ERROR, mode);
            }
            return;
        };
        let positional = layout.fields.iter().any(|(f, _)| matches!(f, Field::Index(_)));
        let ast = self.ast();
        let mut seen = vec![false; layout.fields.len()];
        let mut next = 0;
        for field in fields {
            let (index, sub) = match *field {
                FieldPat::Named { name, pat: sub } => (self.pattern_field(&layout, name.name, sub), sub),
                FieldPat::Positional(sub) if positional => {
                    next += 1;
                    ((next <= layout.fields.len()).then_some(next - 1), sub)
                }
                // `.{ x }` is `.{ x: x }`.
                FieldPat::Positional(sub) => match ast.ast[sub].kind {
                    PatKind::Bind { name, .. } => (self.pattern_field(&layout, name.name, sub), sub),
                    _ => {
                        self.error(self.pat_span(sub), SemaErrorKind::MixedFields);
                        (None, sub)
                    }
                },
            };
            let Some(index) = index else {
                self.pattern_in(sub, TyId::ERROR, mode);
                continue;
            };
            seen[index] = true;
            let field_ty = layout.fields[index].1;
            match layout.union {
                // A union's payload is copied or moved, never borrowed.
                true => {
                    self.pattern_in(sub, field_ty, BindMode::Value);
                    if mode != BindMode::Value {
                        self.check_payload_bindings(sub);
                    }
                }
                false => self.pattern_in(sub, field_ty, mode),
            }
        }
        let count = seen.iter().filter(|s| **s).count();
        if layout.union {
            if count != 1 {
                self.error(span, SemaErrorKind::UnionNeedsOneField);
            }
        } else if !rest && (count < layout.fields.len()) {
            let missing: Vec<String> = layout
                .fields
                .iter()
                .zip(&seen)
                .filter(|(_, seen)| !**seen)
                .map(|((field, _), _)| match field {
                    Field::Named(name) => format!("`{}`", self.db.name(*name)),
                    Field::Index(index) => format!("`{index}`"),
                })
                .collect();
            let names = missing.join(", ");
            self.error(span, SemaErrorKind::MissingFields { names });
        }
    }

    /// The position of the field `name` for a pattern, reporting it at
    /// `at` when there is none.
    fn pattern_field(
        &mut self,
        layout: &super::construct::Layout,
        name: crate::syntax::symbol::Symbol,
        at: PatId,
    ) -> Option<usize> {
        let found = layout.fields.iter().position(|(f, _)| *f == Field::Named(name));
        if found.is_none() {
            let span = self.pat_span(at);
            let name = self.db.name(name).to_string();
            let ty = match layout.owner {
                Some(def) => self
                    .db
                    .name(self.db.def(def).name.expect("types are named"))
                    .to_string(),
                None => "this struct".to_string(),
            };
            self.error(span, SemaErrorKind::NoField { name, ty });
        }
        found
    }

    /// Checks the bindings inside `sub`, a pattern for a union payload that
    /// is reached through a reference. The payload cannot be borrowed, so
    /// each binding copies its part out, and a part that is `Move` cannot
    /// be taken at all. A pattern that binds nothing, such as `_` or a
    /// literal, only tests the payload, and a binding of a `Copy` part,
    /// such as an `int` field of a struct payload, takes nothing away.
    fn check_payload_bindings(&mut self, sub: PatId) {
        for (pat, local) in self.bindings(sub) {
            let local_ty = self.local_ty(local);
            let ty = self.resolved(local_ty);
            if traits::copy(self.db, ty) == Some(false) {
                self.error(self.pat_span(pat), SemaErrorKind::MovePayloadThroughRef);
            }
        }
    }

    /// The locals a pattern binds.
    pub(super) fn bound_locals(&self, pat: PatId) -> Vec<LocalId> {
        self.bindings(pat).into_iter().map(|(_, local)| local).collect()
    }

    /// The binding patterns inside `pat`, each with the local it binds.
    /// A local bound in each alternative of an or-pattern appears once
    /// per alternative.
    fn bindings(&self, pat: PatId) -> Vec<(PatId, LocalId)> {
        let mut out = Vec::new();
        self.collect_bindings(pat, &mut out);
        out
    }

    fn collect_bindings(&self, pat: PatId, out: &mut Vec<(PatId, LocalId)>) {
        match &self.parsed.ast[pat].kind {
            PatKind::Bind { .. } => {
                if let Some(PatRes::Binding(local)) = self.res.pats.get(&pat) {
                    out.push((pat, *local));
                }
            }
            PatKind::Struct { fields, .. } => {
                for field in fields {
                    let (FieldPat::Named { pat, .. } | FieldPat::Positional(pat)) = *field;
                    self.collect_bindings(pat, out);
                }
            }
            PatKind::Or(alternatives) => {
                for &alternative in alternatives {
                    self.collect_bindings(alternative, out);
                }
            }
            PatKind::Present(inner) => self.collect_bindings(*inner, out),
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Path(_)
            | PatKind::Range { .. }
            | PatKind::EnumVariant(_)
            | PatKind::Error => {}
        }
    }
}
