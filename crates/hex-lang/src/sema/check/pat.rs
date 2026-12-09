//! Patterns, in `let`, parameters, `match`, `if let`, `while let`, `for`,
//! and `catch`.
//!
//! A pattern is checked against the type of the value it matches, and
//! gives its pattern node. Matching a struct, variant or optional through a
//! reference, `null` included, looks through the reference with a `Deref`
//! node, and the bindings inside then bind by reference: `&` or `&mut` as
//! the reference was. A union's payload, and an optional's value, which is
//! the payload of a union of `null` and the value, is never bound by
//! reference: through a reference, each binding inside the payload's
//! pattern copies its part, and a binding whose type is `Move` is an error.
//! A payload pattern that binds nothing only tests the payload.

use super::Checker;
use crate::{
    diagnostics::Reported,
    resolve::PatRes,
    sema::{
        errors::SemaErrorKind,
        thir::{BindMode, FieldPat as TFieldPat, TExprId, TExprKind, TLocal, TPatId, TPatKind},
        traits,
        ty::{Field, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span},
};

impl Checker<'_> {
    /// Checks `pat` against `expected`, the type of the value it matches.
    pub(super) fn pattern(&mut self, pat: PatId, expected: TyId) -> TPatId {
        self.pattern_in(pat, expected, BindMode::Value)
    }

    /// Checks `pat`, whose bindings are declared with `var` when `mutable`.
    pub(super) fn binding_pattern(&mut self, pat: PatId, expected: TyId, mutable: bool) -> TPatId {
        let outer = std::mem::replace(&mut self.binding_var, mutable);
        let node = self.pattern(pat, expected);
        self.binding_var = outer;
        node
    }

    fn pattern_in(&mut self, pat: PatId, expected: TyId, mode: BindMode) -> TPatId {
        crate::stack::deep(|| {
            let ast = self.ast();
            let kind = &ast.ast[pat].kind;
            let span = self.pat_span(pat);
            // Patterns that look inside a value look through references first;
            // `null` does too, so it pairs with `v!` on a reference to an
            // optional.
            let looks_inside = match kind {
                PatKind::Struct { .. } | PatKind::EnumVariant(_) | PatKind::Present(_) | PatKind::Path(_) => true,
                PatKind::Lit(value) => matches!(ast.ast[*value].kind, ExprKind::Lit(Lit::Null)),
                _ => false,
            };
            if looks_inside && let TyKind::Ref { mutable, to } = self.kind(expected) {
                let mode = match (mode, mutable) {
                    (BindMode::Value | BindMode::RefMut, true) => BindMode::RefMut,
                    _ => BindMode::Ref,
                };
                let inner = self.pattern_in(pat, to, mode);
                return self.pat_node(TPatKind::Deref(inner), expected, span);
            }
            let kind = match kind {
                PatKind::Wild => TPatKind::Wild,
                PatKind::Error => TPatKind::Error(self.parse_error_at(span)),
                PatKind::Bind { .. } => self.bind_pattern(pat, expected, mode),
                PatKind::Lit(value) => match ast.ast[*value].kind {
                    ExprKind::Lit(Lit::Null) => {
                        // `null` is checked for its type, and tests for absence.
                        self.check_expr(*value, expected);
                        TPatKind::Null
                    }
                    _ => TPatKind::Value(self.check_expr(*value, expected)),
                },
                PatKind::Path(path) => {
                    let node = self.expr(*path, Some(expected));
                    let found = self.ty_of(node);
                    // A pattern of another type stands for its error, so
                    // nothing after reads it as a value of `expected`.
                    match (self.conform(span, expected, found), self.out[node].kind) {
                        (Err(reported), _) => TPatKind::Error(reported),
                        (Ok(()), TExprKind::EnumVariant(index)) => TPatKind::EnumVariant(index),
                        (Ok(()), _) => TPatKind::Value(node),
                    }
                }
                PatKind::Range { start, end, inclusive } => {
                    let lo = self.check_expr(*start, expected);
                    let hi = self.check_expr(*end, expected);
                    for bound in [lo, hi] {
                        if !self.is_constant_bound(bound) {
                            let span = self.out[bound].span;
                            let _ = self.error(span, SemaErrorKind::RangeBoundNotConstant);
                        }
                    }
                    TPatKind::Range { lo, hi, inclusive: *inclusive }
                }
                PatKind::Struct { ty, fields, rest } => {
                    self.struct_pattern(pat, *ty, ast.ast.list(*fields), *rest, expected, mode)
                }
                PatKind::EnumVariant(name) => self.variant_pattern(pat, *name, expected),
                PatKind::Or(alternatives) => {
                    let alternatives: Vec<TPatId> = ast
                        .ast
                        .list(*alternatives)
                        .iter()
                        .map(|&alternative| self.pattern_in(alternative, expected, mode))
                        .collect();
                    TPatKind::Or(self.list(&alternatives))
                }
                PatKind::Present(inner) => {
                    let mut mismatched = None;
                    let inner_ty = match self.kind(expected) {
                        TyKind::Optional(inner_ty) => inner_ty,
                        TyKind::Error(reported) => self.error_ty(reported),
                        _ => {
                            let inner_ty = self.fresh();
                            let optional = self.intern(TyKind::Optional(inner_ty));
                            mismatched = self.conform(span, expected, optional).err();
                            inner_ty
                        }
                    };
                    // An optional is a union of `null` and its value, so its
                    // value is copied or moved, never borrowed, as a union's
                    // payload is.
                    let node = self.pattern_in(*inner, inner_ty, BindMode::Value);
                    if mode != BindMode::Value {
                        self.check_payload_bindings(node);
                    }
                    match mismatched {
                        Some(reported) => TPatKind::Error(reported),
                        None => TPatKind::Present(node),
                    }
                }
            };
            self.pat_node(kind, expected, span)
        })
    }

    /// A name in a pattern: a binding, or a constant the value must equal.
    fn bind_pattern(&mut self, pat: PatId, expected: TyId, mode: BindMode) -> TPatKind {
        let span = self.pat_span(pat);
        match self.res.pats.get(&pat).copied() {
            Some(PatRes::Binding(local)) => {
                let ty = match mode {
                    BindMode::Value => expected,
                    BindMode::Ref => self.intern(TyKind::Ref { mutable: false, to: expected }),
                    BindMode::RefMut => self.intern(TyKind::Ref { mutable: true, to: expected }),
                };
                let local = self.declare(local);
                if self.binding_var {
                    self.out[local].mutable = true;
                }
                let local_ty = self.out[local].ty;
                self.unify(span, local_ty, ty);
                TPatKind::Bind { local, mode }
            }
            Some(PatRes::Const(def)) if !self.db.generics(def).params.is_empty() => {
                let name = crate::sema::display::def_name(self.db, def);
                let expected = self.db.generics(def).params.len();
                TPatKind::Error(self.error(span, SemaErrorKind::ParamConstWithoutArgs { name, expected }))
            }
            Some(PatRes::Const(def)) => match self.db.const_type(def) {
                Some(ty) => match self.conform(span, expected, ty) {
                    Ok(()) => TPatKind::Value(self.node(TExprKind::Const(def), ty, span)),
                    Err(reported) => TPatKind::Error(reported),
                },
                None => {
                    let name = crate::sema::display::def_name(self.db, def);
                    TPatKind::Error(self.error(span, SemaErrorKind::CyclicConstant { name }))
                }
            },
            None => TPatKind::Error(self.unresolved_at(span)),
        }
    }

    fn variant_pattern(&mut self, pat: PatId, name: Ident, expected: TyId) -> TPatKind {
        let span = self.pat_span(pat);
        match self.enum_variants(expected) {
            Some(variants) => match variants.iter().position(|v| *v == name.name) {
                Some(index) => TPatKind::EnumVariant(index as u32),
                None => {
                    let (name, ty) = (self.db.name(name.name).to_string(), self.show(expected));
                    TPatKind::Error(self.error(span, SemaErrorKind::NoVariant { name, ty }))
                }
            },
            None => TPatKind::Error(match self.kind(expected) {
                TyKind::Error(reported) => reported,
                TyKind::Var(_, VarKind::Any) => self.error(span, SemaErrorKind::TypeAnnotationsNeeded),
                _ => self.mismatch_text(span, expected, "an enum"),
            }),
        }
    }

    /// Whether a range pattern's bound is known when the program is
    /// compiled: a literal, a constant or an enum variant. A literal with
    /// a `-` before it is one negative literal.
    fn is_constant_bound(&self, bound: TExprId) -> bool {
        matches!(
            self.out[bound].kind,
            TExprKind::Lit { .. }
                | TExprKind::Const(_)
                | TExprKind::AssocConst(_)
                | TExprKind::ConstParam(_)
                | TExprKind::EnumVariant(_)
                | TExprKind::Static(_)
                | TExprKind::Error(_)
        )
    }

    fn struct_pattern(
        &mut self,
        pat: PatId,
        ty: Option<ExprId>,
        fields: &[FieldPat],
        rest: bool,
        expected: TyId,
        mode: BindMode,
    ) -> TPatKind {
        let span = self.pat_span(pat);
        // A pattern naming another type is still checked against the type
        // it names, for the errors inside it and its bindings' types, and
        // then stands for its error.
        let mut mismatched = None;
        let target = match ty {
            Some(ty) => {
                let named = self.named_type(ty);
                mismatched = self.conform(span, expected, named).err();
                named
            }
            None => expected,
        };
        let layout = match self.layout(span, target) {
            Ok(layout) => layout,
            Err(reported) => {
                let error = self.error_ty(reported);
                for field in fields {
                    let (FieldPat::Named { pat, .. } | FieldPat::Positional(pat)) = *field;
                    self.pattern_in(pat, error, mode);
                }
                return TPatKind::Error(reported);
            }
        };
        let positional = layout.fields.iter().any(|(f, _)| matches!(f, Field::Index(_)));
        let ast = self.ast();
        let mut seen = vec![false; layout.fields.len()];
        let mut checked: Vec<TFieldPat> = Vec::new();
        let mut next = 0;
        for field in fields {
            let (index, sub) = match *field {
                FieldPat::Named { name, pat: sub } => (self.pattern_field(&layout, name.name, sub), sub),
                FieldPat::Positional(sub) if positional => {
                    next += 1;
                    let index = match next <= layout.fields.len() {
                        true => Ok(next - 1),
                        false => Err(self.too_many_fields(span, &layout, fields)),
                    };
                    (index, sub)
                }
                // `.{ x }` is `.{ x: x }`.
                FieldPat::Positional(sub) => match ast.ast[sub].kind {
                    PatKind::Bind { name, .. } => (self.pattern_field(&layout, name.name, sub), sub),
                    _ => {
                        let at = self.pat_span(sub);
                        (Err(self.error(at, SemaErrorKind::MixedFields)), sub)
                    }
                },
            };
            let index = match index {
                Ok(index) => index,
                Err(reported) => {
                    mismatched.get_or_insert(reported);
                    let error = self.error_ty(reported);
                    self.pattern_in(sub, error, mode);
                    continue;
                }
            };
            seen[index] = true;
            let field_ty = layout.fields[index].1;
            let node = match layout.union {
                // A union's payload is copied or moved, never borrowed.
                true => {
                    let node = self.pattern_in(sub, field_ty, BindMode::Value);
                    if mode != BindMode::Value {
                        self.check_payload_bindings(node);
                    }
                    node
                }
                false => self.pattern_in(sub, field_ty, mode),
            };
            checked.push(TFieldPat { index: index as u32, pat: node });
        }
        // The fields are counted only in a pattern of the right type whose
        // fields all exist; otherwise the pattern stands for its error.
        if let Some(reported) = mismatched {
            return TPatKind::Error(reported);
        }
        let count = seen.iter().filter(|s| **s).count();
        if layout.union {
            if rest {
                return TPatKind::Error(self.error(span, SemaErrorKind::UnionPatternRest));
            }
            let (1, Some(field)) = (count, checked.first()) else {
                return TPatKind::Error(self.error(span, SemaErrorKind::UnionNeedsOneField));
            };
            return TPatKind::UnionVariant { index: field.index, payload: Some(field.pat) };
        }
        if !rest && (count < layout.fields.len()) {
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
            let _ = self.error(span, SemaErrorKind::MissingFields { names });
        }
        TPatKind::Struct { fields: self.list(&checked) }
    }

    /// The position of the field `name` for a pattern, or the proof that
    /// there is none, reported at `at`.
    fn pattern_field(
        &mut self,
        layout: &super::construct::Layout,
        name: crate::syntax::symbol::Symbol,
        at: PatId,
    ) -> Result<usize, Reported> {
        if let Some(found) = layout.fields.iter().position(|(f, _)| *f == Field::Named(name)) {
            return Ok(found);
        }
        let span = self.pat_span(at);
        let name = self.db.name(name).to_string();
        let ty = self.layout_name(layout);
        Err(self.error(span, SemaErrorKind::NoField { name, ty }))
    }

    /// The proof for a positional pattern with more fields than its
    /// struct, reported at `span`.
    fn too_many_fields(
        &mut self,
        span: crate::syntax::span::Span,
        layout: &super::construct::Layout,
        fields: &[FieldPat],
    ) -> Reported {
        let expected = layout.fields.len();
        let found = fields
            .iter()
            .filter(|field| matches!(field, FieldPat::Positional(_)))
            .count();
        self.error(span, SemaErrorKind::WrongFieldCount { expected, found })
    }

    /// The name of the struct or union `layout` is of, for messages.
    fn layout_name(&mut self, layout: &super::construct::Layout) -> String {
        match layout.owner.and_then(|def| self.db.def(def).name) {
            Some(name) => self.db.name(name).to_string(),
            None => "this struct".to_string(),
        }
    }

    /// Checks the bindings inside `sub`, a pattern for a union payload that
    /// is reached through a reference. The payload cannot be borrowed, so
    /// each binding copies its part out, and a part that is `Move` cannot
    /// be taken at all. A pattern that binds nothing, such as `_` or a
    /// literal, only tests the payload, and a binding of a `Copy` part,
    /// such as an `int` field of a struct payload, takes nothing away.
    fn check_payload_bindings(&mut self, sub: TPatId) {
        let mut bindings = Vec::new();
        self.bindings(sub, &mut bindings);
        for (span, local) in bindings {
            let local_ty = self.out[local].ty;
            let ty = self.resolved(local_ty);
            if traits::copy(self.db, ty) == Some(false) {
                let _ = self.error(span, SemaErrorKind::MovePayloadThroughRef);
            }
        }
    }

    /// The bindings inside `pat`, each with where it is written. A local
    /// bound in each alternative of an or-pattern appears once per
    /// alternative.
    fn bindings(&self, pat: TPatId, out: &mut Vec<(Span, TLocal)>) {
        crate::stack::deep(|| match self.out[pat].kind {
            TPatKind::Bind { local, .. } => out.push((self.out[pat].span, local)),
            TPatKind::Deref(inner) | TPatKind::Present(inner) => self.bindings(inner, out),
            TPatKind::UnionVariant { payload, .. } => {
                if let Some(payload) = payload {
                    self.bindings(payload, out);
                }
            }
            TPatKind::Struct { fields } => {
                for field in self.out.list(fields) {
                    self.bindings(field.pat, out);
                }
            }
            TPatKind::Or(alternatives) => {
                for &alternative in self.out.list(alternatives) {
                    self.bindings(alternative, out);
                }
            }
            TPatKind::Wild
            | TPatKind::Value(_)
            | TPatKind::Null
            | TPatKind::Range { .. }
            | TPatKind::EnumVariant(_)
            | TPatKind::Error(_) => {}
        })
    }
}
