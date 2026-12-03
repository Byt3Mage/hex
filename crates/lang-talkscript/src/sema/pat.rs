//! Type checking of patterns.

use super::{
    Const, ConstTy, Level, SemaErrorKind, Ty, TyKind,
    check::{Checker, value_ty},
    thir::*,
    ty::InferTy,
};
use crate::{
    resolve::{DefKind, PatRes},
    syntax::{ast::*, span::Span, symbol::Symbol},
};

impl Checker<'_> {
    /// Checks pattern `pat` against a value of type `expected`. `by_ref`
    /// is set below a match through a reference: bindings then bind
    /// references to the matched place, with that mutability.
    pub(crate) fn pat(&mut self, pat: PatId, expected: Ty, by_ref: Option<bool>) -> TPatId {
        let file = self.file.clone();
        let node = &file.ast[pat];
        let span = node.span;
        let expected = self.norm(expected);
        // Patterns that look inside a value see through references.
        let looks_inside = matches!(
            node.kind,
            PatKind::Lit(_)
                | PatKind::Path(_)
                | PatKind::Range { .. }
                | PatKind::Struct { .. }
                | PatKind::EnumVariant(_)
                | PatKind::Present(_)
        ) || matches!(node.kind, PatKind::Bind { .. } if matches!(self.res.pats.get(&pat), Some(PatRes::Const(_))));
        if looks_inside {
            let is_str_lit =
                matches!(&node.kind, PatKind::Lit(e) if matches!(file.ast[*e].kind, ExprKind::Lit(Lit::Str(_))));
            let peel = match self.db().ty(expected).clone() {
                TyKind::Ref(inner) | TyKind::RefStatic(inner) if !is_str_lit => Some((inner, false)),
                TyKind::RefMut(inner) if !is_str_lit => Some((inner, true)),
                _ => None,
            };
            if let Some((inner, mutable)) = peel {
                let inner_pat = self.pat(pat, inner, Some(mutable));
                return self.thir.add_pat(TPat {
                    kind: TPatKind::Deref { mutable, inner: inner_pat },
                    ty: expected,
                    span,
                });
            }
        }
        let kind = match &node.kind {
            PatKind::Wild => TPatKind::Wild,
            PatKind::Bind { .. } => match self.res.pats.get(&pat).copied() {
                Some(PatRes::Binding(local)) => {
                    let local_ty = match by_ref {
                        Some(true) => self.mk(TyKind::RefMut(expected)),
                        Some(false) => self.mk(TyKind::Ref(expected)),
                        None => expected,
                    };
                    let current = self.thir.locals[local.index()].ty;
                    self.expect_ty(span, current, local_ty);
                    TPatKind::Bind { local, by_ref }
                }
                Some(PatRes::Const(def)) => self.const_pat(def, expected, span),
                None => TPatKind::Error,
            },
            PatKind::Lit(expr) => self.lit_pat(*expr, expected, span),
            PatKind::Path(expr) => match self.res.names.get(expr).copied() {
                Some(crate::resolve::Res::Def(def)) if self.db().def(def).kind == DefKind::Const => {
                    self.const_pat(def, expected, span)
                }
                _ => match self.lower.eval(*expr) {
                    Level::Const(Const::Enum { def, variant }, _) => {
                        let ty = self.mk(TyKind::Adt { def, args: Vec::new() });
                        self.expect_ty(span, expected, ty);
                        let value = self.db().adt(def).variants.get(variant as usize).map_or(0, |v| v.value);
                        TPatKind::EnumValue(value)
                    }
                    Level::Error => TPatKind::Error,
                    _ => {
                        self.error(span, SemaErrorKind::NotAPattern);
                        TPatKind::Error
                    }
                },
            },
            PatKind::Range { start, end, inclusive } => self.range_pat(*start, *end, *inclusive, expected, span),
            PatKind::Struct { ty, fields, rest } => self.struct_pat(*ty, fields, *rest, expected, by_ref, span),
            PatKind::EnumVariant(name) => self.variant_pat(*name, expected, span),
            PatKind::Or(alts) => {
                let alts = alts.iter().map(|&alt| self.pat(alt, expected, by_ref)).collect();
                TPatKind::Or(alts)
            }
            PatKind::Present(inner) => {
                let inner_ty = match self.db().ty(expected).clone() {
                    TyKind::Optional(inner) => inner,
                    _ => {
                        let inner = self.infer.var(self.lower.db);
                        let optional = self.mk(TyKind::Optional(inner));
                        self.expect_ty(span, expected, optional);
                        inner
                    }
                };
                TPatKind::Present(self.pat(*inner, inner_ty, by_ref))
            }
            PatKind::Error => TPatKind::Error,
        };
        self.thir.add_pat(TPat { kind, ty: expected, span })
    }

    fn const_pat(&mut self, def: crate::resolve::DefId, expected: Ty, span: Span) -> TPatKind {
        match value_ty(self.lower.db, def) {
            Ok(ty) => {
                self.expect_ty(span, expected, ty);
                TPatKind::Const(def)
            }
            Err(()) => {
                let name = self.db().def_name(def);
                self.error(span, SemaErrorKind::ConstCycle { name });
                TPatKind::Error
            }
        }
    }

    fn lit_pat(&mut self, expr: ExprId, expected: Ty, span: Span) -> TPatKind {
        let file = self.file.clone();
        let (lit, negate) = match &file.ast[expr].kind {
            ExprKind::Lit(lit) => (*lit, false),
            ExprKind::Unary { op: UnOp::Neg, operand } => match file.ast[*operand].kind {
                ExprKind::Lit(lit) => (lit, true),
                _ => {
                    self.error(span, SemaErrorKind::NotAPattern);
                    return TPatKind::Error;
                }
            },
            _ => {
                self.error(span, SemaErrorKind::NotAPattern);
                return TPatKind::Error;
            }
        };
        let id = self.lit(lit, Some(expected), span, negate);
        let ty = self.ty_of(id);
        self.expect_ty(span, expected, ty);
        match self.thir.expr(id).kind {
            TExprKind::Lit(lit) => TPatKind::Lit(lit),
            _ => TPatKind::Error,
        }
    }

    /// The value of a range pattern bound: a literal, a negated literal, or a
    /// constant.
    fn range_bound(&mut self, expr: ExprId, expected: Ty) -> Option<i128> {
        let span = self.file.ast[expr].span;
        match self.lower.eval(expr) {
            Level::Const(Const::Int(poly), const_ty) => {
                let ty = match const_ty {
                    ConstTy::Int(Some(int)) => self.mk(TyKind::Int(int)),
                    _ => self.infer.int_var(self.lower.db),
                };
                self.expect_ty(span, expected, ty);
                let value = poly.as_constant();
                if value.is_none() {
                    self.error(span, SemaErrorKind::NotAPattern);
                }
                value
            }
            Level::Const(Const::Char(c), _) => {
                let ty = self.mk(TyKind::Char);
                self.expect_ty(span, expected, ty);
                Some(i128::from(u32::from(c)))
            }
            Level::Error => None,
            _ => {
                self.error(span, SemaErrorKind::NotAPattern);
                None
            }
        }
    }

    fn range_pat(&mut self, start: ExprId, end: ExprId, inclusive: bool, expected: Ty, span: Span) -> TPatKind {
        let lo = self.range_bound(start, expected);
        let hi = self.range_bound(end, expected);
        let (Some(lo), Some(hi)) = (lo, hi) else {
            return TPatKind::Error;
        };
        let hi = if inclusive { hi } else { hi - 1 };
        if lo > hi {
            self.error(span, SemaErrorKind::EmptyRangePattern);
            return TPatKind::Error;
        }
        TPatKind::Range { lo, hi }
    }

    fn variant_pat(&mut self, name: Ident, expected: Ty, span: Span) -> TPatKind {
        let variants: Option<Vec<(Symbol, i128)>> = match self.db().ty(expected).clone() {
            TyKind::Adt { def, .. } if self.db().def(def).kind == DefKind::Enum => {
                Some(self.db().adt(def).variants.iter().map(|v| (v.name, v.value)).collect())
            }
            TyKind::Enum { variants, .. } => Some(variants),
            _ => None,
        };
        let text = self.db().name(name.name).to_string();
        match variants {
            Some(variants) => match variants.iter().find(|(n, _)| *n == name.name) {
                Some(&(_, value)) => TPatKind::EnumValue(value),
                None => {
                    let ty = self.show(expected);
                    self.error(span, SemaErrorKind::NoSuchVariant { name: text, ty });
                    TPatKind::Error
                }
            },
            None => {
                if !matches!(self.db().ty(expected), TyKind::Error) {
                    self.error(span, SemaErrorKind::UninferredEnumLit { name: text });
                }
                TPatKind::Error
            }
        }
    }

    fn struct_pat(
        &mut self,
        ty: Option<ExprId>,
        fields: &[FieldPat],
        rest: bool,
        expected: Ty,
        by_ref: Option<bool>,
        span: Span,
    ) -> TPatKind {
        let target = match ty {
            Some(ty_expr) => {
                let ty = match self.lower.eval(ty_expr) {
                    Level::Type(t) => t,
                    Level::Ctor(def) => {
                        let args = self.fresh_args(def);
                        self.mk(TyKind::Adt { def, args })
                    }
                    Level::Error => return TPatKind::Error,
                    _ => {
                        self.error(span, SemaErrorKind::NotAPattern);
                        return TPatKind::Error;
                    }
                };
                self.expect_ty(span, expected, ty);
                self.norm(ty)
            }
            None => expected,
        };
        if matches!(self.db().ty(target), TyKind::Infer(InferTy::Var(_))) {
            if fields.iter().all(|f| matches!(f, FieldPat::Positional(_))) && !rest {
                let tys: Vec<super::FieldTy> = fields
                    .iter()
                    .map(|_| super::FieldTy { name: None, ty: self.infer.var(self.lower.db) })
                    .collect();
                let tuple = self.mk(TyKind::Struct(tys));
                self.expect_ty(span, target, tuple);
                return self.struct_pat(None, fields, rest, tuple, by_ref, span);
            }
            self.error(
                span,
                SemaErrorKind::CannotInfer { what: "the type of this pattern".to_string() },
            );
            return TPatKind::Error;
        }
        let Some((decl, is_union, owner)) = self.fields_of(target) else {
            if !matches!(self.db().ty(target), TyKind::Error) {
                let shown = self.show(target);
                self.error(span, SemaErrorKind::NotAStruct { ty: shown });
            }
            return TPatKind::Error;
        };
        let named = decl.iter().any(|f| f.0.is_some());
        let private = owner.is_some_and(|o| !self.can_see_private(o));
        let file = self.file.clone();
        let mut out: Vec<(u32, TPatId)> = Vec::new();
        for (position, field) in fields.iter().enumerate() {
            let (index, sub, field_span) = match field {
                FieldPat::Named { name, pat } => (decl.iter().position(|f| f.0 == Some(name.name)), *pat, name.span),
                FieldPat::Positional(sub) => {
                    let sub_span = file.ast[*sub].span;
                    if named {
                        match file.ast[*sub].kind {
                            PatKind::Bind { name, .. } => {
                                (decl.iter().position(|f| f.0 == Some(name.name)), *sub, sub_span)
                            }
                            _ => {
                                self.error(sub_span, SemaErrorKind::PositionalInNamed);
                                continue;
                            }
                        }
                    } else {
                        (Some(position), *sub, sub_span)
                    }
                }
            };
            let Some(index) = index else {
                let name = match field {
                    FieldPat::Named { name, .. } => self.db().name(name.name).to_string(),
                    FieldPat::Positional(sub) => match file.ast[*sub].kind {
                        PatKind::Bind { name, .. } => self.db().name(name.name).to_string(),
                        _ => position.to_string(),
                    },
                };
                let shown = self.show(target);
                self.error(field_span, SemaErrorKind::UnknownField { name, ty: shown });
                continue;
            };
            if private && !decl[index].2 {
                let name = decl[index]
                    .0
                    .map_or(index.to_string(), |n| self.lower.db.name(n).to_string());
                self.error(field_span, SemaErrorKind::PrivateField { name });
            }
            if out.iter().any(|(i, _)| *i as usize == index) {
                let name = decl[index]
                    .0
                    .map_or(index.to_string(), |n| self.lower.db.name(n).to_string());
                self.error(field_span, SemaErrorKind::DuplicateMember { name });
                continue;
            }
            let field_pat = self.pat(sub, decl[index].1, by_ref);
            out.push((index as u32, field_pat));
        }
        if is_union {
            if rest || out.len() != 1 {
                self.error(span, SemaErrorKind::UnionPattern);
                return TPatKind::Error;
            }
            let (index, pat) = out[0];
            return TPatKind::Union { index, pat };
        }
        if !rest && out.len() < decl.len() {
            let missing: Vec<String> = (0..decl.len())
                .filter(|i| !out.iter().any(|(j, _)| *j as usize == *i))
                .map(|i| decl[i].0.map_or(i.to_string(), |n| self.lower.db.name(n).to_string()))
                .collect();
            self.error(span, SemaErrorKind::MissingFields { names: missing.join(", ") });
        }
        out.sort_by_key(|(i, _)| *i);
        TPatKind::Struct { fields: out }
    }
}
