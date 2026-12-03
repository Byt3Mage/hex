//! Type and constant inference variables for one body, with unification.

use super::{
    Const, ConstVar, GenericArg, Poly, TraitRef, Ty, TyKind,
    ty::{InferTy, TyFolder},
};
use crate::{db::Db, syntax::span::Span};

/// The bindings of a body's inference variables. Cloning it is how a
/// tentative unification is tried without committing.
#[derive(Clone, Debug, Default)]
pub(crate) struct InferCtx {
    tys: Vec<Option<Ty>>,
    consts: Vec<Option<Const>>,
    /// Integer-constant equalities that involve variables not yet bound,
    /// with the span that asked for them.
    pub deferred: Vec<(Const, Const, Span)>,
    /// The span charged for deferred equalities made by the next unification.
    pub span: Span,
}

impl InferCtx {
    fn fresh(&mut self, db: &mut Db, make: fn(u32) -> InferTy) -> Ty {
        let index = self.tys.len() as u32;
        self.tys.push(None);
        db.intern_ty(TyKind::Infer(make(index)))
    }

    pub fn var(&mut self, db: &mut Db) -> Ty {
        self.fresh(db, InferTy::Var)
    }

    pub fn int_var(&mut self, db: &mut Db) -> Ty {
        self.fresh(db, InferTy::Int)
    }

    pub fn float_var(&mut self, db: &mut Db) -> Ty {
        self.fresh(db, InferTy::Float)
    }

    /// A fresh constant: an integer polynomial variable when `int`, otherwise
    /// an opaque `bool`, `char` or enum variable.
    pub fn const_var(&mut self, int: bool) -> Const {
        let index = self.consts.len() as u32;
        self.consts.push(None);
        if int {
            Const::Int(Poly::var(ConstVar::Infer(index)))
        } else {
            Const::Param(ConstVar::Infer(index))
        }
    }

    /// Follows bindings at the top of `ty` only.
    pub fn shallow(&self, db: &Db, mut ty: Ty) -> Ty {
        while let TyKind::Infer(var) = db.ty(ty) {
            match self.tys[var.index() as usize] {
                Some(bound) => ty = bound,
                None => break,
            }
        }
        ty
    }

    /// Replaces every bound variable in `ty`.
    pub fn resolve(&self, db: &mut Db, ty: Ty) -> Ty {
        db.fold_ty(ty, &mut Resolver { infer: self })
    }

    pub fn resolve_const(&self, value: &Const) -> Const {
        match value {
            Const::Int(poly) => {
                let replace = |var: ConstVar| match var {
                    ConstVar::Infer(i) => match self.consts[i as usize].as_ref().map(|c| self.resolve_const(c)) {
                        Some(Const::Int(p)) => Some(p),
                        _ => None,
                    },
                    _ => None,
                };
                if poly.terms().any(|(m, _)| {
                    m.iter().any(
                        |v| matches!(v, ConstVar::Infer(i) if matches!(self.consts[*i as usize], Some(Const::Error))),
                    )
                }) {
                    return Const::Error;
                }
                poly.substitute(&replace).map_or(Const::Error, Const::Int)
            }
            Const::Param(ConstVar::Infer(i)) => match &self.consts[*i as usize] {
                Some(bound) => self.resolve_const(bound),
                None => value.clone(),
            },
            _ => value.clone(),
        }
    }

    pub fn resolve_trait_ref(&self, db: &mut Db, trait_ref: &TraitRef) -> TraitRef {
        db.fold_trait_ref(trait_ref, &mut Resolver { infer: self })
    }

    /// Whether `ty`, fully resolved, still mentions a variable.
    pub fn has_vars(&self, db: &mut Db, ty: Ty) -> bool {
        let resolved = self.resolve(db, ty);
        let mut finder = VarFinder { found: false };
        db.fold_ty(resolved, &mut finder);
        finder.found
    }

    fn occurs(&self, db: &mut Db, index: u32, ty: Ty) -> bool {
        let resolved = self.resolve(db, ty);
        let mut finder = Occurs { index, found: false };
        db.fold_ty(resolved, &mut finder);
        finder.found
    }

    pub fn unify(&mut self, db: &mut Db, a: Ty, b: Ty) -> bool {
        let a = self.shallow(db, a);
        let b = self.shallow(db, b);
        if a == b {
            return true;
        }
        let (ka, kb) = (db.ty(a).clone(), db.ty(b).clone());
        match (&ka, &kb) {
            (TyKind::Error, TyKind::Infer(var)) | (TyKind::Infer(var), TyKind::Error) => {
                let error = if matches!(ka, TyKind::Error) { a } else { b };
                self.tys[var.index() as usize] = Some(error);
                true
            }
            (TyKind::Error, _) | (_, TyKind::Error) => true,
            (TyKind::Infer(x), TyKind::Infer(y)) => match (x, y) {
                (InferTy::Var(i), _) => {
                    self.tys[*i as usize] = Some(b);
                    true
                }
                (_, InferTy::Var(j)) => {
                    self.tys[*j as usize] = Some(a);
                    true
                }
                (InferTy::Int(i), InferTy::Int(_)) | (InferTy::Float(i), InferTy::Float(_)) => {
                    self.tys[*i as usize] = Some(b);
                    true
                }
                _ => false,
            },
            (TyKind::Infer(var), _) => self.bind(db, *var, b),
            (_, TyKind::Infer(var)) => self.bind(db, *var, a),
            (TyKind::Adt { def: d1, args: a1 }, TyKind::Adt { def: d2, args: a2 }) => {
                d1 == d2 && self.unify_args(db, a1, a2)
            }
            (TyKind::Intrinsic { kind: k1, args: a1 }, TyKind::Intrinsic { kind: k2, args: a2 }) => {
                k1 == k2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| self.unify(db, *x, *y))
            }
            (TyKind::Owned(x), TyKind::Owned(y))
            | (TyKind::Raw(x), TyKind::Raw(y))
            | (TyKind::Ref(x), TyKind::Ref(y))
            | (TyKind::RefMut(x), TyKind::RefMut(y))
            | (TyKind::RefStatic(x), TyKind::RefStatic(y))
            | (TyKind::Optional(x), TyKind::Optional(y))
            | (TyKind::Slice(x), TyKind::Slice(y)) => self.unify(db, *x, *y),
            (TyKind::Array(x, n), TyKind::Array(y, m)) => self.unify(db, *x, *y) && self.unify_const(n, m),
            (TyKind::Fn { params: p1, ret: r1 }, TyKind::Fn { params: p2, ret: r2 }) => {
                p1.len() == p2.len()
                    && p1.iter().zip(p2).all(|(x, y)| self.unify(db, *x, *y))
                    && self.unify(db, *r1, *r2)
            }
            (TyKind::Struct(f1), TyKind::Struct(f2)) | (TyKind::Union(f1), TyKind::Union(f2)) => {
                f1.len() == f2.len()
                    && f1
                        .iter()
                        .zip(f2)
                        .all(|(x, y)| x.name == y.name && self.unify(db, x.ty, y.ty))
            }
            (TyKind::Dyn(b1), TyKind::Dyn(b2)) | (TyKind::Type(b1), TyKind::Type(b2)) => {
                b1.len() == b2.len() && b1.iter().zip(b2).all(|(x, y)| self.unify_trait_refs(db, x, y))
            }
            (TyKind::Projection { base: x, name: n }, TyKind::Projection { base: y, name: m }) => {
                n == m && self.unify(db, *x, *y)
            }
            (
                TyKind::Closure {
                    owner: o1,
                    index: i1,
                    params: p1,
                    ret: r1,
                    captures: c1,
                },
                TyKind::Closure {
                    owner: o2,
                    index: i2,
                    params: p2,
                    ret: r2,
                    captures: c2,
                },
            ) => {
                o1 == o2
                    && i1 == i2
                    && p1.len() == p2.len()
                    && c1.len() == c2.len()
                    && p1.iter().zip(p2).all(|(x, y)| self.unify(db, *x, *y))
                    && c1.iter().zip(c2).all(|(x, y)| self.unify(db, *x, *y))
                    && self.unify(db, *r1, *r2)
            }
            _ => false,
        }
    }

    fn bind(&mut self, db: &mut Db, var: InferTy, ty: Ty) -> bool {
        let fits = match var {
            InferTy::Var(_) => !self.occurs(db, var.index(), ty),
            InferTy::Int(_) => matches!(db.ty(ty), TyKind::Int(_)),
            InferTy::Float(_) => matches!(db.ty(ty), TyKind::Float(_)),
        };
        if fits {
            self.tys[var.index() as usize] = Some(ty);
        }
        fits
    }

    pub fn unify_args(&mut self, db: &mut Db, a: &[GenericArg], b: &[GenericArg]) -> bool {
        a.len() == b.len()
            && a.iter().zip(b).all(|(x, y)| match (x, y) {
                (GenericArg::Type(x), GenericArg::Type(y)) => self.unify(db, *x, *y),
                (GenericArg::Const(x), GenericArg::Const(y)) => self.unify_const(x, y),
                _ => false,
            })
    }

    pub fn unify_trait_refs(&mut self, db: &mut Db, a: &TraitRef, b: &TraitRef) -> bool {
        a.def == b.def
            && self.unify_args(db, &a.args, &b.args)
            && a.bindings.len() == b.bindings.len()
            && a.bindings
                .iter()
                .zip(&b.bindings)
                .all(|(x, y)| x.0 == y.0 && self.unify(db, x.1, y.1))
    }

    pub fn unify_const(&mut self, a: &Const, b: &Const) -> bool {
        let a = self.resolve_const(a);
        let b = self.resolve_const(b);
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Const::Error, _) | (_, Const::Error) => true,
            (Const::Param(ConstVar::Infer(i)), other) | (other, Const::Param(ConstVar::Infer(i))) => {
                self.consts[*i as usize] = Some(other.clone());
                true
            }
            (Const::Int(p), Const::Int(q)) => {
                if let Some(i) = single_var(p)
                    && !mentions(q, i)
                {
                    self.consts[i as usize] = Some(b.clone());
                    return true;
                }
                if let Some(i) = single_var(q)
                    && !mentions(p, i)
                {
                    self.consts[i as usize] = Some(a.clone());
                    return true;
                }
                if has_infer(p) || has_infer(q) {
                    self.deferred.push((a.clone(), b.clone(), self.span));
                    return true;
                }
                false
            }
            _ => false,
        }
    }

    /// Whether a constant still mentions an unbound variable.
    pub fn const_has_vars(&self, value: &Const) -> bool {
        match self.resolve_const(value) {
            Const::Int(poly) => has_infer(&poly),
            Const::Param(ConstVar::Infer(_)) => true,
            _ => false,
        }
    }
}

/// The variable a polynomial consists of, if it is exactly `1 * var`.
fn single_var(poly: &Poly) -> Option<u32> {
    let mut terms = poly.terms();
    match (terms.next(), terms.next()) {
        (Some(([ConstVar::Infer(i)], 1)), None) => Some(*i),
        _ => None,
    }
}

fn mentions(poly: &Poly, index: u32) -> bool {
    poly.terms().any(|(m, _)| m.contains(&ConstVar::Infer(index)))
}

fn has_infer(poly: &Poly) -> bool {
    poly.terms()
        .any(|(m, _)| m.iter().any(|v| matches!(v, ConstVar::Infer(_))))
}

struct Resolver<'a> {
    infer: &'a InferCtx,
}

impl TyFolder for Resolver<'_> {
    fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
        match db.ty(ty) {
            TyKind::Infer(var) => self.infer.tys[var.index() as usize].map(|bound| self.infer.resolve(db, bound)),
            _ => None,
        }
    }

    fn konst(&mut self, _db: &mut Db, value: &Const) -> Option<Const> {
        Some(self.infer.resolve_const(value))
    }
}

struct Occurs {
    index: u32,
    found: bool,
}

impl TyFolder for Occurs {
    fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
        if let TyKind::Infer(var) = db.ty(ty)
            && var.index() == self.index
        {
            self.found = true;
        }
        None
    }
}

struct VarFinder {
    found: bool,
}

impl TyFolder for VarFinder {
    fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
        if matches!(db.ty(ty), TyKind::Infer(_)) {
            self.found = true;
        }
        None
    }

    fn konst(&mut self, _db: &mut Db, value: &Const) -> Option<Const> {
        let found = match value {
            Const::Int(poly) => has_infer(poly),
            Const::Param(ConstVar::Infer(_)) => true,
            _ => false,
        };
        self.found |= found;
        None
    }
}
