//! Type inference for one body: inference variables and unification.
//!
//! When the checker meets a type it does not know yet, such as the type of
//! `let x = List::new();`, it makes a variable for it. `unify` records that
//! two types must be equal, binding variables as it goes, and `resolve`
//! gives a type with every bound variable replaced. Inference is plain
//! Hindley–Milner without let-generalisation: a variable stands for one
//! type for the whole body.
//!
//! Integer and float literals get variables restricted to integer or float
//! types. At the end of the body, `apply_defaults` makes any still unbound
//! `int` and `float`, as the syntax doc says for unconstrained literals.
//!
//! Values in types, such as the `N` of `fn first<N: int>(a: [int; N])`,
//! have variables too: `fresh_value` gives a polynomial that is a single
//! value variable, and unifying `[int; N]` with `[int; 3]` binds it.
//!
//! Unification is equality only. Coercions, such as `never` to any type or
//! `&mut T` to `&T`, are decided before unifying, in `coerce`.

pub use super::ty::VarKind;
use super::{
    poly::{OpTerm, Poly},
    ty::{Arg, Fold, GenericId, List, PolyId, Prim, TraitRefId, TyId, TyKind, Types, VarId, fold_kind},
};
use std::rc::Rc;

use crate::resolve::DefId;

/// The owner of value variables. A value variable is written as a generic
/// parameter of this definition, which no real definition can be, so
/// polynomials need nothing new to hold one.
pub const VALUE_VARS: DefId = DefId::new(u32::MAX as usize);

/// Two types that cannot be made equal. The checker reports it with both
/// types, resolved, in its own words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mismatch;

/// One variable: its kind, which never changes, and the type it is bound
/// to, once known.
#[derive(Clone, Copy, Debug)]
struct Var {
    kind: VarKind,
    bound: Option<TyId>,
}

/// The inference variables of one body. Variable `n` is
/// `TyKind::Var(n, kind)`, and value variable `n` is the parameter
/// `n` of `VALUE_VARS`. A new `Infer` starts again from 0, so types holding
/// variables must be resolved before the body's results are kept.
#[derive(Clone, Debug, Default)]
pub struct Infer {
    vars: Vec<Var>,
    values: Vec<Option<PolyId>>,
}

/// The state of every variable at one moment, to go back to when a trial
/// unification should leave no trace.
pub struct Snapshot(Infer);

impl Infer {
    pub fn new() -> Infer {
        Infer::default()
    }

    /// A new unbound variable.
    pub fn fresh(&mut self, types: &mut Types, kind: VarKind) -> TyId {
        let var = VarId(self.vars.len() as u32);
        self.vars.push(Var { kind, bound: None });
        types.intern(TyKind::Var(var, kind))
    }

    /// A new unbound value variable.
    pub fn fresh_value(&mut self, types: &mut Types) -> PolyId {
        let index = self.values.len() as u32;
        self.values.push(None);
        types.intern_poly(Poly::param(GenericId { owner: VALUE_VARS, index }))
    }

    pub fn snapshot(&self) -> Snapshot {
        Snapshot(self.clone())
    }

    /// Forgets every binding made since `snapshot`.
    pub fn rollback(&mut self, snapshot: Snapshot) {
        *self = snapshot.0;
    }

    /// `ty`, or what it is bound to if it is a bound variable, following
    /// chains of variables. Only the outermost type is looked through.
    pub fn shallow(&self, types: &Types, mut ty: TyId) -> TyId {
        while let TyKind::Var(var, _) = types.kind(ty)
            && let Some(to) = self.vars[var.0 as usize].bound
        {
            ty = to;
        }
        ty
    }

    /// The kind of `ty` when it is an unbound variable.
    pub fn unbound_kind(&self, types: &Types, ty: TyId) -> Option<VarKind> {
        match types.kind(self.shallow(types, ty)) {
            TyKind::Var(_, kind) => Some(kind),
            _ => None,
        }
    }

    /// `ty` with every bound variable replaced, at any depth. Unbound
    /// variables are left in place.
    pub fn resolve(&self, types: &mut Types, ty: TyId) -> TyId {
        Resolve { infer: self, types }.fold_ty(ty)
    }

    /// `value` with every bound value variable replaced.
    pub fn resolve_value(&self, types: &mut Types, value: PolyId) -> PolyId {
        if !types.poly(value).mentions(&|param| param.owner == VALUE_VARS) {
            return value;
        }
        let resolved = self.resolve_poly(types, types.poly(value));
        types.intern_poly(resolved)
    }

    /// `value` with every bound value variable replaced, following values
    /// bound to other variables.
    fn resolve_poly(&self, types: &Types, value: &Poly) -> Poly {
        let replaced = value.subst(|param| match param.owner == VALUE_VARS {
            true => self.values[param.index as usize].map(|bound| self.resolve_poly(types, types.poly(bound))),
            false => None,
        });
        // A bound value is a constant or a polynomial the body already had,
        // so substituting one cannot newly overflow.
        replaced.unwrap_or_else(|| value.clone())
    }

    /// The opaque term of `value`, such as `N / D`, that cannot be computed
    /// once its bound variables are replaced, with its operands then: what
    /// keeps a value whose variables are all bound from resolving.
    pub fn failing_value(&self, types: &Types, value: PolyId) -> Option<(Rc<OpTerm>, Poly, Poly)> {
        types.poly(value).failing_op(|param| match param.owner == VALUE_VARS {
            true => self.values[param.index as usize].map(|bound| self.resolve_poly(types, types.poly(bound))),
            false => None,
        })
    }

    /// Makes `a` and `b` the same type, binding variables in either.
    /// The error type is equal to everything, since it was already reported.
    /// On a mismatch some variables may already be bound; the checker
    /// reports the mismatch and carries on, or rolls back to a snapshot.
    pub fn unify(&mut self, types: &mut Types, a: TyId, b: TyId) -> Result<(), Mismatch> {
        crate::stack::deep(|| self.unify_kinds(types, a, b))
    }

    /// `unify`, one level of the types at a time.
    fn unify_kinds(&mut self, types: &mut Types, a: TyId, b: TyId) -> Result<(), Mismatch> {
        let a = self.shallow(types, a);
        let b = self.shallow(types, b);
        if a == b {
            return Ok(());
        }
        match (types.kind(a), types.kind(b)) {
            // A variable meeting the error type becomes it, so the error
            // spreads instead of leaving the variable unknown.
            (TyKind::Var(x, _), TyKind::Error(_)) => self.set(x, b),
            (TyKind::Error(_), TyKind::Var(y, _)) => self.set(y, a),
            (TyKind::Error(_), _) | (_, TyKind::Error(_)) => Ok(()),
            // The less specific variable is bound to the more specific one,
            // so joining a variable with a literal keeps the literal's kind.
            (TyKind::Var(x, kx), TyKind::Var(y, ky)) => match (kx, ky) {
                (VarKind::Any, _) => self.set(x, b),
                (_, VarKind::Any) => self.set(y, a),
                _ if kx == ky => self.set(x, b),
                _ => Err(Mismatch),
            },
            (TyKind::Var(x, kind), _) => self.bind(types, x, kind, b),
            (_, TyKind::Var(y, kind)) => self.bind(types, y, kind, a),
            (ka, kb) => self.unify_parts(types, ka, kb),
        }
    }

    /// Makes the parts of `a` and `b`, two types that are not variables,
    /// equal; fails when they differ in anything else: constructors,
    /// mutability, field names, or definitions. Primitives, parameters and
    /// anonymous enums are equal only when they are the same interned
    /// type, which `unify` checked first.
    fn unify_parts(&mut self, types: &mut Types, a: TyKind, b: TyKind) -> Result<(), Mismatch> {
        match (a, b) {
            (TyKind::Ref { mutable: m1, to: x }, TyKind::Ref { mutable: m2, to: y }) if m1 == m2 => {
                self.unify(types, x, y)
            }
            (TyKind::Raw(x), TyKind::Raw(y))
            | (TyKind::Optional(x), TyKind::Optional(y))
            | (TyKind::Slice(x), TyKind::Slice(y)) => self.unify(types, x, y),
            (TyKind::Array(x, n), TyKind::Array(y, m)) => {
                self.unify_values(types, n, m)?;
                self.unify(types, x, y)
            }
            (TyKind::Fn { params: p1, ret: r1 }, TyKind::Fn { params: p2, ret: r2 }) => {
                self.unify_tys(types, p1, p2)?;
                self.unify(types, r1, r2)
            }
            (TyKind::Named { def: d1, args: a1 }, TyKind::Named { def: d2, args: a2 })
            | (TyKind::Call { def: d1, args: a1 }, TyKind::Call { def: d2, args: a2 })
                if d1 == d2 =>
            {
                self.unify_args(types, a1, a2)
            }
            (TyKind::Record { union: u1, fields: f1 }, TyKind::Record { union: u2, fields: f2 })
                if (u1 == u2) && (f1.len() == f2.len()) =>
            {
                for i in 0..f1.len() {
                    let ((n1, t1), (n2, t2)) = (types.at(f1, i), types.at(f2, i));
                    if n1 != n2 {
                        return Err(Mismatch);
                    }
                    self.unify(types, t1, t2)?;
                }
                Ok(())
            }
            (TyKind::Any(t1), TyKind::Any(t2)) | (TyKind::Type(t1), TyKind::Type(t2)) => {
                self.unify_traits(types, t1, t2)
            }
            (
                TyKind::Closure { id: i, args: a1, params: p1, ret: r1, captures: c1 },
                TyKind::Closure { id: j, args: a2, params: p2, ret: r2, captures: c2 },
            ) if i == j => {
                self.unify_args(types, a1, a2)?;
                self.unify_tys(types, p1, p2)?;
                self.unify_tys(types, c1, c2)?;
                self.unify(types, r1, r2)
            }
            (TyKind::Assoc { of: x, args: a1, item: i }, TyKind::Assoc { of: y, args: a2, item: j }) if i == j => {
                self.unify_args(types, a1, a2)?;
                self.unify(types, x, y)
            }
            _ => Err(Mismatch),
        }
    }

    /// Makes two lists of types equal, pairwise.
    fn unify_tys(&mut self, types: &mut Types, a: List<TyId>, b: List<TyId>) -> Result<(), Mismatch> {
        if a.len() != b.len() {
            return Err(Mismatch);
        }
        for i in 0..a.len() {
            let (x, y) = (types.at(a, i), types.at(b, i));
            self.unify(types, x, y)?;
        }
        Ok(())
    }

    /// Makes two argument lists equal, pairwise.
    fn unify_args(&mut self, types: &mut Types, a: List<Arg>, b: List<Arg>) -> Result<(), Mismatch> {
        if a.len() != b.len() {
            return Err(Mismatch);
        }
        for i in 0..a.len() {
            match (types.at(a, i), types.at(b, i)) {
                (Arg::Ty(x), Arg::Ty(y)) => self.unify(types, x, y)?,
                (Arg::Value(x), Arg::Value(y)) => self.unify_values(types, x, y)?,
                _ => return Err(Mismatch),
            }
        }
        Ok(())
    }

    /// Makes two lists of trait references equal, in order.
    fn unify_traits(&mut self, types: &mut Types, a: List<TraitRefId>, b: List<TraitRefId>) -> Result<(), Mismatch> {
        if a.len() != b.len() {
            return Err(Mismatch);
        }
        for i in 0..a.len() {
            let (x, y) = (types.trait_ref(types.at(a, i)), types.trait_ref(types.at(b, i)));
            if (x.def != y.def) || (x.assoc.len() != y.assoc.len()) {
                return Err(Mismatch);
            }
            self.unify_args(types, x.args, y.args)?;
            for k in 0..x.assoc.len() {
                let ((i, s), (j, t)) = (types.at(x.assoc, k), types.at(y.assoc, k));
                if i != j {
                    return Err(Mismatch);
                }
                self.unify(types, s, t)?;
            }
        }
        Ok(())
    }

    /// Makes two values equal: equal already, or one is an unbound value
    /// variable, which is bound to the other. A variable is never bound to
    /// a value that holds it, as `?N = ?N + 1` would make it: no value is
    /// one more than itself, and the binding would never resolve. The
    /// error value is equal to anything.
    pub fn unify_values(&mut self, types: &mut Types, a: PolyId, b: PolyId) -> Result<(), Mismatch> {
        let a = self.resolve_value(types, a);
        let b = self.resolve_value(types, b);
        if a == b {
            return Ok(());
        }
        for (var, other) in [(a, b), (b, a)] {
            if let Some(param) = types.poly(var).as_param()
                && param.owner == VALUE_VARS
            {
                if types.poly(other).mentions(&|p| p == param) {
                    return Err(Mismatch);
                }
                self.values[param.index as usize] = Some(other);
                return Ok(());
            }
        }
        // The error value stands for anything, as the error type does, so
        // its error is not reported again as a mismatch.
        match types.poly(a).as_error().or_else(|| types.poly(b).as_error()) {
            Some(_) => Ok(()),
            None => Err(Mismatch),
        }
    }

    /// Whether `value` still holds an unbound value variable.
    pub fn has_value_var(&self, types: &Types, value: PolyId) -> bool {
        let resolved = self.resolve_poly(types, types.poly(value));
        resolved.mentions(&|param| param.owner == VALUE_VARS)
    }

    /// Binds every unbound integer variable to `int` and float variable to
    /// `float`. Called once, after the whole body has been checked.
    pub fn apply_defaults(&mut self, types: &mut Types) {
        for var in &mut self.vars {
            if var.bound.is_some() {
                continue;
            }
            var.bound = match var.kind {
                VarKind::Int => Some(types.prim(Prim::I64)),
                VarKind::Float => Some(types.prim(Prim::F64)),
                VarKind::Any => None,
            };
        }
    }

    /// Records that the unbound variable `var` is `ty`.
    fn set(&mut self, var: VarId, ty: TyId) -> Result<(), Mismatch> {
        self.vars[var.0 as usize].bound = Some(ty);
        Ok(())
    }

    /// Binds the unbound variable `var` of kind `kind` to the type `ty`,
    /// which is not a variable. Fails if `ty` does not fit the kind, or holds
    /// `var` itself, which would make an infinite type such as `?T = T`.
    fn bind(&mut self, types: &mut Types, var: VarId, kind: VarKind, ty: TyId) -> Result<(), Mismatch> {
        let fits = match (kind, types.kind(ty)) {
            (VarKind::Any, _) => true,
            (VarKind::Int, TyKind::Prim(prim)) => prim.is_int(),
            (VarKind::Float, TyKind::Prim(prim)) => prim.is_float(),
            _ => false,
        };
        if !fits || self.occurs(types, var, kind, ty) {
            return Err(Mismatch);
        }
        self.set(var, ty)
    }

    /// Whether the variable `var` appears in `ty`, looking through the
    /// variables already bound.
    fn occurs(&self, types: &mut Types, var: VarId, kind: VarKind, ty: TyId) -> bool {
        let resolved = self.resolve(types, ty);
        let target = types.intern(TyKind::Var(var, kind));
        types.contains(resolved, target)
    }
}

/// The fold behind `Infer::resolve`.
struct Resolve<'a> {
    infer: &'a Infer,
    types: &'a mut Types,
}

impl Fold for Resolve<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        // Nothing to resolve.
        if !self.types.has_vars(ty) {
            return ty;
        }
        let ty = self.infer.shallow(self.types, ty);
        let folded = fold_kind(self.types.kind(ty), self);
        self.types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        self.infer.resolve_value(self.types, value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn variables_bind_and_resolve() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let int = types.prim(Prim::I64);
        let x = infer.fresh(&mut types, VarKind::Any);
        let opt_x = types.intern(TyKind::Optional(x));
        let opt_int = types.intern(TyKind::Optional(int));
        assert_eq!(infer.unify(&mut types, opt_x, opt_int), Ok(()));
        assert_eq!(infer.shallow(&types, x), int);
        assert_eq!(infer.resolve(&mut types, opt_x), opt_int);
    }

    #[test]
    fn variables_join_and_keep_the_narrower_kind() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let any = infer.fresh(&mut types, VarKind::Any);
        let lit = infer.fresh(&mut types, VarKind::Int);
        assert_eq!(infer.unify(&mut types, any, lit), Ok(()));
        assert_eq!(infer.unbound_kind(&types, any), Some(VarKind::Int));
        let float = infer.fresh(&mut types, VarKind::Float);
        assert_eq!(infer.unify(&mut types, any, float), Err(Mismatch));
    }

    #[test]
    fn literal_variables_accept_only_their_kind() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let int_lit = infer.fresh(&mut types, VarKind::Int);
        let f32_ty = types.prim(Prim::F32);
        let u8_ty = types.prim(Prim::U8);
        assert_eq!(infer.unify(&mut types, int_lit, f32_ty), Err(Mismatch));
        assert_eq!(infer.unify(&mut types, int_lit, u8_ty), Ok(()));
    }

    #[test]
    fn a_type_cannot_contain_itself() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let x = infer.fresh(&mut types, VarKind::Any);
        let opt_x = types.intern(TyKind::Optional(x));
        assert_eq!(infer.unify(&mut types, x, opt_x), Err(Mismatch));
    }

    #[test]
    fn structure_must_match() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let int = types.prim(Prim::I64);
        let shared = types.intern(TyKind::Ref { mutable: false, to: int });
        let unique = types.intern(TyKind::Ref { mutable: true, to: int });
        assert_eq!(infer.unify(&mut types, shared, unique), Err(Mismatch));
        let x = infer.fresh(&mut types, VarKind::Any);
        let (xs, ints) = (types.intern_list(&[x]), types.intern_list(&[int]));
        let f1 = types.intern(TyKind::Fn { params: xs, ret: x });
        let f2 = types.intern(TyKind::Fn { params: ints, ret: shared });
        assert_eq!(infer.unify(&mut types, f1, f2), Err(Mismatch));
        // The error type is equal to everything.
        let reported = crate::diagnostics::Reports::default().keep(crate::diagnostics::Diagnostic::internal(
            None,
            "a stand-in error for the test",
        ));
        let error = types.error(reported);
        assert_eq!(infer.unify(&mut types, error, shared), Ok(()));
    }

    #[test]
    fn value_variables_bind_through_array_lengths() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let int = types.prim(Prim::I64);
        let n = infer.fresh_value(&mut types);
        let (c3, c4) = (types.constant(3), types.constant(4));
        let generic = types.intern(TyKind::Array(int, n));
        let three = types.intern(TyKind::Array(int, c3));
        let four = types.intern(TyKind::Array(int, c4));
        assert_eq!(infer.unify(&mut types, generic, three), Ok(()));
        assert_eq!(infer.resolve_value(&mut types, n), c3);
        assert_eq!(infer.resolve(&mut types, generic), three);
        assert_eq!(infer.unify(&mut types, generic, four), Err(Mismatch));
    }

    #[test]
    fn rollback_forgets_bindings() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let x = infer.fresh(&mut types, VarKind::Any);
        let int = types.prim(Prim::I64);
        let snapshot = infer.snapshot();
        infer.unify(&mut types, x, int).unwrap();
        infer.rollback(snapshot);
        assert_eq!(infer.unbound_kind(&types, x), Some(VarKind::Any));
    }

    #[test]
    fn defaults_apply_to_unbound_literals() {
        let mut types = Types::new();
        let mut infer = Infer::new();
        let a = infer.fresh(&mut types, VarKind::Int);
        let b = infer.fresh(&mut types, VarKind::Float);
        let c = infer.fresh(&mut types, VarKind::Any);
        infer.apply_defaults(&mut types);
        assert_eq!(infer.shallow(&types, a), types.prim(Prim::I64));
        assert_eq!(infer.shallow(&types, b), types.prim(Prim::F64));
        assert_eq!(infer.unbound_kind(&types, c), Some(VarKind::Any));
    }
}
