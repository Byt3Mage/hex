//! Type inference for one body: inference variables and unification.
//!
//! When the checker meets a type it does not know yet, such as the type of
//! `let x = Vec::new();`, it makes a variable for it. `unify` records that
//! two types must be equal, binding variables as it goes, and `resolve`
//! gives a type with every bound variable replaced. Inference is plain
//! Hindley–Milner without let-generalisation: a variable stands for one
//! type for the whole body.
//!
//! Integer and float literals get variables restricted to integer or float
//! types. At the end of the body, `apply_defaults` makes any still unbound
//! `int` and `float`, as the syntax doc says for unconstrained literals.
//!
//! Unification is equality only. Coercions, such as `never` to any type or
//! `&mut T` to `&T`, are decided before unifying, by the checker.

use super::ty::{Arg, Fold, Prim, TraitRef, TyId, TyKind, Types, VarId};

/// What a variable may become.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarKind {
    /// Any type.
    Any,
    /// An integer type, from an integer literal.
    Int,
    /// A float type, from a float literal.
    Float,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VarState {
    Unbound(VarKind),
    Bound(TyId),
}

/// Two types that cannot be made equal. The checker reports it with both
/// types, resolved, in its own words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mismatch;

/// The inference variables of one body. Variable `n` is `TyKind::Var(n)`;
/// a new `Infer` starts again from 0, so types holding variables must be
/// resolved before the body's results are kept.
#[derive(Debug, Default)]
pub struct Infer {
    vars: Vec<VarState>,
}

impl Infer {
    pub fn new() -> Infer {
        Infer::default()
    }

    /// A new unbound variable.
    pub fn fresh(&mut self, types: &mut Types, kind: VarKind) -> TyId {
        let var = VarId(self.vars.len() as u32);
        self.vars.push(VarState::Unbound(kind));
        types.intern(TyKind::Var(var))
    }

    /// `ty`, or what it is bound to if it is a bound variable, following
    /// chains of variables. Only the outermost type is looked through.
    pub fn shallow(&self, types: &Types, mut ty: TyId) -> TyId {
        while let TyKind::Var(var) = types.kind(ty)
            && let VarState::Bound(to) = self.vars[var.0 as usize]
        {
            ty = to;
        }
        ty
    }

    /// The kind of `ty` when it is an unbound variable.
    pub fn unbound_kind(&self, types: &Types, ty: TyId) -> Option<VarKind> {
        match types.kind(self.shallow(types, ty)) {
            TyKind::Var(var) => match self.vars[var.0 as usize] {
                VarState::Unbound(kind) => Some(kind),
                VarState::Bound(_) => unreachable!("`shallow` follows bound variables"),
            },
            _ => None,
        }
    }

    /// `ty` with every bound variable replaced, at any depth. Unbound
    /// variables are left in place.
    pub fn resolve(&self, types: &mut Types, ty: TyId) -> TyId {
        Resolve { infer: self, types }.fold_ty(ty)
    }

    /// Makes `a` and `b` the same type, binding variables in either.
    /// The error type is equal to everything, since it was already reported.
    /// On a mismatch some variables may already be bound; the checker
    /// reports the mismatch and carries on.
    pub fn unify(&mut self, types: &mut Types, a: TyId, b: TyId) -> Result<(), Mismatch> {
        let a = self.shallow(types, a);
        let b = self.shallow(types, b);
        if a == b {
            return Ok(());
        }
        match (types.kind(a).clone(), types.kind(b).clone()) {
            (TyKind::Error, _) | (_, TyKind::Error) => Ok(()),
            (TyKind::Var(x), TyKind::Var(y)) => {
                let kind = merge(self.kind(x), self.kind(y)).ok_or(Mismatch)?;
                self.vars[y.0 as usize] = VarState::Unbound(kind);
                self.vars[x.0 as usize] = VarState::Bound(b);
                Ok(())
            }
            (TyKind::Var(x), _) => self.bind(types, x, b),
            (_, TyKind::Var(y)) => self.bind(types, y, a),
            (ka, kb) => {
                for (pa, pb) in parts(&ka, &kb).ok_or(Mismatch)? {
                    self.unify(types, pa, pb)?;
                }
                Ok(())
            }
        }
    }

    /// Binds every unbound integer variable to `int` and float variable to
    /// `float`. Called once, after the whole body has been checked.
    pub fn apply_defaults(&mut self, types: &mut Types) {
        for state in &mut self.vars {
            if let VarState::Unbound(kind) = *state {
                let prim = match kind {
                    VarKind::Int => Prim::I64,
                    VarKind::Float => Prim::F64,
                    VarKind::Any => continue,
                };
                *state = VarState::Bound(types.prim(prim));
            }
        }
    }

    fn kind(&self, var: VarId) -> VarKind {
        match self.vars[var.0 as usize] {
            VarState::Unbound(kind) => kind,
            VarState::Bound(_) => unreachable!("only unbound variables are asked for their kind"),
        }
    }

    /// Binds the unbound variable `var` to the type `ty`, which is not a
    /// variable. Fails if `ty` does not fit the variable's kind, or holds
    /// `var` itself, which would make an infinite type such as `?T = T`.
    fn bind(&mut self, types: &mut Types, var: VarId, ty: TyId) -> Result<(), Mismatch> {
        let fits = match (self.kind(var), types.kind(ty)) {
            (VarKind::Any, _) => true,
            (VarKind::Int, TyKind::Prim(prim)) => prim.is_int(),
            (VarKind::Float, TyKind::Prim(prim)) => prim.is_float(),
            _ => false,
        };
        if !fits || self.occurs(types, var, ty) {
            return Err(Mismatch);
        }
        self.vars[var.0 as usize] = VarState::Bound(ty);
        Ok(())
    }

    /// Whether the variable `var` appears in `ty`, looking through the
    /// variables already bound.
    fn occurs(&self, types: &mut Types, var: VarId, ty: TyId) -> bool {
        let resolved = self.resolve(types, ty);
        let target = types.intern(TyKind::Var(var));
        types.contains(resolved, target)
    }
}

/// The kind a variable gets when two variables are unified, or `None` when
/// they cannot be: an integer variable is never a float.
fn merge(a: VarKind, b: VarKind) -> Option<VarKind> {
    match (a, b) {
        (VarKind::Any, other) | (other, VarKind::Any) => Some(other),
        (a, b) if a == b => Some(a),
        _ => None,
    }
}

/// The pairs of types that must be equal for `a` and `b` to be equal, or
/// `None` when they differ in something other than their types: different
/// constructors, mutability, lengths, field names or definitions.
fn parts(a: &TyKind, b: &TyKind) -> Option<Vec<(TyId, TyId)>> {
    let pairs = match (a, b) {
        (TyKind::Ref { mutable: m1, to: x }, TyKind::Ref { mutable: m2, to: y }) if m1 == m2 => vec![(*x, *y)],
        (TyKind::Raw(x), TyKind::Raw(y))
        | (TyKind::Optional(x), TyKind::Optional(y))
        | (TyKind::Slice(x), TyKind::Slice(y)) => vec![(*x, *y)],
        (TyKind::Array(x, n), TyKind::Array(y, m)) if n == m => vec![(*x, *y)],
        (TyKind::Fn { params: p1, ret: r1 }, TyKind::Fn { params: p2, ret: r2 }) if p1.len() == p2.len() => {
            let mut pairs: Vec<_> = p1.iter().copied().zip(p2.iter().copied()).collect();
            pairs.push((*r1, *r2));
            pairs
        }
        (TyKind::Named { def: d1, args: a1 }, TyKind::Named { def: d2, args: a2 }) if d1 == d2 => args(a1, a2)?,
        (TyKind::Record { union: u1, fields: f1 }, TyKind::Record { union: u2, fields: f2 })
            if (u1 == u2) && (f1.len() == f2.len()) =>
        {
            let mut pairs = Vec::with_capacity(f1.len());
            for (&(n1, t1), &(n2, t2)) in f1.iter().zip(f2.iter()) {
                if n1 != n2 {
                    return None;
                }
                pairs.push((t1, t2));
            }
            pairs
        }
        (TyKind::Any(t1), TyKind::Any(t2)) | (TyKind::Type(t1), TyKind::Type(t2)) => trait_refs(t1, t2)?,
        (TyKind::Assoc { of: x, item: i }, TyKind::Assoc { of: y, item: j }) if i == j => vec![(*x, *y)],
        // Primitives, parameters and anonymous enums are equal only when
        // they are the same interned type, which `unify` checked first.
        _ => return None,
    };
    Some(pairs)
}

/// The type pairs of two argument lists. Value arguments have no
/// variables, so they must already be equal.
fn args(a: &[Arg], b: &[Arg]) -> Option<Vec<(TyId, TyId)>> {
    if a.len() != b.len() {
        return None;
    }
    let mut pairs = Vec::with_capacity(a.len());
    for pair in a.iter().zip(b.iter()) {
        match pair {
            (Arg::Ty(x), Arg::Ty(y)) => pairs.push((*x, *y)),
            (Arg::Value(x), Arg::Value(y)) if x == y => {}
            _ => return None,
        }
    }
    Some(pairs)
}

/// The type pairs of two lists of trait references, in order.
fn trait_refs(a: &[TraitRef], b: &[TraitRef]) -> Option<Vec<(TyId, TyId)>> {
    if a.len() != b.len() {
        return None;
    }
    let mut pairs = Vec::new();
    for (x, y) in a.iter().zip(b.iter()) {
        if (x.def != y.def) || (x.assoc.len() != y.assoc.len()) {
            return None;
        }
        pairs.extend(args(&x.args, &y.args)?);
        for (&(i, s), &(j, t)) in x.assoc.iter().zip(y.assoc.iter()) {
            if i != j {
                return None;
            }
            pairs.push((s, t));
        }
    }
    Some(pairs)
}

/// The fold behind `Infer::resolve`.
struct Resolve<'a> {
    infer: &'a Infer,
    types: &'a mut Types,
}

impl Fold for Resolve<'_> {
    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let ty = self.infer.shallow(self.types, ty);
        let folded = self.types.kind(ty).clone().fold(self);
        self.types.intern(folded)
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
        let f1 = types.intern(TyKind::Fn { params: Box::new([x]), ret: x });
        let f2 = types.intern(TyKind::Fn { params: Box::new([int]), ret: shared });
        assert_eq!(infer.unify(&mut types, f1, f2), Err(Mismatch));
        // The error type is equal to everything.
        assert_eq!(infer.unify(&mut types, TyId::ERROR, shared), Ok(()));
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
