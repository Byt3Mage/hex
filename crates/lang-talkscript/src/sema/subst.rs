//! Substitution: replacing generic parameters with the arguments a use
//! supplies. Checking `Vec(int)` against `struct Vec(T: type)`, matching an
//! impl, and calling a generic function all read a declaration written in
//! terms of its parameters and need it in terms of the arguments.
//!
//! After substitution, an associated type whose base became a concrete
//! type is replaced by the type the impl gives it: `T::Output` with
//! `T := ?int` becomes `int`, through `impl<T> Try for ?T`.

use std::cell::Cell;

use super::{
    poly::Poly,
    traits,
    ty::{Arg, Fold, GenericId, TraitRef, TyId, TyKind},
};
use crate::db::Db;

/// The arguments given for some generic parameters. Parameters without an
/// entry are left as they are.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Subst {
    /// A handful of entries at most, so a list is simpler than a map and
    /// just as fast.
    pairs: Vec<(GenericId, Arg)>,
    /// Set when a substituted length or value overflowed 64 bits, as
    /// `[T; N * N]` can with a large `N`. The type that held it becomes the
    /// error type, and the caller, which knows where the arguments were
    /// written, reports `ValueOverflow` there.
    overflowed: Cell<bool>,
}

impl Subst {
    pub fn new() -> Subst {
        Subst::default()
    }

    /// Sets the argument for `param`, replacing any earlier one.
    pub fn insert(&mut self, param: GenericId, arg: Arg) {
        match self.pairs.iter_mut().find(|(p, _)| *p == param) {
            Some(pair) => pair.1 = arg,
            None => self.pairs.push((param, arg)),
        }
    }

    pub fn get(&self, param: GenericId) -> Option<&Arg> {
        self.pairs.iter().find(|(p, _)| *p == param).map(|(_, arg)| arg)
    }

    pub fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }

    /// Whether any substitution so far overflowed; see `overflowed`.
    pub fn overflowed(&self) -> bool {
        self.overflowed.get()
    }

    /// `ty` with the parameters replaced.
    pub fn ty(&self, db: &mut Db, ty: TyId) -> TyId {
        if self.is_empty() {
            return ty;
        }
        let mut apply = Apply { db, subst: self, bad_value: false };
        apply.fold_ty(ty)
    }

    pub fn trait_ref(&self, db: &mut Db, trait_ref: &TraitRef) -> TraitRef {
        if self.is_empty() {
            return trait_ref.clone();
        }
        let mut apply = Apply { db, subst: self, bad_value: false };
        let out = trait_ref.fold(&mut apply);
        // A trait's own value arguments are not inside any type.
        if apply.bad_value {
            self.overflowed.set(true);
        }
        out
    }

    pub fn arg(&self, db: &mut Db, arg: &Arg) -> Arg {
        let mut apply = Apply { db, subst: self, bad_value: false };
        let out = match arg {
            Arg::Ty(ty) => Arg::Ty(apply.fold_ty(*ty)),
            Arg::Value(value) => Arg::Value(apply.fold_value(value)),
        };
        if apply.bad_value {
            self.overflowed.set(true);
        }
        out
    }
}

/// The fold that performs a substitution.
struct Apply<'a> {
    db: &'a mut Db,
    subst: &'a Subst,
    /// Whether a value directly inside the type being rebuilt overflowed.
    bad_value: bool,
}

impl Fold for Apply<'_> {
    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let kind = self.db.types.kind(ty).clone();
        if let TyKind::Param(param) = kind {
            return match self.subst.get(param) {
                Some(Arg::Ty(arg)) => *arg,
                // A value given for a type parameter was reported where
                // the argument was written.
                Some(Arg::Value(_)) => TyId::ERROR,
                None => ty,
            };
        }
        // `bad_value` tracks this type's own values; the outer type's flag
        // is put back afterwards.
        let outer = std::mem::replace(&mut self.bad_value, false);
        let folded = kind.fold(self);
        let bad = std::mem::replace(&mut self.bad_value, outer);
        if bad {
            self.subst.overflowed.set(true);
            return TyId::ERROR;
        }
        if let TyKind::Assoc { of, item } = folded {
            // Resolve the associated type now that its base may be known.
            if let Some(found) = traits::assoc_of(self.db, of, item) {
                return found;
            }
        }
        self.db.types.intern(folded)
    }

    fn fold_value(&mut self, value: &Poly) -> Poly {
        let replaced = value.subst(|param| match self.subst.get(param) {
            Some(Arg::Value(arg)) => Some(arg.clone()),
            _ => None,
        });
        replaced.unwrap_or_else(|| {
            self.bad_value = true;
            value.clone()
        })
    }
}
