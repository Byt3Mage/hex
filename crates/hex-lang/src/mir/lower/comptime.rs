//! Code that ran at compile time inside a body, as the checker decided it
//! for this instance: a `comptime` value is its static data (read through
//! `Lowerer::computed`), and `T is type(...)` is a `bool` constant. A
//! `comptime if` or `comptime for` is already the code it selected or
//! unrolled, except in a generic body lowered for the move check, where
//! one over the body's parameters is a region of unknown code
//! (`region_into`).

use super::Lowerer;
use crate::{
    mir::{
        builder::Builder,
        place::{Base, Place},
        stmt::Rvalue,
    },
    sema::{
        thir::TLocal,
        traits,
        ty::{List, TraitRefId, TyId},
    },
};

impl Lowerer<'_> {
    /// `ty is type(bounds)`: whether the instance's type implements every
    /// listed trait. Only an instance knows its type.
    pub(super) fn is_into(&mut self, dest: &Place, ty: TyId, bounds: List<TraitRefId>) {
        let ty = self.mono(ty);
        if !self.concrete(ty) {
            return self.abstract_into(dest, Vec::new());
        }
        // A concrete type satisfies a bound or does not: an answer that
        // cannot be told is a compiler bug, and keeps the body from running.
        let mut holds = true;
        for i in 0..bounds.len() {
            let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
            let bound = self.subst.trait_ref(self.db, bound);
            match traits::satisfies(self.db, bound, ty) {
                Some(satisfied) => holds &= satisfied,
                None => {
                    self.malformed("whether a concrete type satisfies a bound cannot be told");
                    return self.abstract_into(dest, Vec::new());
                }
            }
        }
        let value = Builder::bool(self.db, holds);
        self.b.assign(*dest, Rvalue::Use(value));
    }

    /// A `comptime if` or `comptime for` over generic parameters, in a
    /// generic body lowered for the move check. Its code exists only per
    /// instance, so it may read, move or assign each local it names: each
    /// is given a value only an instance knows, which ends what the check
    /// knew of it, and one assigned only once is no longer tracked as such.
    /// The region's own value is one only an instance knows too.
    pub(super) fn region_into(&mut self, dest: &Place, named: List<TLocal>) {
        let thir = self.thir.clone();
        for &local in thir.list(named) {
            let place = self.local(local);
            if let Base::Local(found) = place.base {
                self.b.body.locals[found.index()].once = false;
            }
            self.abstract_into(&place, Vec::new());
        }
        self.abstract_into(dest, Vec::new());
    }
}
