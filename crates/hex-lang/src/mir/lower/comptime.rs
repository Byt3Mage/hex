//! Code that ran at compile time inside a body, as the checker decided it
//! for this instance: a `comptime` value is its static data, and
//! `T is type(...)` is a `bool` constant. A `comptime if` or `comptime for`
//! is already the code it selected or unrolled.
//!
//! Every value here was computed when the instance was checked
//! (`mir::instance::check`), so computing it again only reads the result.

use super::Lowerer;
use crate::{
    comptime::statics::StaticId,
    mir::{
        builder::Builder,
        instance::{ComptimeExpr, Instance, Item},
        place::Place,
        stmt::Rvalue,
    },
    sema::{
        traits,
        ty::{List, TraitRefId, TyId},
    },
};

impl Lowerer<'_> {
    /// The value of `key` for this instance.
    pub(super) fn computed(&mut self, key: ComptimeExpr) -> StaticId {
        let id = self
            .db
            .instances
            .intern(Instance { item: Item::Comptime(key), args: self.args });
        match self.db.const_eval(id).as_ref().clone() {
            Ok(value) => self.db.statics.intern(value),
            Err(error) => unreachable!("values are computed when the instance is checked: {error:?}"),
        }
    }

    /// `ty is type(bounds)`: whether the instance's type implements every
    /// listed trait.
    pub(super) fn is_into(&mut self, dest: &Place, ty: TyId, bounds: List<TraitRefId>) {
        let ty = self.mono(ty);
        // A constraint with errors of its own holds for nothing.
        let mut holds = ty != TyId::ERROR;
        for i in 0..bounds.len() {
            let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
            let bound = self.subst.trait_ref(self.db, bound);
            holds &= traits::satisfies(self.db, bound, ty) == Some(true);
        }
        let value = Builder::bool(self.db, holds);
        self.b.assign(*dest, Rvalue::Use(value));
    }
}
