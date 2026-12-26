//! The types whose values exist only at compile time (spec 5.6.3): those of types,
//! constraints, and modules, and every type with a part of one of them.

use hex_syntax::{fx::HashSet, stack};

use super::{
    closures,
    kinds::held_by_value,
    ty::{TyId, TyKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// How many types may make up one before it is taken to have no end, as one that
/// holds a pointer to itself with another argument has none.
const MOST_PARTS: usize = 4096;

impl Db {
    /// Whether values of `ty` exist only at compile time.
    pub(crate) fn is_comptime_only(&mut self, ty: TyId) -> bool {
        if let Some(known) = self.comptime_only(ty) {
            return known;
        }
        let mut seen = HashSet::default();
        let answer = has_comptime_part(self, ty, &mut seen);
        // Without one, none of those that were looked at has such a part.
        let known = if answer { vec![ty] } else { seen.into_iter().collect() };
        for ty in known {
            let index = ty.to_bits() as usize;
            if self.comptime_only.len() <= index {
                self.comptime_only.resize(index + 1, None);
            }
            self.comptime_only[index] = Some(answer);
        }
        answer
    }

    /// The answer for `ty` when it takes no search.
    fn comptime_only(&self, ty: TyId) -> Option<bool> {
        match self.types.kind(ty) {
            TyKind::Type(_) | TyKind::Module => Some(true),
            TyKind::Named { .. }
            | TyKind::Record { .. }
            | TyKind::Closure { .. }
            | TyKind::FnDef { .. }
            | TyKind::Fn { .. }
            | TyKind::Array(..)
            | TyKind::Slice(_)
            | TyKind::Ref { .. }
            | TyKind::Raw { .. }
            | TyKind::Own(_) => self.comptime_only.get(ty.to_bits() as usize).copied().flatten(),
            _ => Some(false),
        }
    }

    /// Whether `def` is a function that runs only at compile time: one with a
    /// parameter or a result that exists only there (spec 5.6.5).
    pub(crate) fn runs_at_comptime(&mut self, def: DefId) -> bool {
        if self.def(def).kind != DefKind::Fn {
            return false;
        }
        let signature = self.signature(def);
        let mut tys = signature.params.iter().chain([&signature.ret]);
        tys.any(|&ty| self.is_comptime_only(ty))
    }
}

fn has_comptime_part(db: &mut Db, ty: TyId, seen: &mut HashSet<TyId>) -> bool {
    if let Some(known) = db.comptime_only(ty) {
        return known;
    }
    if (seen.len() == MOST_PARTS) || !seen.insert(ty) {
        return false;
    }
    let mut parts = match db.types.kind(ty) {
        TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => vec![to],
        TyKind::Fn { params, ret, .. } => with_result(db.types.list(params), ret),
        TyKind::FnDef { def, args } => {
            let (params, ret) = closures::declared(db, None, def, args);
            with_result(db.types.list(params), ret)
        }
        TyKind::Closure { id, args } => {
            let (params, ret) = closures::signature(db, None, id, args);
            let mut parts = with_result(db.types.list(params), ret);
            parts.extend(closures::held(db, None, ty).unwrap_or_default());
            parts
        }
        _ => held_by_value(db, None, ty),
    };
    parts.sort_unstable();
    parts.dedup();
    stack::deep(|| parts.into_iter().any(|part| has_comptime_part(db, part, seen)))
}

fn with_result(params: &[TyId], ret: TyId) -> Vec<TyId> {
    params.iter().copied().chain([ret]).collect()
}
