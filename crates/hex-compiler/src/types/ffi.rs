//! Which types foreign code can take as they are (spec 10.22.2).

use hex_syntax::{fx::HashSet, stack};

use super::{
    kinds,
    traits::{self, Env},
    ty::{Arg, TyId, TyKind},
    values,
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// Whether `ty` can be in memory that foreign code uses. As a parameter or a
/// result, an array cannot, and a result may be `void` or `never` too.
pub fn is_safe(db: &mut Db, env: Env, ty: TyId) -> bool {
    Safe { db, env, seen: HashSet::default() }.ty(ty)
}

struct Safe<'a> {
    db: &'a mut Db,
    env: Env,
    /// The types looked at so far. One that is not safe ends the search.
    seen: HashSet<TyId>,
}

impl Safe<'_> {
    fn ty(&mut self, ty: TyId) -> bool {
        if !self.seen.insert(ty) {
            return true;
        }
        match self.db.types.kind(ty) {
            TyKind::Int { bits, .. } => matches!(bits, 8 | 16 | 32 | 64),
            TyKind::Size { .. } | TyKind::Float { .. } | TyKind::Bool | TyKind::Char | TyKind::Error(_) => true,
            TyKind::Pattern { base, .. } => self.ty(base),
            TyKind::Array(elem, _) => stack::deep(|| self.ty(elem)),
            TyKind::Named { def, args } => {
                if self.db.core_name(def) == Some("Option") {
                    return match *self.db.types.list(args) {
                        [Arg::Ty(some)] => self.is_pointer(some),
                        _ => false,
                    };
                }
                let fields = self.db.fields(def);
                let kind = self.db.def(def).kind;
                let is_kept = match kind {
                    DefKind::Struct if fields.backing.is_some() => return true,
                    DefKind::Struct => fields.repr.c,
                    DefKind::Union if values::is_all_void(self.db, def) => return fields.repr.c,
                    DefKind::Union => fields.raw,
                    _ => false,
                };
                is_kept && self.fields(def, args)
            }
            _ => self.is_pointer(ty),
        }
    }

    fn fields(&mut self, def: DefId, args: hex_syntax::list::List<Arg>) -> bool {
        let fields = traits::field_tys(self.db, self.env, def, args);
        fields.into_iter().all(|field| stack::deep(|| self.ty(field)))
    }

    /// Whether `ty` is one address, which is never 0.
    fn is_pointer(&mut self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => {
                kinds::is_foreign(self.db, to) || !kinds::is_unsized(self.db, to)
            }
            TyKind::Fn { marks, .. } => marks.abi.is_some(),
            _ => false,
        }
    }
}
