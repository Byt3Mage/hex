//! Which types can be held by value. `str`, `[T]`, `any` and libraries'
//! resource types have no size of their own: they exist only behind
//! references and raw pointers (sections 5.2 and 12.3). A type holds one by value when it is one, or when one is
//! a field, an element or the value of an optional inside it, at any
//! depth: `[str; 2]`, `?any`, a struct with a field of type `str`, and
//! `List(str)`, whose buffer is a `[str]`.
//!
//! What a reference points at may be unsized itself, `&str`, but its parts
//! are held by value all the same: the elements of `&[str]` would be.
//!
//! A generic parameter may stand for an unsized type; it is checked for
//! each instance, once its argument is known (`mir::instance::check`).

use std::collections::HashSet;

use super::{
    items::{self, AdtKind},
    subst::Subst,
    ty::{Prim, TyId, TyKind},
};
use crate::{db::Db, layout::is_unsized};

/// The unsized type a value of type `ty` would hold by value, if any: `ty`
/// itself, or one of its parts.
pub fn unsized_part(db: &mut Db, ty: TyId) -> Option<TyId> {
    Walk { db, named: HashSet::new() }.value(ty)
}

/// The walk through a type's parts, which looks inside each named type
/// once: a type that refers to itself, through a reference, is not looked
/// inside again.
struct Walk<'db> {
    db: &'db mut Db,
    named: HashSet<TyId>,
}

impl Walk<'_> {
    /// The unsized type held by a value of type `ty`.
    fn value(&mut self, ty: TyId) -> Option<TyId> {
        if is_unsized(self.db, ty) {
            return Some(ty);
        }
        match self.db.types.kind(ty) {
            TyKind::Array(elem, _) | TyKind::Optional(elem) => self.value(elem),
            TyKind::Ref { to, .. } | TyKind::Raw(to) => self.pointee(to),
            TyKind::Record { fields, .. } => {
                let fields: Vec<TyId> = self.db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
                fields.into_iter().find_map(|field| self.value(field))
            }
            TyKind::Named { def, args } => {
                if items::is_resource(self.db, ty) {
                    return Some(ty);
                }
                if !self.named.insert(ty) {
                    return None;
                }
                let fields = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) | AdtKind::Union(fields) => fields,
                    AdtKind::Enum { .. } => return None,
                };
                let subst = Subst::of_params(&self.db.types, def, args);
                fields.into_iter().find_map(|(_, field)| {
                    let field = subst.ty(self.db, field);
                    self.value(field)
                })
            }
            _ => None,
        }
    }

    /// The unsized type held by what a reference to `ty` points at, which
    /// may itself be unsized.
    fn pointee(&mut self, ty: TyId) -> Option<TyId> {
        match self.db.types.kind(ty) {
            TyKind::Slice(elem) => self.value(elem),
            TyKind::Prim(Prim::Str) | TyKind::Any(_) => None,
            _ if items::is_resource(self.db, ty) => None,
            _ => self.value(ty),
        }
    }
}
