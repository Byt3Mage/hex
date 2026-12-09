//! Trait objects: which trait methods a vtable holds, and when an
//! `any(..)` implements a trait itself.
//!
//! A method is *dynamic* when it can be called through a vtable: it takes
//! `&Self` or `&mut Self` first, has no generic or comptime parameters of
//! its own, and names `Self` nowhere else, except as the owner of an
//! associated type (`Self::Item`), which the `any(..)` fixes. A vtable
//! holds a trait's dynamic methods only (`mir::vtable`), and calling any
//! other method on an `any` is an error at the call.
//!
//! An `any(..)` implements a trait it lists, or one they require, only when
//! every method of that trait and of the traits it requires is dynamic, and
//! every associated const among them is fixed by the `any(..)`: generic
//! code given the `any` as a `T` bounded by the trait may use any of them.

use super::{
    traits,
    ty::{Arg, GenericId, List, TraitRef, TraitRefId, TyId, TyKind},
};
use crate::{db::Db, resolve::DefId};

/// Why a method cannot be called through a vtable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotDynamic {
    /// Its first parameter is not `&Self` or `&mut Self`.
    NoReceiver,
    /// It has generic or comptime parameters of its own.
    Generic,
    /// It names `Self` outside its receiver.
    UsesSelf,
}

impl NotDynamic {
    /// The reason, as the end of a message.
    pub fn reason(self) -> &'static str {
        match self {
            NotDynamic::NoReceiver => "it does not take `&Self` or `&mut Self` first",
            NotDynamic::Generic => "it has generic or comptime parameters",
            NotDynamic::UsesSelf => "it names `Self` outside its receiver",
        }
    }
}

/// What keeps an `any(..)` from implementing a trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gap {
    /// A method of the trait or of one it requires is not dynamic.
    Method(DefId, NotDynamic),
    /// An associated const the `any(..)` does not fix.
    Const(DefId),
}

/// Whether the trait method `method` can be called through a vtable.
pub fn dynamic(db: &mut Db, method: DefId) -> Result<(), NotDynamic> {
    let trait_def = db.container(method);
    let self_ty = db
        .types
        .intern(TyKind::Param(GenericId { owner: trait_def, index: GenericId::SELF }));
    if !db.generics(method).params.is_empty() {
        return Err(NotDynamic::Generic);
    }
    let sig = db.fn_sig(method);
    let Some((&receiver, rest)) = sig.params.split_first() else {
        return Err(NotDynamic::NoReceiver);
    };
    if !matches!(db.types.kind(receiver), TyKind::Ref { to, .. } if to == self_ty) {
        return Err(NotDynamic::NoReceiver);
    }
    let uses_self = rest.iter().chain([&sig.ret]).any(|&ty| names_self(db, ty, self_ty));
    match uses_self {
        true => Err(NotDynamic::UsesSelf),
        false => Ok(()),
    }
}

/// Whether `ty` names `self_ty` other than as the owner of an associated
/// type.
fn names_self(db: &Db, ty: TyId, self_ty: TyId) -> bool {
    crate::stack::deep(|| {
        if ty == self_ty {
            return true;
        }
        match db.types.kind(ty) {
            TyKind::Assoc { of, .. } if of == self_ty => false,
            kind => {
                let mut found = false;
                db.types.each_part(kind, &mut |part| {
                    found = found || matches!(part, Arg::Ty(part) if names_self(db, part, self_ty));
                });
                found
            }
        }
    })
}

/// What keeps `any(listed)`, the type `object`, from implementing
/// `wanted`, a trait among `listed` or one they require; `None` when
/// nothing does.
pub fn gap(db: &mut Db, listed: List<TraitRefId>, wanted: TraitRef, object: TyId) -> Option<Gap> {
    let fixed: Vec<DefId> = db
        .types
        .trait_refs(listed)
        .flat_map(|t| db.types.list(t.assoc).iter().map(|&(item, _)| item))
        .collect();
    let wanted = db.types.intern_trait_ref(wanted);
    let wanted = db.types.intern_list(&[wanted]);
    for trait_ref in traits::elaborate(db, wanted, object) {
        let def = db.trait_def(trait_ref.def);
        for &method in &def.methods {
            if let Err(why) = dynamic(db, method) {
                return Some(Gap::Method(method, why));
            }
        }
        if let Some(&item) = def.consts.iter().find(|item| !fixed.contains(item)) {
            return Some(Gap::Const(item));
        }
    }
    None
}
