//! Types with a variable of the borrow check for each origin.
//!
//! The types in a body have no origins, since only the borrow check needs them.
//! It gives each place where one belongs a variable of its own (`liven`). Two
//! kinds of type have origins that no argument of theirs shows: a closure, in
//! what it captures and in its signature, and a `some(...)`, in what it says of
//! the hidden type. Those go in a last argument, `TyKind::Carried`.

use hex_syntax::list::List;

use super::{
    closures::Closure,
    ty::{Arg, Bounds, ClosureId, Fold, Origin, OriginPart, TyId, TyKind, Types, fold_kind},
};
use crate::{db::Db, resolve::DefId};

/// `ty` with what `next` gives in each place where an origin is missing.
pub fn liven(db: &mut Db, ty: TyId, next: &mut dyn FnMut(&mut Types) -> Origin) -> TyId {
    Liven { db, next }.fold_ty(ty)
}

struct Liven<'a> {
    db: &'a mut Db,
    next: &'a mut dyn FnMut(&mut Types) -> Origin,
}

impl Liven<'_> {
    /// `args`, the arguments of a closure in the function that it is in, with the
    /// origin parameters of the function where they are missing.
    fn of_function(&mut self, id: ClosureId, args: List<Arg>) -> List<Arg> {
        let own = self.db.member_args(self.db.closures[id.0 as usize].def);
        let own = self.db.types.list(own).to_vec();
        let mut args = self.db.types.list(args).to_vec();
        for (arg, own) in args.iter_mut().zip(own) {
            if *arg == Arg::Origin(self.db.types.erased) {
                *arg = own;
            }
        }
        self.db.types.list_of(&args)
    }

    /// `args` with as many origins as the type has beside them.
    fn carry(&mut self, args: List<Arg>, count: usize) -> List<Arg> {
        let mut args = self.db.types.list(args).to_vec();
        for arg in &mut args {
            *arg = self.fold_arg(*arg);
        }
        if count > 0 {
            let origins: Vec<Arg> = (0..count)
                .map(|_| Arg::Origin((self.next)(&mut self.db.types)))
                .collect();
            let origins = self.db.types.list_of(&origins);
            args.push(Arg::Ty(self.db.types.intern(TyKind::Carried(origins))));
        }
        self.db.types.list_of(&args)
    }
}

impl Fold for Liven<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_slots(Arg::Ty(ty)) {
            return ty;
        }
        let kind = match self.db.types.kind(ty) {
            TyKind::Closure { args, .. } | TyKind::Opaque { args, .. } if self.db.types.carried(args).is_some() => {
                return ty;
            }
            TyKind::Closure { id, args } => {
                let args = self.of_function(id, args);
                let count = closure_slots(self.db, id);
                TyKind::Closure { id, args: self.carry(args, count) }
            }
            TyKind::Opaque { def, index, args } => {
                let count = opaque_parts(self.db, def, index).len();
                TyKind::Opaque { def, index, args: self.carry(args, count) }
            }
            kind => fold_kind(self, kind),
        };
        self.db.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        match origin == self.db.types.erased {
            true => (self.next)(&mut self.db.types),
            false => origin,
        }
    }
}

/// How many origins a closure has in its captures and its signature.
fn closure_slots(db: &mut Db, id: ClosureId) -> usize {
    let Closure { params, ret, .. } = db.closures[id.0 as usize];
    let mut parts = db.types.list(params).to_vec();
    parts.push(ret);
    captured(db, id) + slots(db, &parts)
}

/// How many of the origins of a closure are in its captures, which are first.
pub fn captured(db: &mut Db, id: ClosureId) -> usize {
    let captures = db.closures[id.0 as usize].captures.clone().unwrap_or_default();
    slots(db, &captures)
}

fn slots(db: &mut Db, tys: &[TyId]) -> usize {
    let mut count = 0;
    let statics = db.types.statics;
    for &ty in tys {
        liven(db, ty, &mut |_| {
            count += 1;
            statics
        });
    }
    count
}

/// The origins of its signature that the `index`th `some(...)` in the result of
/// `def` names, each once.
pub fn opaque_parts(db: &mut Db, def: DefId, index: u32) -> Vec<OriginPart> {
    let Some(&bounds) = db.signature(def).opaques.get(index as usize) else { return Vec::new() };
    let mut parts = Vec::new();
    replace_in_bounds(db, bounds, &mut |part| {
        if !parts.contains(&part) {
            parts.push(part);
        }
        None
    });
    parts
}

// -------------------------------------------------------------------------
// The origins of a signature

/// `ty` with what `with` gives in place of each part of an origin that belongs
/// to the parameters of the signature around it, or to the header of an impl.
/// `with` is given the part as the signature itself has it.
///
/// A `some(...)` in it gets the origins that it carries.
pub fn replace(db: &mut Db, ty: TyId, with: &mut dyn FnMut(OriginPart) -> Option<Origin>) -> TyId {
    Replace { db, inside: 0, with }.fold_ty(ty)
}

pub fn replace_in_bounds(db: &mut Db, bounds: Bounds, with: &mut dyn FnMut(OriginPart) -> Option<Origin>) -> Bounds {
    Replace { db, inside: 0, with }.fold_bounds(bounds)
}

struct Replace<'a> {
    db: &'a mut Db,
    /// The function types gone into so far.
    inside: u32,
    with: &'a mut dyn FnMut(OriginPart) -> Option<Origin>,
}

impl Fold for Replace<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_origins(Arg::Ty(ty)) && !self.db.types.has_slots(Arg::Ty(ty)) {
            return ty;
        }
        let kind = match self.db.types.kind(ty) {
            TyKind::Opaque { def, index, args } if self.db.types.carried(args).is_none() => {
                let parts = opaque_parts(self.db, def, index);
                let mut args: Vec<Arg> = self.db.types.list(args).to_vec();
                args.iter_mut().for_each(|arg| *arg = self.fold_arg(*arg));
                let mut origins = Vec::with_capacity(parts.len());
                for part in parts {
                    let own = self.db.types.list_of(&[part]);
                    origins.push(Arg::Origin(self.fold_origin(own)));
                }
                if !origins.is_empty() {
                    let origins = self.db.types.list_of(&origins);
                    args.push(Arg::Ty(self.db.types.intern(TyKind::Carried(origins))));
                }
                TyKind::Opaque { def, index, args: self.db.types.list_of(&args) }
            }
            kind => fold_kind(self, kind),
        };
        self.db.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = Vec::new();
        for index in 0..origin.len() {
            let mut part = self.db.types.at(origin, index);
            let is_own = match &mut part {
                OriginPart::Fresh { param, .. } if *param == OriginPart::HEADER => true,
                OriginPart::Fresh { depth, .. } | OriginPart::Place { depth, .. } if *depth == self.inside => {
                    *depth = 0;
                    true
                }
                _ => false,
            };
            let found = if is_own { (self.with)(part) } else { None };
            match found {
                Some(found) => parts.extend_from_slice(self.db.types.list(found)),
                None => parts.push(self.db.types.at(origin, index)),
            }
        }
        self.db.types.origin(parts)
    }
}
