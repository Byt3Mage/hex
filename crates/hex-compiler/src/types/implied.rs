//! What the references in a declared type ask of its parameters (spec 10.9.5).
//!
//! A `&'o T` is well-formed only when `T` outlives `'o`, so a type that holds
//! one asks the same of its arguments, with nothing written. As in `variance`,
//! this rests on the types in the fields, which may come back to it, so those
//! are worked out together until nothing is new.

use std::rc::Rc;

use hex_syntax::fx::HashMap;

use super::{
    subst::Subst,
    ty::{Arg, Origin, TyId, TyKind},
    variance::each_named,
};
use crate::{db::Db, resolve::DefId};

/// That everything the type borrows outlives the origin.
pub type Outlives = (TyId, Origin);

/// How often the types of a group are gone round. One that holds itself with
/// ever larger arguments never ends, and has no layout either (spec 12.5.6).
const ROUNDS: usize = 64;

/// What the references in the fields of the type `def` ask, in terms of its
/// parameters.
pub fn of(db: &mut Db, def: DefId) -> Rc<[Outlives]> {
    if let Some(found) = db.implied.get(&def) {
        return found.clone();
    }
    let mut group = vec![def];
    let mut next = 0;
    while let Some(&def) = group.get(next) {
        for field in &db.fields(def).fields {
            each_named(db, field.ty, &mut |db, def| {
                if !db.implied.contains_key(&def) && !group.contains(&def) {
                    group.push(def);
                }
            });
        }
        next += 1;
    }
    let mut known: HashMap<DefId, Vec<Outlives>> = group.iter().map(|&def| (def, Vec::new())).collect();
    for _ in 0..ROUNDS {
        let mut changed = false;
        for &def in &group {
            let mut own = known[&def].clone();
            for field in &db.fields(def).fields {
                walk(db, &known, def, field.ty, &mut own);
            }
            changed |= own.len() != known[&def].len();
            known.insert(def, own);
        }
        if !changed {
            break;
        }
    }
    for (def, found) in known {
        db.implied.insert(def, found.into());
    }
    db.implied[&def].clone()
}

/// Adds what the references in `ty`, a part of the type `owner`, ask to `out`.
fn walk(db: &mut Db, known: &HashMap<DefId, Vec<Outlives>>, owner: DefId, ty: TyId, out: &mut Vec<Outlives>) {
    let mut add = |found: Outlives| {
        if !out.contains(&found) {
            out.push(found);
        }
    };
    let kind = db.types.kind(ty);
    match kind {
        // It asks for this where it is called.
        TyKind::Fn { .. } => return,
        TyKind::Ref { origin, to, .. } => {
            if db.types.has_params(Arg::Ty(to)) || db.types.has_origins(Arg::Ty(to)) {
                add((to, origin));
            }
        }
        TyKind::Named { def, args } => {
            let asked = match (db.implied.get(&def), known.get(&def)) {
                (Some(found), _) => found.to_vec(),
                (None, Some(found)) => found.clone(),
                (None, None) => unreachable!("it is one of the group"),
            };
            let subst = Subst::of(def, args);
            for (ty, origin) in asked {
                add((
                    subst.ty(db, Some(owner), ty),
                    subst.apply_origin(db, Some(owner), origin),
                ));
            }
        }
        _ => {}
    }
    let mut parts = Vec::new();
    db.types.each_part(kind, &mut |part| parts.push(part));
    for part in parts {
        if let Arg::Ty(part) = part {
            walk(db, known, owner, part, out);
        }
    }
}
