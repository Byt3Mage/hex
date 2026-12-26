//! Whether each parameter of a declared type may have its origins grow in a
//! value of the type (spec 10.10.4).
//!
//! It may where every use of it in the fields only gives its value out. One that
//! is behind a `&mut`, or in no field, is invariant: its origins stay as they
//! are. What is found for a type rests on the types in its fields, which may
//! come back to it, so those are worked out together: each parameter starts as
//! covariant, and going round the types until none changes ends.

use std::rc::Rc;

use hex_syntax::fx::HashMap;

use super::ty::{Arg, OriginPart, TyId, TyKind};
use crate::{db::Db, resolve::DefId};

/// How the fields of a type use one of its parameters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Use {
    is_there: bool,
    is_fixed: bool,
}

/// Whether each parameter of the type `def` is invariant, by index.
pub fn of(db: &mut Db, def: DefId) -> Rc<[bool]> {
    if let Some(found) = db.variances.get(&def) {
        return found.clone();
    }
    let mut group = vec![def];
    let mut next = 0;
    while let Some(&def) = group.get(next) {
        for field in &db.fields(def).fields {
            each_named(db, field.ty, &mut |db, def| {
                if !db.variances.contains_key(&def) && !group.contains(&def) {
                    group.push(def);
                }
            });
        }
        next += 1;
    }
    let mut uses: HashMap<DefId, Vec<Use>> = HashMap::default();
    for &def in &group {
        let count = db.param_shapes(def).len();
        uses.insert(def, vec![Use::default(); count]);
    }
    loop {
        let mut changed = false;
        for &def in &group {
            let mut own = uses[&def].clone();
            // `UnsafeCell` gives out writes through a `&` (spec 10.10.2).
            let is_fixed = db.core_name(def) == Some("UnsafeCell");
            for field in &db.fields(def).fields {
                walk(db, &uses, def, Arg::Ty(field.ty), is_fixed, &mut own);
            }
            changed |= own != uses[&def];
            uses.insert(def, own);
        }
        if !changed {
            break;
        }
    }
    for (def, uses) in uses {
        let fixed: Rc<[bool]> = uses.iter().map(|used| used.is_fixed || !used.is_there).collect();
        db.variances.insert(def, fixed);
    }
    db.variances[&def].clone()
}

/// Calls `f` with each declared type in `ty`.
pub fn each_named(db: &Db, ty: TyId, f: &mut dyn FnMut(&Db, DefId)) {
    let kind = db.types.kind(ty);
    if let TyKind::Named { def, .. } = kind {
        f(db, def);
    }
    db.types.each_part(kind, &mut |part| {
        if let Arg::Ty(part) = part {
            each_named(db, part, f);
        }
    });
}

/// Adds the uses of the parameters of `owner` in `arg` to `out`.
fn walk(db: &Db, known: &HashMap<DefId, Vec<Use>>, owner: DefId, arg: Arg, is_fixed: bool, out: &mut Vec<Use>) {
    let mut add = |index: u32| {
        if let Some(used) = out.get_mut(index as usize) {
            used.is_there = true;
            used.is_fixed |= is_fixed;
        }
    };
    let ty = match arg {
        Arg::Ty(ty) => ty,
        Arg::Origin(origin) => {
            for &part in db.types.list(origin) {
                if let OriginPart::Generic(param) = part
                    && (param.owner == owner)
                {
                    add(param.index);
                }
            }
            return;
        }
        Arg::Value(_) => return,
    };
    let kind = db.types.kind(ty);
    if let TyKind::Param(param) = kind {
        if param.owner == owner {
            add(param.index);
        }
        return;
    }
    let mut index = 0;
    let mut parts = Vec::new();
    db.types.each_part(kind, &mut |part| {
        parts.push((part, is_fixed || holds_fixed(db, kind, index, known)));
        index += 1;
    });
    for (part, is_fixed) in parts {
        walk(db, known, owner, part, is_fixed, out);
    }
}

/// Whether the `index`th part of a type, as `Types::each_part` gives them, is
/// invariant in it, by the table of spec 10.10.2.
fn holds_fixed(db: &Db, kind: TyKind, index: usize, known: &HashMap<DefId, Vec<Use>>) -> bool {
    match kind {
        TyKind::Named { def, .. } => match (db.variances.get(&def), known.get(&def)) {
            (Some(fixed), _) => fixed.get(index).copied().unwrap_or(false),
            (None, Some(uses)) => uses.get(index).is_some_and(|used| used.is_fixed),
            (None, None) => false,
        },
        _ => is_fixed_in(db, kind, index),
    }
}

/// The same, for a type that is not declared.
pub fn is_fixed_in(db: &Db, kind: TyKind, index: usize) -> bool {
    match kind {
        TyKind::Ref { mutable, .. } => mutable && (index == 1),
        TyKind::Raw { mutable, .. } => mutable,
        TyKind::Any { traits, .. } => {
            let count = |id| db.types.trait_ref(id).args.len() + db.types.trait_ref(id).fixed.len();
            let traits: usize = db.types.list(traits).iter().map(|&id| count(id)).sum();
            index < traits
        }
        TyKind::Fn { .. }
        | TyKind::Assoc { .. }
        | TyKind::Call { .. }
        | TyKind::Opaque { .. }
        | TyKind::Closure { .. }
        | TyKind::FnDef { .. }
        | TyKind::Carried(_)
        | TyKind::Type(_) => true,
        _ => false,
    }
}
