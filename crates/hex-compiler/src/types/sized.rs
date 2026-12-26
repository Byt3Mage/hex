//! Which types have a known size, the core trait `Sized` (spec 5.2.13 to 5.2.16).
//!
//! `str`, `[T]`, `any(...)`, and foreign types have none, and every other type has
//! one. A parameter may stand for any type, so it has one only where something says
//! so: the bound `Sized`, or that the declaration holds a value of it, in a parameter,
//! the result, a field, or a bound. What implements a trait has one when a method that
//! each impl must write holds a value of `Self`, and the same goes for the associated
//! types of the trait.
//!
//! So what follows from a declaration is checked where the declaration is used
//! (`missing`), and what its body does with a type is checked once, there.

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    list::List,
};

use super::{
    items::{ConstKind, ParamKind},
    kinds,
    subst::Subst,
    traits::{self, Answer, Env},
    ty::{Arg, GenericId, TyId, TyKind},
    variance::each_named,
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// How often the types of a group are gone round, as in `implied`.
const ROUNDS: usize = 64;

/// Whether `ty` has a known size, for the trait `Sized`, which is `def`.
pub fn answer(db: &mut Db, env: Env, def: DefId, ty: TyId) -> Answer {
    match db.types.kind(ty) {
        TyKind::Error(_) | TyKind::Var { .. } => return Answer::Unknown,
        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } => {}
        _ if kinds::is_unsized(db, ty) => return Answer::No,
        _ => return Answer::builtin(List::EMPTY),
    }
    if let Some(bounds) = traits::bounds_of(db, env, ty) {
        for bound in traits::elaborate(db, env, bounds.traits, ty) {
            if (bound.def == def) || holds(db, bound.def, None) {
                return Answer::builtin(List::EMPTY);
            }
        }
    }
    let own = db.types.erase(ty);
    let mut at = env;
    while let Some(def) = at {
        match declared_in(db, def) {
            Some(known) if known.contains(&own) => return Answer::builtin(List::EMPTY),
            Some(_) => {}
            None => return Answer::Unknown,
        }
        at = db.impl_or_trait(def).filter(|&parent| parent != def);
    }
    match db.types.kind(ty) {
        TyKind::Assoc { item, .. } if is_held(db, item) => Answer::builtin(List::EMPTY),
        // What it is, is known once it is computed, and so is what a function that
        // computes a type does with its parameters.
        TyKind::Call { .. } => Answer::Unknown,
        TyKind::Param(_) if env.is_some_and(|env| computes_a_type(db, env)) => Answer::Unknown,
        _ => Answer::No,
    }
}

fn computes_a_type(db: &mut Db, def: DefId) -> bool {
    (db.def(def).kind == DefKind::Fn) && {
        let ret = db.signature(def).ret;
        matches!(db.types.kind(ret), TyKind::Type(_))
    }
}

/// Whether each type that implements the trait `of` has a size, or with `item`, what
/// each gives for that associated type: a method that every impl must write holds a
/// value of it. While a signature there is worked out, it counts as holding none.
pub fn holds(db: &mut Db, of: DefId, item: Option<DefId>) -> bool {
    if let Some(&known) = db.trait_holds.get(&(of, item)) {
        return known;
    }
    let own = GenericId::self_of(of);
    let mut is_final = true;
    let answer = db.members(of).into_iter().any(|member| {
        if (db.def(member).kind != DefKind::Fn) || db.has_default(member) {
            return false;
        }
        let known = declared_in(db, member);
        is_final &= known.is_some();
        known
            .iter()
            .flat_map(|known| known.iter())
            .any(|&ty| match db.types.kind(ty) {
                TyKind::Param(param) => (param == own) && item.is_none(),
                TyKind::Assoc { of, item: found, .. } => {
                    (Some(found) == item) && (db.types.kind(of) == TyKind::Param(own))
                }
                _ => false,
            })
    });
    if answer || is_final {
        db.trait_holds.insert((of, item), answer);
    }
    answer
}

/// `holds` for the associated type `item`.
fn is_held(db: &mut Db, item: DefId) -> bool {
    match db.def(item).parent {
        Some(parent) if db.def(parent).kind == DefKind::Trait => holds(db, parent, Some(item)),
        _ => false,
    }
}

/// Whether what implements the trait of `item` must give a type with a size for it,
/// and `value` has none.
pub fn lacks(db: &mut Db, env: Env, item: DefId, value: TyId) -> bool {
    is_held(db, item) && missing(db, env, value, true).is_some()
}

/// The parameters and associated types of `def` that have a size because of how
/// `def` is declared, with their origins erased. `None` while that is worked out.
pub fn declared_in(db: &mut Db, def: DefId) -> Option<Rc<[TyId]>> {
    if let Some(known) = db.sized_in.get(&def) {
        return Some(known.clone());
    }
    if db.generics.running(def) {
        return None;
    }
    let env = Some(def);
    if matches!(db.def(def).kind, DefKind::Struct | DefKind::Union) {
        return in_type(db, def);
    }
    let mut out = Vec::new();
    asked(db, def, &HashMap::default(), &mut out);
    match db.def(def).kind {
        DefKind::Fn => {
            if db.signatures.running(def) {
                return None;
            }
            let signature = db.signature(def);
            for &ty in signature.params.iter().chain([&signature.ret]) {
                gather(db, env, ty, true, &HashMap::default(), &mut out);
            }
        }
        DefKind::Impl => {
            if db.impl_headers.running(def) {
                return None;
            }
            let header = db.impl_header(def);
            gather(db, env, header.self_ty, false, &HashMap::default(), &mut out);
            let args = header.trait_ref.map_or(List::EMPTY, |trait_ref| trait_ref.args);
            for index in 0..args.len() {
                if let Arg::Ty(ty) = db.types.at(args, index) {
                    gather(db, env, ty, false, &HashMap::default(), &mut out);
                }
            }
        }
        DefKind::Const | DefKind::Static => {
            if db.const_items.running(def) {
                return None;
            }
            match db.const_item(def).kind {
                ConstKind::Value { ty, .. } => gather(db, env, ty, true, &HashMap::default(), &mut out),
                // An alias is what it stands for.
                ConstKind::Type { value: Some(ty), .. } => gather(db, env, ty, false, &HashMap::default(), &mut out),
                _ => {}
            }
        }
        _ => {}
    }
    let out: Rc<[TyId]> = out.into();
    db.sized_in.insert(def, out.clone());
    Some(out)
}

/// `declared_in` for a struct or a union. Its fields may lead back to it, so all that they
/// lead to are worked out together, until nothing is new.
fn in_type(db: &mut Db, def: DefId) -> Option<Rc<[TyId]>> {
    let mut group = vec![def];
    let mut next = 0;
    while let Some(&def) = group.get(next) {
        if db.fields.running(def) || db.generics.running(def) {
            return None;
        }
        for field in &db.fields(def).fields {
            each_named(db, field.ty, &mut |db, def| {
                let is_new = !db.sized_in.contains_key(&def) && !group.contains(&def);
                if is_new && matches!(db.def(def).kind, DefKind::Struct | DefKind::Union) {
                    group.push(def);
                }
            });
        }
        next += 1;
    }
    let mut known: HashMap<DefId, Vec<TyId>> = HashMap::default();
    for &def in &group {
        known.insert(def, Vec::new());
    }
    for _ in 0..ROUNDS {
        let mut changed = false;
        for &def in &group {
            let mut own = known[&def].clone();
            asked(db, def, &known, &mut own);
            for field in &db.fields(def).fields {
                gather(db, Some(def), field.ty, true, &known, &mut own);
            }
            changed |= own.len() != known[&def].len();
            known.insert(def, own);
        }
        if !changed {
            break;
        }
    }
    for (def, found) in known {
        db.sized_in.insert(def, found.into());
    }
    db.sized_in.get(&def).cloned()
}

/// Adds to `out` what the bounds of the parameters of `def` need the size of: a
/// parameter that is `Sized`, and what is passed to a function or a trait's method,
/// or comes from it, as `A` and `B` in `F: type(fn(A): B)`.
fn asked(db: &mut Db, def: DefId, known: &HashMap<DefId, Vec<TyId>>, out: &mut Vec<TyId>) {
    let env = Some(def);
    let sized = db.core_def("Sized");
    for (index, param) in db.generics(def).params.iter().enumerate() {
        let ParamKind::Type(bounds) = param.kind else { continue };
        let own = GenericId { owner: def, index: index as u32 };
        let own = db.types.intern(TyKind::Param(own));
        if let Some(sized) = sized
            && traits::from_bounds(db, env, bounds.traits, sized, List::EMPTY, own).is_some()
        {
            gather(db, env, own, true, known, out);
        }
        for index in 0..bounds.traits.len() {
            let bound = db.types.at(bounds.traits, index);
            let bound = db.types.trait_ref(bound);
            for index in 0..bound.args.len() {
                if let Arg::Ty(ty) = db.types.at(bound.args, index) {
                    gather(db, env, ty, false, known, out);
                }
            }
            for index in 0..bound.fixed.len() {
                if let (item, Arg::Ty(ty)) = db.types.at(bound.fixed, index) {
                    let is_value = is_held(db, item);
                    gather(db, env, ty, is_value, known, out);
                }
            }
        }
    }
}

/// Adds to `out` each parameter and associated type that `ty` needs the size of.
fn gather(db: &mut Db, env: Env, ty: TyId, is_value: bool, known: &HashMap<DefId, Vec<TyId>>, out: &mut Vec<TyId>) {
    each_value(db, env, ty, is_value, known, &mut |db, ty| {
        if matches!(db.types.kind(ty), TyKind::Param(_) | TyKind::Assoc { .. }) {
            let ty = db.types.erase(ty);
            if !out.contains(&ty) {
                out.push(ty);
            }
        }
        false
    });
}

/// The first type that `ty` needs the size of and that has none, or is not known to.
/// `is_value` says that `ty` itself needs one.
pub fn missing(db: &mut Db, env: Env, ty: TyId, is_value: bool) -> Option<TyId> {
    let sized = db.core_def("Sized")?;
    let mut found = None;
    let mut held = Vec::new();
    each_value(db, env, ty, is_value, &HashMap::default(), &mut |db, ty| {
        let lacks = !traits::implements(db, env, sized, ty);
        if lacks {
            found = Some(ty);
        }
        held.push(ty);
        lacks
    });
    if found.is_none() {
        // Everything in them was looked at, so none of it is again.
        held.retain(|&ty| !db.types.is_open(Arg::Ty(ty)));
        db.sized.extend(held);
    }
    found
}

/// Calls `f` with each type of which `ty` holds a value, or is only a type when it
/// has a size, until `f` gives true. `known` has the types that `sized_in` does not
/// have yet.
fn each_value(
    db: &mut Db,
    env: Env,
    ty: TyId,
    is_value: bool,
    known: &HashMap<DefId, Vec<TyId>>,
    f: &mut dyn FnMut(&mut Db, TyId) -> bool,
) -> bool {
    // One type may be in another many times over.
    let mut seen: HashSet<(TyId, bool)> = HashSet::default();
    let mut left = vec![(ty, is_value)];
    while let Some((ty, is_value)) = left.pop() {
        // What `Db::sized` has holds no unsized type, and no parameter.
        if db.sized.contains(&ty) || !seen.insert((ty, is_value)) {
            continue;
        }
        if is_value && f(db, ty) {
            return true;
        }
        if is_value && seen.contains(&(ty, false)) {
            continue;
        }
        let kind = db.types.kind(ty);
        let holds = matches!(
            kind,
            TyKind::Array(..) | TyKind::Slice(_) | TyKind::Simd(..) | TyKind::Record { .. } | TyKind::Fn { .. }
        );
        let from = left.len();
        if let TyKind::Named { def, args } = kind
            && matches!(db.def(def).kind, DefKind::Struct | DefKind::Union)
        {
            let needs: Vec<TyId> = match known.get(&def) {
                Some(needs) => needs.clone(),
                None => declared_in(db, def).map_or(Vec::new(), |needs| needs.to_vec()),
            };
            let subst = Subst::of(def, args);
            for need in needs {
                left.push((subst.ty(db, env, need), true));
            }
        }
        db.types.each_part(kind, &mut |part| {
            if let Arg::Ty(part) = part {
                left.push((part, holds));
            }
        });
        // The first part comes first.
        left[from..].reverse();
    }
    false
}
