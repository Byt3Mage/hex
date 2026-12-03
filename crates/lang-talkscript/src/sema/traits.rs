//! Trait solving: whether a type implements a trait, and what an
//! associated type stands for.
//!
//! A type implements a trait in one of four ways, tried in this order:
//!
//! 1. A bound: a generic parameter implements the traits in its bounds and
//!    their supertraits, and `any(A, B)` implements `A` and `B`.
//! 2. The `Copy` rule: a type is `Copy` when it is not `Move` and contains
//!    nothing `Move`; `Move` is the opposite.
//! 3. The compiler: function types implement `Call`, and the primitives and
//!    built-in compound types implement the traits in `tables/auto.rs`.
//! 4. An impl from the impl table, whose own bounds must hold.
//!
//! Inference variables make some answers unknown until more is learned;
//! `Answer::Unknown` says so, and the body checker asks again later.

use std::collections::HashSet;

use super::{
    impls::{self, Head},
    items,
    subst::Subst,
    tables::auto,
    ty::{Arg, Field, GenericId, TraitRef, TyId, TyKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// Whether a type implements a trait.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Yes(Found),
    No,
    /// The type is an inference variable, or contains one where it
    /// matters, or is the error type, which is never reported again.
    Unknown,
}

/// How a trait is implemented, and the trait's arguments as the
/// implementation gives them. Coherence allows one impl per type
/// constructor whatever the trait's arguments, so the arguments are an
/// answer, not part of the question: the impl `FromResidual(?never) for
/// ?U` says what `?int` is `FromResidual` of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub source: Source,
    pub trait_args: Box<[Arg]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// A written impl, with its parameters' values for this type.
    Impl { def: DefId, subst: Subst },
    /// A bound on a generic parameter or `any`.
    Bound,
    /// The `Copy` rule or the compiler's own tables.
    Builtin,
}

/// Whether `ty` implements the trait `trait_def`.
pub fn solve(db: &mut Db, trait_def: DefId, ty: TyId) -> Answer {
    let name = db.core_name(trait_def).map(str::to_string);
    let builtin = |trait_args: Box<[Arg]>| Answer::Yes(Found { source: Source::Builtin, trait_args });
    match db.types.kind(ty).clone() {
        TyKind::Var(_) | TyKind::Error => return Answer::Unknown,
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            return from_bounds(db, &bounds, trait_def, ty);
        }
        TyKind::Any(traits) => return from_bounds(db, &traits, trait_def, ty),
        TyKind::Assoc { of, item } => {
            return match assoc_of(db, of, item) {
                Some(found) => solve(db, trait_def, found),
                // An associated type of a parameter has no known traits.
                None => Answer::No,
            };
        }
        _ => {}
    }
    match name.as_deref() {
        Some("Copy") => return from_truth(copy(db, ty), builtin(Box::new([]))),
        Some("Move") => return from_truth(copy(db, ty).map(|c| !c), builtin(Box::new([]))),
        Some("Call") => {
            if let TyKind::Fn { params, .. } = db.types.kind(ty).clone() {
                let fields = params
                    .iter()
                    .enumerate()
                    .map(|(i, &p)| (Field::Index(i as u32), p))
                    .collect();
                let args = db.types.intern(TyKind::Record { union: false, fields });
                return builtin(Box::new([Arg::Ty(args)]));
            }
        }
        _ => {}
    }
    if let Some(name) = &name {
        if let TyKind::Prim(prim) = db.types.kind(ty)
            && auto::prim_implements(name, *prim)
        {
            return builtin(Box::new([]));
        }
        if let Some((shape, elems)) = auto::shape_of(db, ty)
            && auto::shape_implements(name, shape)
        {
            let answers: Vec<Option<bool>> = elems.iter().map(|&e| truth(solve(db, trait_def, e))).collect();
            return from_truth(all(answers), builtin(Box::new([])));
        }
    }
    from_impl(db, trait_def, ty)
}

/// Whether `ty` satisfies the bound `goal`: it implements the trait with
/// exactly these arguments and fixed associated types. `None` when it
/// cannot be told yet. Meant for types without inference variables; the
/// body checker unifies the arguments `solve` finds instead.
pub fn satisfies(db: &mut Db, goal: &TraitRef, ty: TyId) -> Option<bool> {
    let found = match solve(db, goal.def, ty) {
        Answer::Yes(found) => found,
        Answer::No => return Some(false),
        Answer::Unknown => return None,
    };
    let same_args = found
        .trait_args
        .iter()
        .zip(goal.args.iter())
        .all(|(a, b)| same_arg(db, a, b));
    if !same_args {
        return Some(false);
    }
    for &(item, want) in goal.assoc.iter() {
        match assoc_of(db, ty, item) {
            Some(have) if (have == want) || (have == TyId::ERROR) || (want == TyId::ERROR) => {}
            Some(_) => return Some(false),
            None => return None,
        }
    }
    Some(true)
}

/// Equal arguments, treating the error type as equal to anything.
fn same_arg(db: &Db, a: &Arg, b: &Arg) -> bool {
    match (a, b) {
        (Arg::Ty(a), Arg::Ty(b)) => (a == b) || db.types.contains_error(*a) || db.types.contains_error(*b),
        _ => a == b,
    }
}

/// The type the associated type `item` stands for in `ty`'s implementation
/// of `item`'s trait, such as `int` for `Output` in `?int`. `None` when it
/// is not known: `ty` is a parameter whose bounds do not fix it, or does
/// not implement the trait.
pub fn assoc_of(db: &mut Db, ty: TyId, item: DefId) -> Option<TyId> {
    let trait_def = db.def(item).parent?;
    match db.types.kind(ty).clone() {
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            return fixed_by(db, &bounds, ty, item);
        }
        TyKind::Any(traits) => return fixed_by(db, &traits, ty, item),
        // `Call` has one associated type, `Output`: the return type.
        TyKind::Fn { ret, .. } if db.core_name(trait_def) == Some("Call") => return Some(ret),
        TyKind::Var(_) | TyKind::Error | TyKind::Assoc { .. } => return None,
        _ => {}
    }
    let Answer::Yes(Found {
        source: Source::Impl { def: impl_def, subst },
        trait_args,
    }) = solve(db, trait_def, ty)
    else {
        return None;
    };
    let name = db.def(item).name?;
    if let Some(given) = items::child_named(db, impl_def, name, DefKind::Const) {
        let value = items::assoc_value(db, given);
        return Some(subst.ty(db, value));
    }
    // The impl relies on the trait's default, written in terms of the
    // trait's `Self` and parameters.
    let default = db.assoc_ty(item).ty?;
    let subst = trait_subst(trait_def, ty, &trait_args);
    Some(subst.ty(db, default))
}

/// The associated type `item` as fixed by one of `bounds`, as the bound
/// `type(fn(int): bool)` fixes `Call`'s `Output` to `bool`.
fn fixed_by(db: &mut Db, bounds: &[TraitRef], self_ty: TyId, item: DefId) -> Option<TyId> {
    elaborate(db, bounds, self_ty)
        .iter()
        .flat_map(|bound| bound.assoc.iter())
        .find(|(fixed, _)| *fixed == item)
        .map(|&(_, ty)| ty)
}

/// The substitution that gives a trait's `Self` and parameters their
/// values for one implementation.
fn trait_subst(trait_def: DefId, self_ty: TyId, args: &[Arg]) -> Subst {
    let mut subst = Subst::new();
    subst.insert(GenericId { owner: trait_def, index: GenericId::SELF }, Arg::Ty(self_ty));
    for (index, arg) in args.iter().enumerate() {
        subst.insert(GenericId { owner: trait_def, index: index as u32 }, arg.clone());
    }
    subst
}

/// `bounds` and every supertrait they imply for `self_ty`: `T: type(Ord)`
/// also gives `T: type(Eq)`. Each trait's supertraits are added once, so
/// supertraits that name each other do not loop.
pub fn elaborate(db: &mut Db, bounds: &[TraitRef], self_ty: TyId) -> Vec<TraitRef> {
    let mut out: Vec<TraitRef> = Vec::new();
    let mut expanded: HashSet<DefId> = HashSet::new();
    let mut pending: Vec<TraitRef> = bounds.to_vec();
    pending.reverse();
    while let Some(bound) = pending.pop() {
        if expanded.insert(bound.def) {
            let supers = db.trait_def(bound.def).supers.clone();
            let subst = trait_subst(bound.def, self_ty, &bound.args);
            for sup in supers.iter().rev() {
                pending.push(subst.trait_ref(db, sup));
            }
        }
        if !out.contains(&bound) {
            out.push(bound);
        }
    }
    out
}

/// The answer from a list of bounds that `ty` is known to satisfy.
fn from_bounds(db: &mut Db, bounds: &[TraitRef], trait_def: DefId, ty: TyId) -> Answer {
    match elaborate(db, bounds, ty).into_iter().find(|b| b.def == trait_def) {
        Some(bound) => Answer::Yes(Found { source: Source::Bound, trait_args: bound.args }),
        None => Answer::No,
    }
}

/// The answer from the impl table: the impl for `ty`'s head, if its own
/// bounds hold for the parameters `ty` gives it.
fn from_impl(db: &mut Db, trait_def: DefId, ty: TyId) -> Answer {
    let Some(head) = impls::head_of(db, ty) else { return Answer::No };
    let Some(impl_def) = db.impl_table().trait_impl(trait_def, head) else { return Answer::No };
    let Some(subst) = impls::match_head(db, impl_def, ty) else { return Answer::No };
    match bounds_hold(db, impl_def, &subst) {
        Some(true) => {}
        Some(false) => return Answer::No,
        None => return Answer::Unknown,
    }
    let header = db.impl_header(impl_def);
    let trait_ref = header
        .trait_ref
        .as_ref()
        .expect("the table holds only trait impls here");
    let trait_args = trait_ref.args.iter().map(|a| subst.arg(db, a)).collect();
    Answer::Yes(Found {
        source: Source::Impl { def: impl_def, subst },
        trait_args,
    })
}

/// Whether the bounds on `owner`'s generic parameters hold once `subst`
/// gives the parameters their values.
pub fn bounds_hold(db: &mut Db, owner: DefId, subst: &Subst) -> Option<bool> {
    let generics = db.generics(owner);
    let mut answers = Vec::new();
    for (index, param) in generics.params.iter().enumerate() {
        let items::ParamKind::Type { bounds } = &param.kind else { continue };
        let param_ty = db.types.intern(TyKind::Param(GenericId { owner, index: index as u32 }));
        let ty = subst.ty(db, param_ty);
        for bound in bounds {
            let bound = subst.trait_ref(db, bound);
            answers.push(satisfies(db, &bound, ty));
        }
    }
    all(answers)
}

// -------------------------------------------------------------------------
// Copy

/// Whether values of `ty` are copied when used: the `Copy` rule. A type is
/// `Copy` unless it has a `Move` impl or contains something that is not
/// `Copy`. References, raw pointers and function values are always
/// `Copy`, whatever they point at; `any` never is, since its type is
/// unknown. A generic parameter is `Copy` only when bounded by `Copy`.
/// `None` when an inference variable stands in the way.
pub fn copy(db: &mut Db, ty: TyId) -> Option<bool> {
    copy_in(db, ty, &mut Vec::new())
}

/// `copy`, with the named types being looked inside on `stack`. A type
/// that contains itself by value has no finite size and is rejected
/// elsewhere; meeting it again here counts as `Copy`, so the check ends.
fn copy_in(db: &mut Db, ty: TyId, stack: &mut Vec<DefId>) -> Option<bool> {
    match db.types.kind(ty).clone() {
        TyKind::Prim(_)
        | TyKind::Ref { .. }
        | TyKind::Raw(_)
        | TyKind::Fn { .. }
        | TyKind::Enum { .. }
        | TyKind::Type(_)
        | TyKind::Error => Some(true),
        TyKind::Var(_) => None,
        TyKind::Any(_) => Some(false),
        TyKind::Optional(elem) | TyKind::Array(elem, _) | TyKind::Slice(elem) => copy_in(db, elem, stack),
        TyKind::Record { fields, .. } => {
            let answers: Vec<_> = fields.iter().map(|&(_, field)| copy_in(db, field, stack)).collect();
            all(answers)
        }
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            let copy_trait = db.core_item("Copy").expect("core declares Copy");
            Some(elaborate(db, &bounds, ty).iter().any(|b| b.def == copy_trait))
        }
        TyKind::Assoc { of, item } => match assoc_of(db, of, item) {
            Some(found) => copy_in(db, found, stack),
            // Nothing says an unresolved associated type can be copied.
            None => Some(false),
        },
        TyKind::Named { def, args } => {
            if stack.contains(&def) {
                return Some(true);
            }
            let move_trait = db.core_item("Move").expect("core declares Move");
            if db.impl_table().trait_impl(move_trait, Head::Named(def)).is_some() {
                return Some(false);
            }
            let fields = match &db.adt(def).kind {
                items::AdtKind::Struct(fields) | items::AdtKind::Union(fields) => fields.clone(),
                items::AdtKind::Enum { .. } => return Some(true),
            };
            let mut subst = Subst::new();
            for (index, arg) in args.iter().enumerate() {
                subst.insert(GenericId { owner: def, index: index as u32 }, arg.clone());
            }
            stack.push(def);
            let mut answers = Vec::with_capacity(fields.len());
            for (_, field) in fields {
                let field = subst.ty(db, field);
                answers.push(copy_in(db, field, stack));
            }
            stack.pop();
            all(answers)
        }
    }
}

// -------------------------------------------------------------------------
// Combining answers

/// All of several answers: false if any is false, unknown if any is
/// unknown, otherwise true.
fn all(answers: Vec<Option<bool>>) -> Option<bool> {
    if answers.contains(&Some(false)) {
        return Some(false);
    }
    if answers.contains(&None) {
        return None;
    }
    Some(true)
}

/// An answer as a truth value, `None` for unknown.
fn truth(answer: Answer) -> Option<bool> {
    match answer {
        Answer::Yes(_) => Some(true),
        Answer::No => Some(false),
        Answer::Unknown => None,
    }
}

/// `yes` when `truth` is true.
fn from_truth(truth: Option<bool>, yes: Answer) -> Answer {
    match truth {
        Some(true) => yes,
        Some(false) => Answer::No,
        None => Answer::Unknown,
    }
}
