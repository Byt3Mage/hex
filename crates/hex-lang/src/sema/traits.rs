//! Trait solving: whether a type implements a trait, and what an
//! associated type stands for.
//!
//! A type implements a trait in one of four ways, tried in this order:
//!
//! 1. A bound: a generic parameter implements the traits in its bounds and
//!    their supertraits, and `any(A, B)` implements `A` and `B`.
//! 2. The `Copy` rule: a type is `Copy` when it is not `Move` and contains
//!    nothing `Move`; `Move` is the opposite.
//! 3. The compiler: function types and closures implement `Call`, and the
//!    primitives and built-in compound types implement the traits in
//!    `tables/auto.rs`.
//! 4. An impl from the impl table, whose own bounds must hold.
//!
//! A trait with parameters may be implemented several times for one type,
//! as `Mul(f32)` and `Mul(Vec2)` for `Vec2`. The question then includes the
//! trait's arguments as far as they are known, and the implementations
//! whose arguments do not fit are dropped. Exactly one must be left; if
//! several are, the arguments are not known well enough yet.
//!
//! Inference variables make some answers unknown until more is learned;
//! `Answer::Unknown` says so, and the body checker asks again later.

use std::{collections::HashSet, mem};

use super::{
    impls::{self, Head},
    items,
    subst::Subst,
    tables::auto::{self, Rhs},
    ty::{Arg, Field, GenericId, TraitRef, TyId, TyKind, VarKind},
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
    /// Not known yet: the type or an argument is an inference variable,
    /// several implementations still fit, or the type is the error type,
    /// which is never reported again.
    Unknown,
}

/// How a trait is implemented, and the trait's arguments as the
/// implementation gives them. The caller unifies these with the arguments
/// it asked about, which may still hold inference variables: `2.0` in
/// `v * 2.0` becomes `f32` when `Mul(f32)` is found for `Vec2`.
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

/// Whether `ty` implements the trait `trait_def` with arguments that fit
/// `args`, one per trait parameter. Inference variables in `args` stand
/// for arguments not known yet.
pub fn solve(db: &mut Db, trait_def: DefId, args: &[Arg], ty: TyId) -> Answer {
    let name = db.core_name(trait_def).map(str::to_string);
    match db.types.kind(ty).clone() {
        TyKind::Var(..) | TyKind::Error => return Answer::Unknown,
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            return from_bounds(db, &bounds, trait_def, args, ty);
        }
        TyKind::Any(traits) => return from_bounds(db, &traits, trait_def, args, ty),
        TyKind::Assoc { of, args: of_args, item } => {
            return match assoc_of(db, of, &of_args, item) {
                Some(found) => solve(db, trait_def, args, found),
                // An associated type of a parameter has no known traits.
                None => Answer::No,
            };
        }
        // A type function not run yet: nothing is known of its result.
        TyKind::Call { .. } => return Answer::No,
        _ => {}
    }
    match name.as_deref() {
        Some("Copy") => return from_truth(copy(db, ty), builtin(Box::new([]))),
        Some("Move") => return from_truth(copy(db, ty).map(|c| !c), builtin(Box::new([]))),
        Some("Call") => {
            if let TyKind::Fn { params, .. } | TyKind::Closure { params, .. } = db.types.kind(ty).clone() {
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
        if let TyKind::Prim(prim) = *db.types.kind(ty)
            && let Some(rhs) = auto::prim_impl(name, prim)
        {
            return from_prim_row(db, rhs, args, ty);
        }
        if let Some((shape, elems)) = auto::shape_of(db, ty)
            && auto::shape_implements(name, shape)
        {
            let answers: Vec<Option<bool>> = elems.iter().map(|&e| truth(solve(db, trait_def, args, e))).collect();
            return from_truth(all(answers), builtin(Box::new([])));
        }
    }
    from_impl(db, trait_def, args, ty)
}

/// Whether `ty` satisfies the bound `goal`: it implements the trait with
/// exactly these arguments and fixed associated types. `None` when it
/// cannot be told yet. Meant for goals without inference variables; the
/// body checker unifies the arguments `solve` finds instead.
pub fn satisfies(db: &mut Db, goal: &TraitRef, ty: TyId) -> Option<bool> {
    let found = match solve(db, goal.def, &goal.args, ty) {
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
        match assoc_of(db, ty, &goal.args, item) {
            Some(have) if (have == want) || (have == TyId::ERROR) || (want == TyId::ERROR) => {}
            Some(_) => return Some(false),
            None => return None,
        }
    }
    Some(true)
}

/// The type the associated type `item` stands for in `ty`'s implementation
/// of `item`'s trait with arguments `args`, such as `int` for `Output` in
/// `?int`'s `Try`. `None` when it is not known: `ty` is a parameter whose
/// bounds do not fix it, does not implement the trait, or the
/// implementation is not chosen yet.
pub fn assoc_of(db: &mut Db, ty: TyId, args: &[Arg], item: DefId) -> Option<TyId> {
    let trait_def = db.def(item).parent?;
    match db.types.kind(ty).clone() {
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            return fixed_by(db, &bounds, trait_def, args, ty, item);
        }
        TyKind::Any(traits) => return fixed_by(db, &traits, trait_def, args, ty, item),
        // `Call` has one associated type, `Output`: the return type.
        TyKind::Fn { ret, .. } | TyKind::Closure { ret, .. } if db.core_name(trait_def) == Some("Call") => {
            return Some(ret);
        }
        TyKind::Var(..) | TyKind::Error | TyKind::Assoc { .. } | TyKind::Call { .. } => return None,
        _ => {}
    }
    let found = match solve(db, trait_def, args, ty) {
        Answer::Yes(found) => found,
        Answer::No | Answer::Unknown => return None,
    };
    let (impl_def, subst) = match found.source {
        Source::Impl { def, subst } => (def, subst),
        // A primitive's `Output` is the primitive itself; see `tables/auto.rs`.
        Source::Builtin if matches!(db.types.kind(ty), TyKind::Prim(_)) => return Some(ty),
        Source::Builtin | Source::Bound => return None,
    };
    let name = db.def(item).name?;
    if let Some(given) = items::child_named(db, impl_def, name, DefKind::Const) {
        let value = items::assoc_value(db, given);
        return Some(subst.ty(db, value));
    }
    // The impl relies on the trait's default, written in terms of the
    // trait's `Self` and parameters.
    let default = db.assoc_ty(item).ty?;
    let subst = trait_subst(trait_def, ty, &found.trait_args);
    Some(subst.ty(db, default))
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

/// Whether the bounds on `owner`'s generic parameters hold once `subst`
/// gives the parameters their values.
pub fn bounds_hold(db: &mut Db, owner: DefId, subst: &Subst) -> Option<bool> {
    let generics = db.generics(owner);
    let mut answers = Vec::new();
    for (index, param) in generics.params.iter().enumerate() {
        let Some(bounds) = param.bounds(db) else { continue };
        let param_ty = db.types.intern(TyKind::Param(GenericId { owner, index: index as u32 }));
        let ty = subst.ty(db, param_ty);
        for bound in &bounds {
            let bound = subst.trait_ref(db, bound);
            answers.push(satisfies(db, &bound, ty));
        }
    }
    all(answers)
}

// -------------------------------------------------------------------------
// Sources of an implementation

/// The answer from a list of bounds that `ty` is known to satisfy.
fn from_bounds(db: &mut Db, bounds: &[TraitRef], trait_def: DefId, args: &[Arg], ty: TyId) -> Answer {
    let mut matching: Vec<TraitRef> = elaborate(db, bounds, ty)
        .into_iter()
        .filter(|b| (b.def == trait_def) && all_fit(db, args, &b.args))
        .collect();
    match matching.len() {
        0 => Answer::No,
        1 => {
            let bound = matching.pop().expect("one bound matches");
            Answer::Yes(Found { source: Source::Bound, trait_args: bound.args })
        }
        _ => Answer::Unknown,
    }
}

/// The answer from a row of `tables/auto.rs` for the primitive `ty`.
fn from_prim_row(db: &Db, rhs: Rhs, args: &[Arg], ty: TyId) -> Answer {
    match rhs {
        Rhs::None => builtin(Box::new([])),
        Rhs::Same => {
            let same = Arg::Ty(ty);
            if all_fit(db, args, std::slice::from_ref(&same)) { builtin(Box::new([same])) } else { Answer::No }
        }
        Rhs::AnyInt => {
            let [Arg::Ty(amount)] = args else { return Answer::No };
            match db.types.kind(*amount) {
                TyKind::Prim(prim) if prim.is_int() => builtin(args.into()),
                TyKind::Var(_, VarKind::Int) => builtin(args.into()),
                TyKind::Var(_, VarKind::Any) | TyKind::Error => Answer::Unknown,
                _ => Answer::No,
            }
        }
    }
}

/// The answer from the impl table: the one impl for `ty`'s head whose
/// arguments fit `args`, if its own bounds hold for the parameters `ty`
/// gives it.
fn from_impl(db: &mut Db, trait_def: DefId, args: &[Arg], ty: TyId) -> Answer {
    let Some(head) = impls::head_of(db, ty) else { return Answer::No };
    let table = db.impl_table();
    let mut fitting: Vec<(DefId, Subst, Box<[Arg]>)> = Vec::new();
    for &impl_def in table.trait_impls(trait_def, head) {
        let Some(subst) = impls::match_head(db, impl_def, ty) else { continue };
        let header = db.impl_header(impl_def);
        let trait_ref = header
            .trait_ref
            .as_ref()
            .expect("the table holds only trait impls here");
        let impl_args: Box<[Arg]> = trait_ref.args.iter().map(|a| subst.arg(db, a)).collect();
        if all_fit(db, args, &impl_args) {
            fitting.push((impl_def, subst, impl_args));
        }
    }
    let (impl_def, subst, trait_args) = match fitting.len() {
        0 => return Answer::No,
        1 => fitting.pop().expect("one impl fits"),
        _ => return Answer::Unknown,
    };
    match bounds_hold(db, impl_def, &subst) {
        Some(true) => Answer::Yes(Found {
            source: Source::Impl { def: impl_def, subst },
            trait_args,
        }),
        Some(false) => Answer::No,
        None => Answer::Unknown,
    }
}

/// The associated type `item` as fixed by one of `bounds`, as the bound
/// `type(fn(int): bool)` fixes `Call`'s `Output` to `bool`.
fn fixed_by(
    db: &mut Db,
    bounds: &[TraitRef],
    trait_def: DefId,
    args: &[Arg],
    self_ty: TyId,
    item: DefId,
) -> Option<TyId> {
    elaborate(db, bounds, self_ty)
        .iter()
        .filter(|bound| (bound.def == trait_def) && all_fit(db, args, &bound.args))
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

// -------------------------------------------------------------------------
// Matching arguments

/// Whether every argument asked about could be the matching argument an
/// implementation gives. Only the outermost constructor is compared;
/// unification settles the rest.
fn all_fit(db: &Db, asked: &[Arg], given: &[Arg]) -> bool {
    (asked.len() == given.len()) && asked.iter().zip(given.iter()).all(|(a, g)| fits(db, a, g))
}

/// Whether the argument `asked` could be `given`: an unknown type fits
/// anything, an integer literal fits integer types, a float literal fits
/// float types, and other types fit when their constructors agree.
fn fits(db: &Db, asked: &Arg, given: &Arg) -> bool {
    let (Arg::Ty(asked), Arg::Ty(given)) = (asked, given) else {
        return asked == given;
    };
    let given_kind = db.types.kind(*given);
    if matches!(given_kind, TyKind::Error) {
        return true;
    }
    match db.types.kind(*asked) {
        TyKind::Var(_, VarKind::Any) | TyKind::Error => true,
        TyKind::Var(_, VarKind::Int) => matches!(given_kind, TyKind::Prim(p) if p.is_int()),
        TyKind::Var(_, VarKind::Float) => matches!(given_kind, TyKind::Prim(p) if p.is_float()),
        asked_kind => match (impls::head_of(db, *asked), impls::head_of(db, *given)) {
            (Some(a), Some(g)) => a == g,
            // Types with no constructor, such as arrays and function types,
            // fit when they are the same kind of type.
            (None, None) => mem::discriminant(asked_kind) == mem::discriminant(given_kind),
            _ => false,
        },
    }
}

/// Equal arguments, treating the error type as equal to anything.
fn same_arg(db: &Db, a: &Arg, b: &Arg) -> bool {
    match (a, b) {
        (Arg::Ty(a), Arg::Ty(b)) => (a == b) || db.types.contains_error(*a) || db.types.contains_error(*b),
        _ => a == b,
    }
}

// -------------------------------------------------------------------------
// Copy

/// Whether values of `ty` are copied when used: the `Copy` rule. A type is
/// `Copy` unless it has a `Move` impl or contains something that is not
/// `Copy`. References, raw pointers and function values are always
/// `Copy`, whatever they point at; `any` never is, since its type is
/// unknown. A closure is `Copy` when everything it captures is. A generic
/// parameter is `Copy` only when bounded by `Copy`.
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
        TyKind::Var(..) => None,
        TyKind::Any(_) => Some(false),
        TyKind::Optional(elem) | TyKind::Array(elem, _) | TyKind::Slice(elem) => copy_in(db, elem, stack),
        TyKind::Record { fields, .. } => {
            let answers: Vec<_> = fields.iter().map(|&(_, field)| copy_in(db, field, stack)).collect();
            all(answers)
        }
        TyKind::Closure { captures, .. } => {
            let answers: Vec<_> = captures.iter().map(|&capture| copy_in(db, capture, stack)).collect();
            all(answers)
        }
        TyKind::Param(param) => {
            let bounds = items::param_bounds(db, param);
            let copy_trait = db.core_item("Copy").expect("core declares Copy");
            Some(elaborate(db, &bounds, ty).iter().any(|b| b.def == copy_trait))
        }
        TyKind::Assoc { of, args, item } => match assoc_of(db, of, &args, item) {
            Some(found) => copy_in(db, found, stack),
            // Nothing says an unresolved associated type can be copied.
            None => Some(false),
        },
        // Nor a type function not run yet.
        TyKind::Call { .. } => Some(false),
        TyKind::Named { def, args } => {
            if stack.contains(&def) {
                return Some(true);
            }
            let move_trait = db.core_item("Move").expect("core declares Move");
            if !db.impl_table().trait_impls(move_trait, Head::Named(def)).is_empty() {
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

/// The answer for an implementation by the compiler with these arguments.
fn builtin(trait_args: Box<[Arg]>) -> Answer {
    Answer::Yes(Found { source: Source::Builtin, trait_args })
}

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
