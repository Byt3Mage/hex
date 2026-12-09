//! Trait solving: whether a type implements a trait, and what an
//! associated type stands for.
//!
//! A type implements a trait in one of four ways, tried in this order:
//!
//! 1. A bound: a generic parameter implements the traits in its bounds and
//!    their supertraits, and `any(A, B)` implements `A`, `B` and their
//!    supertraits when each can be used whole through a vtable
//!    (`objects`).
//! 2. The `Copy` rule: a type is `Copy` when it is not `Move` and contains
//!    nothing `Move`; `Move` is the opposite.
//! 3. The compiler: function types and closures implement `Call`, and the
//!    primitives and built-in compound types implement the traits in
//!    `tables/auto.rs`.
//! 4. An impl from the impl table, whose own bounds must hold.
//!
//! Before these, every type implements `From` from itself (`identity_from`),
//! so a conversion into the same type always exists; a written `From` impl
//! that could be one is refused (`impls`).
//!
//! A trait with parameters may be implemented several times for one type,
//! as `Mul(f32)` and `Mul(Vec2)` for `Vec2`. The question then includes the
//! trait's arguments as far as they are known, and the implementations
//! whose arguments do not fit are dropped. Exactly one must be left; if
//! several are, the arguments are not known well enough yet.
//!
//! Inference variables make some answers unknown until more is learned;
//! `Answer::Unknown` says so, and the body checker asks again later.

use crate::fx::HashSet;

use super::{
    impls::{self, Head},
    items,
    matching::{Fit, Match},
    objects,
    subst::Subst,
    tables::auto::{self, Rhs},
    ty::{Arg, Field, GenericId, List, TraitRef, TraitRefId, TyId, TyKind, Types, VarKind},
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
    pub trait_args: List<Arg>,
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
pub fn solve(db: &mut Db, trait_def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    crate::stack::deep(|| {
        if (trait_def == db.lang.from.def)
            && !matches!(db.types.kind(ty), TyKind::Var(..) | TyKind::Error(_))
            && let Some(answer) = identity_from(db, trait_def, args, ty)
        {
            return answer;
        }
        solve_ways(db, trait_def, args, ty)
    })
}

/// The built-in identity `From`: every type is `From` itself, and its
/// `from` gives the value back (spec 6.5.9). `None` when the argument
/// cannot be `ty`, so the four ways answer as for any trait. When it is
/// `ty`, the identity is the answer. When it may yet turn out to be `ty`,
/// the identity is the answer only if no other way fits: with another one
/// fitting too, which of them the argument names is not known yet.
fn identity_from(db: &mut Db, trait_def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    let [Arg::Ty(arg)] = *db.types.list(args) else { return None };
    let identity = |db: &mut Db| builtin(db.types.intern_list(&[Arg::Ty(ty)]));
    match Match::new(&db.types).ty(arg, ty) {
        Fit::No => None,
        Fit::Yes => Some(identity(db)),
        Fit::Maybe => Some(match solve_ways(db, trait_def, args, ty) {
            Answer::No => identity(db),
            Answer::Yes(_) | Answer::Unknown => Answer::Unknown,
        }),
    }
}

/// `solve` by the four ways, without the identity `From`.
fn solve_ways(db: &mut Db, trait_def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    {
        let name = db.core_name(trait_def).map(str::to_string);
        match db.types.kind(ty) {
            TyKind::Var(..) | TyKind::Error(_) => return Answer::Unknown,
            TyKind::Param(param) => {
                let bounds = items::param_bounds(db, param);
                return from_bounds(db, bounds, trait_def, args, ty);
            }
            TyKind::Any(traits) => {
                return match from_bounds(db, traits, trait_def, args, ty) {
                    Answer::Yes(found) => {
                        let wanted = TraitRef {
                            def: trait_def,
                            args: found.trait_args,
                            assoc: List::EMPTY,
                        };
                        match objects::gap(db, traits, wanted, ty) {
                            None => Answer::Yes(found),
                            Some(_) => Answer::No,
                        }
                    }
                    answer => answer,
                };
            }
            TyKind::Assoc { of, args: of_args, item } => {
                return match assoc_of(db, of, of_args, item) {
                    Some(found) => solve(db, trait_def, args, found),
                    // An associated type of a parameter is known by the bound
                    // its trait declares for it, as `const Hasher: type(Hasher)`.
                    None => {
                        let bounds = items::assoc_bounds(db, item, of, of_args);
                        from_bounds(db, bounds, trait_def, args, ty)
                    }
                };
            }
            // A type function or computed constant not run yet: its result is
            // known only by its declared bound.
            TyKind::Call { def, args: call_args } => {
                let bounds = items::call_bounds(db, def, call_args);
                return from_bounds(db, bounds, trait_def, args, ty);
            }
            _ => {}
        }
        match name.as_deref() {
            Some("Copy") => return from_truth(copy(db, ty), builtin(List::EMPTY)),
            Some("Move") => return from_truth(copy(db, ty).map(|c| !c), builtin(List::EMPTY)),
            Some("Call") => {
                if let TyKind::Fn { params, .. } | TyKind::Closure { params, .. } = db.types.kind(ty) {
                    let args = call_args(&mut db.types, params);
                    return builtin(db.types.intern_list(&[Arg::Ty(args)]));
                }
            }
            _ => {}
        }
        if let Some(name) = &name {
            if let TyKind::Prim(prim) = db.types.kind(ty)
                && let Some(rhs) = auto::prim_impl(name, prim)
            {
                return from_prim_row(db, rhs, args, ty);
            }
            if let Some((shape, elems)) = auto::shape_of(db, ty)
                && auto::shape_implements(name, shape)
            {
                let answers: Vec<Option<bool>> = elems.iter().map(|&e| truth(solve(db, trait_def, args, e))).collect();
                return from_truth(all(answers), builtin(List::EMPTY));
            }
        }
        from_impl(db, trait_def, args, ty)
    }
}

/// Whether `ty` satisfies the bound `goal`: it implements the trait with
/// exactly these arguments and fixed associated types. `None` when it
/// cannot be told yet. Meant for goals without inference variables; the
/// body checker unifies the arguments `solve` finds instead.
pub fn satisfies(db: &mut Db, goal: TraitRef, ty: TyId) -> Option<bool> {
    let found = match solve(db, goal.def, goal.args, ty) {
        Answer::Yes(found) => found,
        Answer::No => return Some(false),
        Answer::Unknown => return None,
    };
    // An argument still being inferred, or an associated type of one, as
    // `RangeIter({integer})::Item`, may yet turn out the same.
    match Match::new(&db.types).args(found.trait_args, goal.args) {
        Fit::Yes => {}
        Fit::Maybe => return None,
        Fit::No => return Some(false),
    }
    for i in 0..goal.assoc.len() {
        let (item, want) = db.types.at(goal.assoc, i);
        match assoc_of(db, ty, goal.args, item) {
            Some(have) if (have == want) || db.types.is_error(have) || db.types.is_error(want) => {}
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
pub fn assoc_of(db: &mut Db, ty: TyId, args: List<Arg>, item: DefId) -> Option<TyId> {
    crate::stack::deep(|| {
        let trait_def = db.def(item).parent?;
        // A `where` fact of the function being checked fixes it there.
        if matches!(db.types.kind(ty), TyKind::Param(_) | TyKind::Assoc { .. })
            && let Some(to) = items::fact(db, ty, args, item)
        {
            return Some(to);
        }
        match db.types.kind(ty) {
            TyKind::Param(param) => {
                let bounds = items::param_bounds(db, param);
                return fixed_by(db, bounds, trait_def, args, ty, item);
            }
            TyKind::Any(traits) => return fixed_by(db, traits, trait_def, args, ty, item),
            TyKind::Call { def, args: call_args } => {
                let bounds = items::call_bounds(db, def, call_args);
                return fixed_by(db, bounds, trait_def, args, ty, item);
            }
            // `Call` has one associated type, `Output`: the return type.
            TyKind::Fn { ret, .. } | TyKind::Closure { ret, .. } if db.core_name(trait_def) == Some("Call") => {
                return Some(ret);
            }
            TyKind::Assoc { of: inner, args: inner_args, item: inner_item } => {
                if let Some(found) = assoc_of(db, inner, inner_args, inner_item) {
                    return assoc_of(db, found, args, item);
                }
                let bounds = items::assoc_bounds(db, inner_item, inner, inner_args);
                return fixed_by(db, bounds, trait_def, args, ty, item);
            }
            TyKind::Var(..) | TyKind::Error(_) => return None,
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
        let subst = trait_subst(&db.types, trait_def, ty, found.trait_args);
        Some(subst.ty(db, default))
    })
}

/// `bounds` and every supertrait they imply for `self_ty`: `T: type(Ord)`
/// also gives `T: type(Eq)`. Each trait reference's supertraits are added
/// once, so supertraits that name each other do not loop.
pub fn elaborate(db: &mut Db, bounds: List<TraitRefId>, self_ty: TyId) -> Vec<TraitRef> {
    let mut out: Vec<TraitRef> = Vec::new();
    // Each reference is expanded once: `X(int)` and `X(bool)` each give
    // their own supertraits.
    let mut expanded: HashSet<TraitRef> = HashSet::default();
    let mut pending: Vec<TraitRef> = db.types.trait_refs(bounds).collect();
    pending.reverse();
    while let Some(bound) = pending.pop() {
        if expanded.insert(bound) {
            let supers = db.trait_def(bound.def).supers.clone();
            let subst = trait_subst(&db.types, bound.def, self_ty, bound.args);
            for &sup in supers.iter().rev() {
                pending.push(subst.trait_ref(db, sup));
            }
        }
        if !out.contains(&bound) {
            out.push(bound);
        }
    }
    out
}

/// Whether the bounds on `owner`'s generic parameters, and the facts its
/// `where` states (spec 7.4), hold once `subst` gives the parameters their
/// values.
pub fn bounds_hold(db: &mut Db, owner: DefId, subst: &Subst) -> Option<bool> {
    let generics = db.generics(owner);
    let mut answers = Vec::new();
    for &fact in &generics.facts {
        match fact {
            // Given the item's own parameters, as inside it, its facts hold.
            items::Fact::Bound { assoc, .. } | items::Fact::Equal { assoc, .. } if subst.ty(db, assoc) == assoc => {}
            items::Fact::Bound { assoc, bounds } => {
                let ty = subst.ty(db, assoc);
                for i in 0..bounds.len() {
                    let bound = db.types.trait_ref(db.types.at(bounds, i));
                    let bound = subst.trait_ref(db, bound);
                    answers.push(satisfies(db, bound, ty));
                }
            }
            // Equal once both sides are known; unknown while either still
            // depends on parameters.
            items::Fact::Equal { assoc, to, .. } => {
                let (a, b) = (subst.ty(db, assoc), subst.ty(db, to));
                answers.push(
                    match (a == b, db.types.mentions_params(a) || db.types.mentions_params(b)) {
                        (true, _) => Some(true),
                        (false, true) => None,
                        (false, false) => Some(false),
                    },
                );
            }
        }
    }
    for (index, param) in generics.params.iter().enumerate() {
        let Some(bounds) = param.bounds(db) else { continue };
        let param_ty = db.types.intern(TyKind::Param(GenericId { owner, index: index as u32 }));
        let ty = subst.ty(db, param_ty);
        for i in 0..bounds.len() {
            let bound = db.types.trait_ref(db.types.at(bounds, i));
            let bound = subst.trait_ref(db, bound);
            answers.push(satisfies(db, bound, ty));
        }
    }
    all(answers)
}

// -------------------------------------------------------------------------
// Sources of an implementation

/// The answer from a list of bounds that `ty` is known to satisfy.
/// Whether the `any(..)` type `ty`, of the traits `listed`, lists
/// `trait_def` or requires it through them, whether or not every method
/// of it is dynamic: what a call through its vtable needs.
pub fn listed(db: &mut Db, listed: List<TraitRefId>, trait_def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    from_bounds(db, listed, trait_def, args, ty)
}

fn from_bounds(db: &mut Db, bounds: List<TraitRefId>, trait_def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    let matching: Vec<TraitRef> = elaborate(db, bounds, ty)
        .into_iter()
        .filter(|b| (b.def == trait_def) && Match::new(&db.types).args(args, b.args).possible())
        .collect();
    match matching.as_slice() {
        [] => Answer::No,
        [bound] => Answer::Yes(Found { source: Source::Bound, trait_args: bound.args }),
        _ => Answer::Unknown,
    }
}

/// The answer from a row of `tables/auto.rs` for the primitive `ty`.
fn from_prim_row(db: &mut Db, rhs: Rhs, args: List<Arg>, ty: TyId) -> Answer {
    match rhs {
        Rhs::None => builtin(List::EMPTY),
        Rhs::Same => {
            let same = db.types.intern_list(&[Arg::Ty(ty)]);
            match Match::new(&db.types).args(args, same).possible() {
                true => builtin(same),
                false => Answer::No,
            }
        }
        Rhs::AnyInt => {
            let &[Arg::Ty(amount)] = db.types.list(args) else { return Answer::No };
            match db.types.kind(amount) {
                TyKind::Prim(prim) if prim.is_int() => builtin(args),
                TyKind::Var(_, VarKind::Int) => builtin(args),
                TyKind::Var(_, VarKind::Any) | TyKind::Error(_) => Answer::Unknown,
                _ => Answer::No,
            }
        }
    }
}

/// The answer from the impl table: the one impl for `ty`'s head whose
/// arguments fit `args`, if its own bounds hold for the parameters `ty`
/// gives it.
fn from_impl(db: &mut Db, trait_def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    let mut fitting = fitting_impls(db, trait_def, args, ty);
    if fitting.len() > 1 {
        return Answer::Unknown;
    }
    let Some((impl_def, subst, trait_args)) = fitting.pop() else { return Answer::No };
    if !binds_every_param(db, impl_def, &subst) {
        return Answer::Unknown;
    }
    match bounds_hold(db, impl_def, &subst) {
        Some(true) => Answer::Yes(Found {
            source: Source::Impl { def: impl_def, subst },
            trait_args,
        }),
        Some(false) => Answer::No,
        None => Answer::Unknown,
    }
}

/// The impls for `ty`'s head whose arguments fit `args`, before their
/// bounds are checked: each with its parameters' values for `ty` and its
/// trait arguments. An impl parameter that is a whole trait argument, as
/// `T` is in `impl<T> Mul(T) for V`, takes the argument asked for in its
/// place once that argument is known; one still being inferred leaves the
/// parameter unbound, and the impl fits it either way.
fn fitting_impls(db: &mut Db, trait_def: DefId, args: List<Arg>, ty: TyId) -> Vec<(DefId, Subst, List<Arg>)> {
    let Some(head) = impls::head_of(&mut db.types, ty) else { return Vec::new() };
    let table = db.impl_table();
    let mut fitting = Vec::new();
    for &impl_def in table.trait_impls(trait_def, head) {
        let Some(subst) = impls::match_head(db, impl_def, ty) else { continue };
        let header = db.impl_header(impl_def);
        // The table files only trait impls under a trait.
        let Some(trait_ref) = header.trait_ref else { continue };
        // The impl's trait arguments with its head's parameters filled in:
        // what is left of the impl's parameters are whole arguments.
        let headed = subst_args(db, &subst, trait_ref.args);
        let mut matched = Match::binding(&db.types, impl_def, false, subst);
        if !matched.args(headed, args).possible() {
            continue;
        }
        let subst = matched.subst;
        let impl_args = subst_args(db, &subst, headed);
        fitting.push((impl_def, subst, impl_args));
    }
    fitting
}

/// `args` with `subst` applied to each.
fn subst_args(db: &mut Db, subst: &Subst, args: List<Arg>) -> List<Arg> {
    let mark = db.types.begin();
    for i in 0..args.len() {
        let arg = db.types.at(args, i);
        let arg = subst.arg(db, arg);
        db.types.push(arg);
    }
    db.types.finish(mark)
}

/// Whether `subst` gives every parameter of `impl_def` its value, which it
/// does not while a trait argument that one stands for is being inferred.
fn binds_every_param(db: &mut Db, impl_def: DefId, subst: &Subst) -> bool {
    let count = db.generics(impl_def).params.len();
    (0..count).all(|index| subst.get(GenericId { owner: impl_def, index: index as u32 }).is_some())
}

/// The associated type `item` in the one impl that fits `ty` and `args`,
/// while whether its bounds hold is not known yet: the impl fixes the type
/// either way. `Range(T)`'s `IntoIter` is `RangeIter(T)` before an integer
/// literal's type, and so `T: Step`, is settled.
pub fn assoc_of_sole_impl(db: &mut Db, ty: TyId, args: List<Arg>, item: DefId) -> Option<TyId> {
    let trait_def = db.def(item).parent?;
    let [(impl_def, subst, _)] = fitting_impls(db, trait_def, args, ty).try_into().ok()?;
    if !binds_every_param(db, impl_def, &subst) {
        return None;
    }
    let name = db.def(item).name?;
    let given = items::child_named(db, impl_def, name, DefKind::Const)?;
    let value = items::assoc_value(db, given);
    Some(subst.ty(db, value))
}

/// The associated type `item` as fixed by one of `bounds`, as the bound
/// `type(fn(int): bool)` fixes `Call`'s `Output` to `bool`.
fn fixed_by(
    db: &mut Db,
    bounds: List<TraitRefId>,
    trait_def: DefId,
    args: List<Arg>,
    self_ty: TyId,
    item: DefId,
) -> Option<TyId> {
    elaborate(db, bounds, self_ty)
        .iter()
        .filter(|bound| (bound.def == trait_def) && Match::new(&db.types).args(args, bound.args).possible())
        .flat_map(|bound| db.types.list(bound.assoc).iter())
        .find(|(fixed, _)| *fixed == item)
        .map(|&(_, ty)| ty)
}

/// The traits of an `any(..)` in their one order: sorted by the trait's
/// full path, so `any(B, A)` and `any(A, B)` are the same type in every
/// module, each listed once. References to one trait with different
/// arguments keep the order they are written in.
pub fn object_traits(db: &mut Db, traits: Vec<TraitRef>) -> List<TraitRefId> {
    let mut keyed: Vec<(String, TraitRef)> = traits
        .into_iter()
        .map(|t| {
            let mut key = String::new();
            // Writing to a `String` cannot fail.
            let _ = super::display::write_path(db, t.def, &mut key);
            (key, t)
        })
        .collect();
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out: Vec<TraitRefId> = Vec::with_capacity(keyed.len());
    for (_, t) in keyed {
        let id = db.types.intern_trait_ref(t);
        if !out.contains(&id) {
            out.push(id);
        }
    }
    db.types.intern_list(&out)
}

/// The direct supertraits of `trait_ref`, in declaration order, with
/// `Self` as `self_ty`.
pub fn supertraits(db: &mut Db, trait_ref: TraitRef, self_ty: TyId) -> Vec<TraitRef> {
    let supers = db.trait_def(trait_ref.def).supers.clone();
    let subst = trait_subst(&db.types, trait_ref.def, self_ty, trait_ref.args);
    supers.iter().map(|&sup| subst.trait_ref(db, sup)).collect()
}

/// The substitution that gives a trait's `Self` and parameters their
/// values for one implementation.
fn trait_subst(types: &Types, trait_def: DefId, self_ty: TyId, args: List<Arg>) -> Subst {
    let mut subst = Subst::new();
    subst.insert(GenericId { owner: trait_def, index: GenericId::SELF }, Arg::Ty(self_ty));
    for (index, &arg) in types.list(args).iter().enumerate() {
        subst.insert(GenericId { owner: trait_def, index: index as u32 }, arg);
    }
    subst
}

/// The argument tuple `struct { A, B }` of a function or closure type with
/// parameters `params`, as `Call` takes it.
fn call_args(types: &mut Types, params: List<TyId>) -> TyId {
    let mark = types.begin();
    for i in 0..params.len() {
        let param = types.at(params, i);
        types.push((Field::Index(i as u32), param));
    }
    let fields = types.finish(mark);
    types.intern(TyKind::Record { union: false, fields })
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
/// Answers with an empty `stack` assume nothing, so those for types with
/// no inference variables are kept on `db`; a nested type is then answered
/// once however many types hold it.
fn copy_in(db: &mut Db, ty: TyId, stack: &mut Vec<DefId>) -> Option<bool> {
    if let Some(&known) = db.copies.get(&ty) {
        return Some(known);
    }
    let answer = crate::stack::deep(|| copy_parts(db, ty, stack))?;
    if stack.is_empty() && !db.types.has_vars(ty) {
        db.copies.insert(ty, answer);
    }
    Some(answer)
}

/// `copy_in`, one level of the type at a time.
fn copy_parts(db: &mut Db, ty: TyId, stack: &mut Vec<DefId>) -> Option<bool> {
    {
        match db.types.kind(ty) {
            TyKind::Prim(_)
            | TyKind::Ref { .. }
            | TyKind::Raw(_)
            | TyKind::Fn { .. }
            | TyKind::Enum { .. }
            | TyKind::Type(_)
            | TyKind::Error(_) => Some(true),
            TyKind::Var(..) => None,
            TyKind::Any(_) => Some(false),
            TyKind::Optional(elem) | TyKind::Array(elem, _) | TyKind::Slice(elem) => copy_in(db, elem, stack),
            TyKind::Record { fields, .. } => {
                let answers: Vec<_> = (0..fields.len())
                    .map(|i| {
                        let (_, field) = db.types.at(fields, i);
                        copy_in(db, field, stack)
                    })
                    .collect();
                all(answers)
            }
            TyKind::Closure { captures, .. } => {
                let answers: Vec<_> = (0..captures.len())
                    .map(|i| {
                        let capture = db.types.at(captures, i);
                        copy_in(db, capture, stack)
                    })
                    .collect();
                all(answers)
            }
            TyKind::Param(param) => {
                let bounds = items::param_bounds(db, param);
                let copy_trait = db.lang.copy;
                Some(elaborate(db, bounds, ty).iter().any(|b| b.def == copy_trait))
            }
            TyKind::Assoc { of, args, item } => match assoc_of(db, of, args, item) {
                Some(found) => copy_in(db, found, stack),
                // An unresolved associated type is `Copy` when the bound its
                // trait declares for it says so.
                None => {
                    let bounds = items::assoc_bounds(db, item, of, args);
                    let copy_trait = db.lang.copy;
                    Some(elaborate(db, bounds, ty).iter().any(|b| b.def == copy_trait))
                }
            },
            // A type function or computed constant not run yet is `Copy` when
            // its declared bound says so.
            TyKind::Call { def, args } => {
                let bounds = items::call_bounds(db, def, args);
                let copy_trait = db.lang.copy;
                Some(elaborate(db, bounds, ty).iter().any(|b| b.def == copy_trait))
            }
            TyKind::Named { def, args } => {
                if stack.contains(&def) {
                    return Some(true);
                }
                let move_trait = db.lang.move_;
                if !db.impl_table().trait_impls(move_trait, Head::Named(def)).is_empty() {
                    return Some(false);
                }
                // A resource is never `Copy`, whatever its fields (spec 12.3).
                if db.adt(def).attrs.resource {
                    return Some(false);
                }
                let fields = match &db.adt(def).kind {
                    items::AdtKind::Struct(fields) | items::AdtKind::Union(fields) => fields.clone(),
                    items::AdtKind::Enum { .. } => return Some(true),
                };
                let mut subst = Subst::new();
                for (index, &arg) in db.types.list(args).iter().enumerate() {
                    subst.insert(GenericId { owner: def, index: index as u32 }, arg);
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
}

// -------------------------------------------------------------------------
// Combining answers

/// The answer for an implementation by the compiler with these arguments.
fn builtin(trait_args: List<Arg>) -> Answer {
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
