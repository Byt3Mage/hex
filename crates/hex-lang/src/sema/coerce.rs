//! Coercions: the implicit conversions a value undergoes when the place it
//! goes to expects a different type. They happen only where that expected
//! type is known: a `let` with a type, an assignment, a call argument, a
//! returned value or a block's last value, a field in a struct or union
//! literal, an array element, a `break` value, and the branches of `if`
//! and `match`. At most one coercion applies at each place.
//!
//! The coercions:
//!
//! - `never` to any type.
//! - A closure that captures nothing to the function type of the same
//!   signature.
//! - `T` to `?T`, one level deep.
//! - `&mut T` to `&T`.
//! - Behind a reference, shared or not, the pointee may change:
//!   `[T; N]` to `[T]`, any type to `any(Traits)` when it implements every
//!   trait, and `any(Traits)` to `any(Others)` when each of `Others` is one
//!   of `Traits` or a supertrait of one (an upcast). `&mut [T; N]` to
//!   `&[T]` changes both at once and still counts as one coercion.
//! - `&T` to `&T::Target` when `T` implements `Deref`, and `&mut T` to
//!   `&mut T::Target` when it implements `DerefMut`, as `&List(T)` becomes
//!   `&[T]`: a call of `deref` or `deref_mut`, which the checker writes
//!   (`Checker::deref_call`). Tried only when the pointees do not unify.
//!
//! - A type value to a constraint `type(Bounds)`, which the body checker
//!   applies itself (`Checker::type_to_constraint`): a type written
//!   directly must satisfy the bounds, and a computed one is checked once
//!   computed.
//!
//! Anything else must be the same type, so the types are unified.
//! Numbers never convert implicitly; that is what `as` is for.

use super::{
    infer::{Infer, Mismatch},
    traits::{self, Answer},
    ty::{Arg, List, Prim, TraitRef, TraitRefId, TyId, TyKind, VarKind},
};
use crate::db::Db;

/// A coercion that changes the value's type, for MIR lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coercion {
    /// From `never`: the value is never produced, so nothing happens.
    Never,
    /// `T` to `?T`: the value is wrapped as present.
    WrapOptional,
    /// A closure with no captures to a function value.
    ClosureToFn,
    /// A reference that becomes shared, has its pointee converted, or both.
    Ref { to_shared: bool, pointee: Pointee },
    /// A type value of `type(Xs)` used as one of `type(Ys)`: the same type,
    /// held the same way. The checker writes it where a type value meets a
    /// constraint or is compared with one of other bounds; whether the type
    /// satisfies the constraint is checked there (spec 7.6.10).
    Bounds,
}

/// What happens to the pointee of a coerced reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pointee {
    /// The pointee keeps its type.
    Same,
    /// `[T; N]` to `[T]`: the length becomes part of the reference.
    ArrayToSlice,
    /// `T` to `T::Target`, through `Deref::deref` or `DerefMut::deref_mut`:
    /// never left in a `Coerce` node, since the checker writes the call.
    Deref,
    /// A known type to `any(Traits)`: the reference gains a vtable per
    /// trait.
    ToAny,
    /// `any(Traits)` to `any(Others)`: each of the target's vtables is one
    /// of the source's, or reached through their supertraits
    /// (`mir::vtable`).
    Upcast,
}

/// A trait the value's type must implement that could not be decided yet,
/// because inference has not finished; the checker decides it later.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    pub bound: TraitRef,
    pub ty: TyId,
}

/// The outcome of coercing one value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Coerced {
    /// `None` when the types were simply unified.
    pub coercion: Option<Coercion>,
    pub pending: Vec<Pending>,
}

/// Converts a value of type `from` to the expected type `to`, applying a
/// coercion if one fits and unifying otherwise.
pub fn coerce(db: &mut Db, infer: &mut Infer, from: TyId, to: TyId) -> Result<Coerced, Mismatch> {
    let from = infer.shallow(&db.types, from);
    let to = infer.shallow(&db.types, to);
    let mut out = Coerced::default();
    match (db.types.kind(from), db.types.kind(to)) {
        (TyKind::Prim(Prim::Never), _) => out.coercion = Some(Coercion::Never),
        (TyKind::Closure { params, ret, captures, .. }, TyKind::Fn { params: fn_params, ret: fn_ret })
            if captures.is_empty() && (params.len() == fn_params.len()) =>
        {
            for i in 0..params.len() {
                let (p, q) = (db.types.at(params, i), db.types.at(fn_params, i));
                infer.unify(&mut db.types, p, q)?;
            }
            infer.unify(&mut db.types, ret, fn_ret)?;
            out.coercion = Some(Coercion::ClosureToFn);
        }
        (TyKind::Ref { mutable: from_mut, to: a }, TyKind::Ref { mutable: to_mut, to: b }) => {
            // A shared reference never becomes a unique one.
            if to_mut && !from_mut {
                return Err(Mismatch);
            }
            let pointee = coerce_pointee(db, infer, a, b, to_mut, &mut out.pending)?;
            let to_shared = from_mut && !to_mut;
            if to_shared || (pointee != Pointee::Same) {
                out.coercion = Some(Coercion::Ref { to_shared, pointee });
            }
        }
        (_, TyKind::Optional(inner)) if needs_wrapping(db, infer, from, to) => {
            infer.unify(&mut db.types, from, inner)?;
            out.coercion = Some(Coercion::WrapOptional);
        }
        _ => infer.unify(&mut db.types, from, to)?,
    }
    Ok(out)
}

/// Whether a value of type `from` must be wrapped to become the optional
/// `to`: it has fewer `?` layers than `to`, as `int` has fewer than `?int`
/// and `?int` fewer than `??int`. When `from`'s layers are not all known,
/// as with an unknown type, which may itself be an optional, it is unified
/// instead.
fn needs_wrapping(db: &Db, infer: &Infer, from: TyId, to: TyId) -> bool {
    match optional_layers(db, infer, from) {
        (layers, true) => layers < optional_layers(db, infer, to).0,
        (_, false) => false,
    }
}

/// How many `?` layers `ty` starts with, and whether what is under them is
/// known not to be another optional.
fn optional_layers(db: &Db, infer: &Infer, mut ty: TyId) -> (usize, bool) {
    let mut layers = 0;
    loop {
        ty = infer.shallow(&db.types, ty);
        match db.types.kind(ty) {
            TyKind::Optional(inner) => {
                layers += 1;
                ty = inner;
            }
            TyKind::Var(_, VarKind::Any) | TyKind::Error(_) => return (layers, false),
            // Everything else is known not to be an optional. That includes
            // a generic parameter, which is opaque inside its body: `T` is
            // wrapped into `?T` even though `T` may later be an optional.
            _ => return (layers, true),
        }
    }
}

/// Converts the pointee `a` of a reference to the pointee `b`. `to_mut` is
/// whether the target reference is `&mut`.
fn coerce_pointee(
    db: &mut Db,
    infer: &mut Infer,
    a: TyId,
    b: TyId,
    to_mut: bool,
    pending: &mut Vec<Pending>,
) -> Result<Pointee, Mismatch> {
    let a = infer.shallow(&db.types, a);
    let b = infer.shallow(&db.types, b);
    let pointee = match (db.types.kind(a), db.types.kind(b)) {
        (TyKind::Array(elem, _), TyKind::Slice(slice_elem)) => {
            infer.unify(&mut db.types, elem, slice_elem)?;
            Pointee::ArrayToSlice
        }
        (TyKind::Any(traits), TyKind::Any(wanted)) if !same_traits(db, traits, wanted) => {
            upcast(db, infer, traits, wanted, a)?;
            Pointee::Upcast
        }
        (from_kind, TyKind::Any(wanted)) if is_known(from_kind) => {
            for i in 0..wanted.len() {
                let bound = db.types.trait_ref(db.types.at(wanted, i));
                implement(db, infer, bound, a, pending)?;
            }
            Pointee::ToAny
        }
        _ => {
            let snapshot = infer.snapshot();
            if infer.unify(&mut db.types, a, b).is_ok() {
                return Ok(Pointee::Same);
            }
            infer.rollback(snapshot);
            let target = deref_target(db, infer, a, to_mut).ok_or(Mismatch)?;
            let snapshot = infer.snapshot();
            if infer.unify(&mut db.types, target, b).is_err() {
                infer.rollback(snapshot);
                return Err(Mismatch);
            }
            Pointee::Deref
        }
    };
    Ok(pointee)
}

/// `ty::Target`, when `ty` implements `Deref`, and `DerefMut` too when
/// `mutable`; `None` when it does not, or that is not known yet.
pub fn deref_target(db: &mut Db, infer: &mut Infer, ty: TyId, mutable: bool) -> Option<TyId> {
    let ty = infer.resolve(&mut db.types, ty);
    let deref = db.lang.deref.def;
    if !matches!(traits::solve(db, deref, List::EMPTY, ty), Answer::Yes(_)) {
        return None;
    }
    if mutable {
        let deref_mut = db.lang.deref_mut.def;
        if !matches!(traits::solve(db, deref_mut, List::EMPTY, ty), Answer::Yes(_)) {
            return None;
        }
    }
    traits::assoc_of(db, ty, List::EMPTY, db.lang.deref.output)
}

/// Whether two trait lists name the same traits in the same order, so the
/// two `any` types are unified rather than converted.
fn same_traits(db: &Db, a: List<TraitRefId>, b: List<TraitRefId>) -> bool {
    (a.len() == b.len())
        && db
            .types
            .trait_refs(a)
            .zip(db.types.trait_refs(b))
            .all(|(x, y)| x.def == y.def)
}

/// Checks that `any(traits)`, the pointee `object`, can become
/// `any(wanted)`: each wanted trait is one of `traits` or a supertrait of
/// one. A wanted trait whose arguments are not known yet is unified with
/// the only trait of the same name there.
fn upcast(
    db: &mut Db,
    infer: &mut Infer,
    traits: List<TraitRefId>,
    wanted: List<TraitRefId>,
    object: TyId,
) -> Result<(), Mismatch> {
    let have = traits::elaborate(db, traits, object);
    for i in 0..wanted.len() {
        let want = db.types.trait_ref(db.types.at(wanted, i));
        if have.contains(&want) {
            continue;
        }
        let mut named = have.iter().filter(|h| h.def == want.def);
        let (Some(&only), None) = (named.next(), named.next()) else { return Err(Mismatch) };
        let (only, want) = (db.types.intern_trait_ref(only), db.types.intern_trait_ref(want));
        let (only, want) = (db.types.intern_list(&[only]), db.types.intern_list(&[want]));
        let found = db.types.intern(TyKind::Any(only));
        let asked = db.types.intern(TyKind::Any(want));
        infer.unify(&mut db.types, found, asked)?;
    }
    Ok(())
}

/// Whether a pointee's type is known well enough to build a vtable for it:
/// not an unknown type, and not already an `any`.
fn is_known(kind: TyKind) -> bool {
    !matches!(kind, TyKind::Var(_, VarKind::Any) | TyKind::Any(_) | TyKind::Error(_))
}

/// Requires `ty` to implement `bound`, unifying the trait's arguments with
/// the ones the implementation gives. An answer that must wait for
/// inference goes on `pending`.
fn implement(
    db: &mut Db,
    infer: &mut Infer,
    bound: TraitRef,
    ty: TyId,
    pending: &mut Vec<Pending>,
) -> Result<(), Mismatch> {
    // The solver does not see the inference tables, so it is shown the
    // types with every variable bound so far replaced.
    let ty = infer.resolve(&mut db.types, ty);
    let mark = db.types.begin();
    for i in 0..bound.args.len() {
        let arg = match db.types.at(bound.args, i) {
            Arg::Ty(t) => Arg::Ty(infer.resolve(&mut db.types, t)),
            Arg::Value(v) => Arg::Value(infer.resolve_value(&mut db.types, v)),
        };
        db.types.push(arg);
    }
    let args = db.types.finish(mark);
    match traits::solve(db, bound.def, args, ty) {
        Answer::Yes(found) => {
            for i in 0..args.len() {
                let (want, have) = (db.types.at(args, i), db.types.at(found.trait_args, i));
                match (want, have) {
                    (Arg::Ty(want), Arg::Ty(have)) => infer.unify(&mut db.types, want, have)?,
                    (Arg::Value(want), Arg::Value(have)) => infer.unify_values(&mut db.types, want, have)?,
                    _ => return Err(Mismatch),
                }
            }
            Ok(())
        }
        Answer::No => Err(Mismatch),
        Answer::Unknown => {
            pending.push(Pending { bound, ty });
            Ok(())
        }
    }
}
