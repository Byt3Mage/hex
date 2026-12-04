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
//!   `[T; N]` to `[T]`, `Vec(T)` to `[T]`, `String` to `str` (shared only,
//!   since writing to a `str` could break its UTF-8), any type to
//!   `any(Traits)` when it implements every trait, and `any(Traits)` to
//!   `any`. `&mut [T; N]` to `&[T]` changes both at once and still counts
//!   as one coercion.
//!
//! Anything else must be the same type, so the types are unified.
//! Numbers never convert implicitly; that is what `as` is for.

use super::{
    infer::{Infer, Mismatch},
    tables::intrinsics::Intrinsic,
    traits::{self, Answer},
    ty::{Arg, Prim, TraitRef, TyId, TyKind, VarKind},
};
use crate::{db::Db, resolve::DefId};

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
}

/// What happens to the pointee of a coerced reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pointee {
    /// The pointee keeps its type.
    Same,
    /// `[T; N]` to `[T]`: the length becomes part of the reference.
    ArrayToSlice,
    /// `Vec(T)` to `[T]`: a view of the vector's current elements.
    VecToSlice,
    /// `String` to `str`: a view of the string's current bytes.
    StringToStr,
    /// A known type to `any(Traits)`: the reference gains a vtable.
    ToAny,
    /// `any(Traits)` to `any`: the vtable is kept, its methods forgotten.
    ForgetTraits,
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
    match (db.types.kind(from).clone(), db.types.kind(to).clone()) {
        (TyKind::Prim(Prim::Never), _) => out.coercion = Some(Coercion::Never),
        (TyKind::Closure { params, ret, captures, .. }, TyKind::Fn { params: fn_params, ret: fn_ret })
            if captures.is_empty() && (params.len() == fn_params.len()) =>
        {
            for (&p, &q) in params.iter().zip(fn_params.iter()) {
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
                ty = *inner;
            }
            TyKind::Var(_, VarKind::Any) | TyKind::Error => return (layers, false),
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
    let pointee = match (db.types.kind(a).clone(), db.types.kind(b).clone()) {
        (TyKind::Array(elem, _), TyKind::Slice(slice_elem)) => {
            infer.unify(&mut db.types, elem, slice_elem)?;
            Pointee::ArrayToSlice
        }
        (TyKind::Named { def, args }, TyKind::Slice(slice_elem)) if intrinsic(db, def) == Some(Intrinsic::Vec) => {
            let [Arg::Ty(elem)] = *args else { return Err(Mismatch) };
            infer.unify(&mut db.types, elem, slice_elem)?;
            Pointee::VecToSlice
        }
        (TyKind::Named { def, .. }, TyKind::Prim(Prim::Str))
            if !to_mut && (intrinsic(db, def) == Some(Intrinsic::String)) =>
        {
            Pointee::StringToStr
        }
        (TyKind::Any(traits), TyKind::Any(wanted)) if wanted.is_empty() && !traits.is_empty() => Pointee::ForgetTraits,
        (from_kind, TyKind::Any(wanted)) if is_known(&from_kind) => {
            for bound in wanted.iter() {
                implement(db, infer, bound, a, pending)?;
            }
            Pointee::ToAny
        }
        _ => {
            infer.unify(&mut db.types, a, b)?;
            Pointee::Same
        }
    };
    Ok(pointee)
}

/// Whether a pointee's type is known well enough to build a vtable for it:
/// not an unknown type, and not already an `any`.
fn is_known(kind: &TyKind) -> bool {
    !matches!(kind, TyKind::Var(_, VarKind::Any) | TyKind::Any(_) | TyKind::Error)
}

/// Requires `ty` to implement `bound`, unifying the trait's arguments with
/// the ones the implementation gives. An answer that must wait for
/// inference goes on `pending`.
fn implement(
    db: &mut Db,
    infer: &mut Infer,
    bound: &TraitRef,
    ty: TyId,
    pending: &mut Vec<Pending>,
) -> Result<(), Mismatch> {
    // The solver does not see the inference tables, so it is shown the
    // types with every variable bound so far replaced.
    let ty = infer.resolve(&mut db.types, ty);
    let args: Vec<Arg> = bound
        .args
        .iter()
        .map(|arg| match arg {
            Arg::Ty(t) => Arg::Ty(infer.resolve(&mut db.types, *t)),
            Arg::Value(_) => arg.clone(),
        })
        .collect();
    match traits::solve(db, bound.def, &args, ty) {
        Answer::Yes(found) => {
            for (want, have) in args.iter().zip(found.trait_args.iter()) {
                match (want, have) {
                    (Arg::Ty(want), Arg::Ty(have)) => infer.unify(&mut db.types, *want, *have)?,
                    _ if want == have => {}
                    _ => return Err(Mismatch),
                }
            }
            Ok(())
        }
        Answer::No => Err(Mismatch),
        Answer::Unknown => {
            pending.push(Pending { bound: bound.clone(), ty });
            Ok(())
        }
    }
}

/// The intrinsic a named type is marked with, such as `Vec` for `Vec(T)`.
fn intrinsic(db: &mut Db, def: DefId) -> Option<Intrinsic> {
    db.adt(def).attrs.intrinsic
}
