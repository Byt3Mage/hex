//! Choosing the body a call runs, once every type is known. The checker
//! records a call of a trait method as the method, the `Self` type and
//! the trait's arguments, because inside a generic function the impl
//! cannot be chosen yet. In MIR every type is concrete, so the impl can be
//! found: a written impl gives its method (or the trait's default body),
//! an `#[intrinsic]` method gives its intrinsic, and an implementation the
//! compiler supplies itself is `Builtin`, which lowering expands in place.
//! A trait method called with an `any(..)` as `Self`, as a generic
//! function instantiated for a trait object does, runs a body that calls
//! it through the object's vtable (`mir::vtable::dispatch_body`).
//!
//! Every function here answers `Unresolved` instead of a body when the
//! types are not concrete or no single implementation is found: inside a
//! generic body checked on its own that is expected, and lowering writes
//! the call as a value only an instance knows; for an instance it is a
//! compiler bug, which lowering reports as an internal error.

use super::instance::{Instance, InstanceId, Item};
use crate::{
    db::Db,
    diagnostics::{Diagnostic, Reported},
    resolve::{DefId, DefKind},
    sema::{
        items,
        subst::Subst,
        tables::{auto, intrinsics::Intrinsic},
        traits::{self, Answer, Found, Source},
        ty::{Arg, GenericId, List, NotConcrete, TyId, TyKind},
    },
    source::FileId,
    syntax::span::Span,
};

/// What calling a function or trait method runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Resolved {
    /// A body: a function, an impl's method, or a trait's default method.
    Fn(InstanceId),
    /// An operation the compiler supplies, named by the intrinsic table,
    /// and the instance of the function declaring it, whose body (a call of
    /// the operation) is used when the function is taken as a value.
    Intrinsic(Intrinsic, InstanceId),
    /// A trait implementation the compiler supplies, such as `Add` for
    /// `i32` or `Eq` for `?T`.
    Builtin,
}

/// Why a call or constant has no body to choose.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unresolved {
    /// What only an instance knows is not known, as in a generic body
    /// checked on its own, or, for an instance, a compiler bug, which the
    /// caller reports as an internal error with this text.
    Unknown(&'static str),
    /// An argument holds the error type, whose error is reported.
    Erroneous(Reported),
}

impl Unresolved {
    /// The proof the caller keeps the body from running with: the
    /// argument's error, or the internal error kept now, at `at`.
    pub fn report(self, db: &mut Db, at: Option<(FileId, Span)>) -> Reported {
        match self {
            Unresolved::Unknown(what) => db.internal_error(Diagnostic::internal(at, what)),
            Unresolved::Erroneous(reported) => reported,
        }
    }
}

impl From<NotConcrete> for Unresolved {
    fn from(not: NotConcrete) -> Unresolved {
        match not {
            NotConcrete::Open => Unresolved::Unknown("a callee's generic arguments are not concrete"),
            NotConcrete::Erroneous(reported) => Unresolved::Erroneous(reported),
        }
    }
}

/// The instance of the function `def` with `args`, or its intrinsic when it
/// is marked `#[intrinsic]`.
pub fn function(db: &mut Db, def: DefId, args: List<Arg>) -> Result<Resolved, Unresolved> {
    let id = intern(db, Item::Def(def), args)?;
    Ok(match db.fn_sig(def).attrs.intrinsic {
        Some(which) => Resolved::Intrinsic(which, id),
        None => Resolved::Fn(id),
    })
}

/// What the trait method `method` runs for `self_ty`, with the trait's
/// arguments `trait_args` and the method's own arguments `own`. Every type
/// must be concrete.
pub fn trait_method(
    db: &mut Db,
    method: DefId,
    self_ty: TyId,
    trait_args: List<Arg>,
    own: List<Arg>,
) -> Result<Resolved, Unresolved> {
    // The checker names a trait method only as a method its trait
    // declares, by its name.
    let Some(trait_def) = trait_of(db, method) else {
        return Err(Unresolved::Unknown("a trait method is called that belongs to no trait"));
    };
    if matches!(db.types.kind(self_ty), TyKind::Any(_)) {
        let args = db.types.join(trait_args, Some(Arg::Ty(self_ty)), own);
        return Ok(Resolved::Fn(intern(db, Item::Def(method), args)?));
    }
    let found = implementation(db, trait_def, trait_args, self_ty)?;
    match found.source {
        Source::Builtin => match builtin_body(db, trait_def) {
            // `Self` first, then the method's own arguments.
            Some(body) => {
                let args = db.types.join(List::EMPTY, Some(Arg::Ty(self_ty)), own);
                function(db, body, args)
            }
            None => Ok(Resolved::Builtin),
        },
        Source::Impl { def: impl_def, subst } => {
            let Some(name) = db.def(method).name else {
                return Err(Unresolved::Unknown("a trait method has no name"));
            };
            match items::child_named(db, impl_def, name, DefKind::Fn) {
                Some(impl_method) => {
                    let impl_args = impl_args(db, impl_def, &subst)?;
                    let args = db.types.join(impl_args, None, own);
                    function(db, impl_method, args)
                }
                // The impl leaves the method to the trait's default body.
                None => {
                    let args = db.types.join(found.trait_args, Some(Arg::Ty(self_ty)), own);
                    function(db, method, args)
                }
            }
        }
        // A bound is an implementation only inside the generic body that
        // declares it; no instance calls through one.
        Source::Bound => Err(Unresolved::Unknown("a call through a bound has no body to run")),
    }
}

/// The instance of the associated constant `item` of a trait for
/// `self_ty`, with the trait's arguments `trait_args`: the chosen impl's
/// constant of that name with the impl's arguments, or the trait's default
/// with the trait's arguments and `Self`. Every type must be concrete.
pub fn trait_const(db: &mut Db, item: DefId, self_ty: TyId, trait_args: List<Arg>) -> Result<InstanceId, Unresolved> {
    let Some(trait_def) = trait_of(db, item) else {
        return Err(Unresolved::Unknown("a trait constant is read that belongs to no trait"));
    };
    let found = implementation(db, trait_def, trait_args, self_ty)?;
    let Source::Impl { def: impl_def, subst } = found.source else {
        // The compiler's own implementations, and the `any(..)` that
        // implements a trait only when the trait has no constant left to
        // fix, declare no constants; a bound has no value.
        return Err(Unresolved::Unknown(
            "an associated constant has no impl to take it from",
        ));
    };
    let Some(name) = db.def(item).name else {
        return Err(Unresolved::Unknown("a trait constant has no name"));
    };
    match items::child_named(db, impl_def, name, DefKind::Const) {
        Some(given) => {
            let args = impl_args(db, impl_def, &subst)?;
            intern(db, Item::Def(given), args)
        }
        // The impl leaves the constant to the trait's default.
        None => {
            let args = db.types.join(found.trait_args, Some(Arg::Ty(self_ty)), List::EMPTY);
            intern(db, Item::Def(item), args)
        }
    }
}

/// The trait that declares `item`, when a trait does.
fn trait_of(db: &Db, item: DefId) -> Option<DefId> {
    db.def(item)
        .parent
        .filter(|&parent| db.def(parent).kind == DefKind::Trait)
}

/// The one implementation of `trait_def` with `trait_args` for the
/// concrete `self_ty`.
fn implementation(db: &mut Db, trait_def: DefId, trait_args: List<Arg>, self_ty: TyId) -> Result<Found, Unresolved> {
    db.types.concrete(trait_args)?;
    if !db.types.is_concrete(self_ty) {
        return Err(NotConcrete::Open.into());
    }
    match traits::solve(db, trait_def, trait_args, self_ty) {
        Answer::Yes(found) => Ok(found),
        _ => Err(Unresolved::Unknown("a concrete trait use has no single implementation")),
    }
}

/// The arguments of the impl `impl_def`, in its parameters' order, as
/// matching it gave them.
fn impl_args(db: &mut Db, impl_def: DefId, subst: &Subst) -> Result<List<Arg>, Unresolved> {
    let count = db.generics(impl_def).params.len();
    let mark = db.types.begin();
    for index in 0..count {
        let Some(arg) = subst.get(GenericId { owner: impl_def, index: index as u32 }) else {
            return Err(Unresolved::Unknown("a matched impl is missing an argument"));
        };
        db.types.push(arg);
    }
    Ok(db.types.finish(mark))
}

/// The instance of `item` with `args`, interned.
fn intern(db: &mut Db, item: Item, args: List<Arg>) -> Result<InstanceId, Unresolved> {
    let instance = Instance::new(db, item, args)?;
    Ok(db.instances.intern(instance))
}

/// The function in `core` that implements `trait_def` for the types the
/// compiler implements it for, when it is written in Hexlang
/// (`sema::tables::auto::body`).
fn builtin_body(db: &mut Db, trait_def: DefId) -> Option<DefId> {
    let name = db.core_name(trait_def)?.to_string();
    auto::body(&name, &db.lang)
}
