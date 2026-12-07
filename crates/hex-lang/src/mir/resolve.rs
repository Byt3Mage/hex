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

use super::instance::{Instance, InstanceId, Item};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
    sema::{
        items,
        tables::{auto, intrinsics::Intrinsic},
        traits::{self, Answer, Source},
        ty::{Arg, GenericId, List, TyId, TyKind},
    },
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

/// The instance of the function `def` with `args`, or its intrinsic when it
/// is marked `#[intrinsic]`.
pub fn function(db: &mut Db, def: DefId, args: List<Arg>) -> Resolved {
    let id = db.instances.intern(Instance { item: Item::Def(def), args });
    match db.fn_sig(def).attrs.intrinsic {
        Some(which) => Resolved::Intrinsic(which, id),
        None => Resolved::Fn(id),
    }
}

/// What the trait method `method` runs for `self_ty`, with the trait's
/// arguments `trait_args` and the method's own arguments `own`. Every type
/// must be concrete.
pub fn trait_method(db: &mut Db, method: DefId, self_ty: TyId, trait_args: List<Arg>, own: List<Arg>) -> Resolved {
    let trait_def = db.def(method).parent.expect("a trait method belongs to its trait");
    debug_assert_eq!(db.def(trait_def).kind, DefKind::Trait);
    if matches!(db.types.kind(self_ty), TyKind::Any(_)) {
        let args = db.types.join(trait_args, Some(Arg::Ty(self_ty)), own);
        return Resolved::Fn(db.instances.intern(Instance { item: Item::Def(method), args }));
    }
    let found = match traits::solve(db, trait_def, trait_args, self_ty) {
        Answer::Yes(found) => found,
        answer => unreachable!("a concrete trait call has one implementation, found {answer:?}"),
    };
    match found.source {
        Source::Builtin => match builtin_body(db, trait_def) {
            // `Self` first, then the method's own arguments.
            Some(body) => {
                let args = db.types.join(List::EMPTY, Some(Arg::Ty(self_ty)), own);
                function(db, body, args)
            }
            None => Resolved::Builtin,
        },
        Source::Impl { def: impl_def, subst } => {
            let name = db.def(method).name.expect("trait methods are named");
            match items::child_named(db, impl_def, name, DefKind::Fn) {
                Some(impl_method) => {
                    let count = db.generics(impl_def).params.len();
                    let impl_args = db.types.collect((0..count).map(|index| {
                        subst
                            .get(GenericId { owner: impl_def, index: index as u32 })
                            .expect("a matched impl has every argument")
                    }));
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
        Source::Bound => unreachable!("bounds only answer for generic types, and MIR has none"),
    }
}

/// The instance of the associated constant `item` of a trait for
/// `self_ty`, with the trait's arguments `trait_args`: the chosen impl's
/// constant of that name with the impl's arguments, or the trait's default
/// with the trait's arguments and `Self`. Every type must be concrete.
pub fn trait_const(db: &mut Db, item: DefId, self_ty: TyId, trait_args: List<Arg>) -> InstanceId {
    let trait_def = db.def(item).parent.expect("a trait constant belongs to its trait");
    let found = match traits::solve(db, trait_def, trait_args, self_ty) {
        Answer::Yes(found) => found,
        answer => unreachable!("a concrete trait constant has one implementation, found {answer:?}"),
    };
    let (impl_def, subst) = match found.source {
        Source::Impl { def, subst } => (def, subst),
        // The compiler's own implementations, and the `any(..)` that
        // implements a trait only when the trait has no constant left to
        // fix, declare no constants.
        other => unreachable!("only a written impl gives a constant, not {other:?}"),
    };
    let name = db.def(item).name.expect("trait constants are named");
    let (def, args) = match items::child_named(db, impl_def, name, DefKind::Const) {
        Some(given) => {
            let count = db.generics(impl_def).params.len();
            let impl_args = db.types.collect((0..count).map(|index| {
                subst
                    .get(GenericId { owner: impl_def, index: index as u32 })
                    .expect("a matched impl has every argument")
            }));
            (given, impl_args)
        }
        // The impl leaves the constant to the trait's default.
        None => (
            item,
            db.types.join(found.trait_args, Some(Arg::Ty(self_ty)), List::EMPTY),
        ),
    };
    db.instances.intern(Instance { item: Item::Def(def), args })
}

/// The method `name` of the core trait `trait_name`.
pub fn core_method(db: &mut Db, trait_name: &str, name: &str) -> DefId {
    let trait_def = db.core_item(trait_name).expect("core declares the trait");
    let name = db.interner.intern(name);
    items::child_named(db, trait_def, name, DefKind::Fn).expect("core declares the method")
}

/// The function in `core` marked `#[intrinsic]` with `which`; each
/// intrinsic names exactly one.
pub fn intrinsic_fn(db: &mut Db, which: Intrinsic) -> DefId {
    let core = db.core_package();
    let defs = db.package_items(core).defs.clone();
    defs.into_iter()
        .find(|&def| (db.def(def).kind == DefKind::Fn) && (db.fn_sig(def).attrs.intrinsic == Some(which)))
        .expect("every intrinsic function is declared in core")
}

/// The function in `core` that implements `trait_def` for the types the
/// compiler implements it for, when it is written in Hexlang
/// (`sema::tables::auto::body`).
fn builtin_body(db: &mut Db, trait_def: DefId) -> Option<DefId> {
    let name = db.core_name(trait_def)?.to_string();
    let body = auto::body(&name)?;
    Some(
        db.core_root(body)
            .expect("core declares every function the auto table names"),
    )
}
