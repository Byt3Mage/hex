//! What is known of each closure of a program. Every closure has a type of its
//! own (spec 9.14.3), which holds only its id: its signature and its captures
//! are kept here, in terms of the parameters of the function around it. They
//! are filled in while that function's body is checked. A declared function has
//! a type of its own as well (spec 10.14.11), whose signature is the declared
//! one.

use hex_syntax::list::List;

use super::{
    carried,
    traits::Env,
    ty::{Arg, ClosureId, TyId, TyKind, Types},
};
use crate::{db::Db, resolve::DefId};

/// Which call traits a closure implements: its own and those after it (spec
/// 10.14.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CallKind {
    Call,
    CallMut,
    CallOnce,
}

impl CallKind {
    /// The kind for the core trait `name`, which is one of the three.
    pub fn of_trait(name: &str) -> CallKind {
        match name {
            "Call" => CallKind::Call,
            "CallMut" => CallKind::CallMut,
            _ => CallKind::CallOnce,
        }
    }

    pub fn trait_name(self) -> &'static str {
        match self {
            CallKind::Call => "Call",
            CallKind::CallMut => "CallMut",
            CallKind::CallOnce => "CallOnce",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Closure {
    /// The declaration whose body it is in.
    pub def: DefId,
    pub params: List<TyId>,
    pub ret: TyId,
    /// `None` until its captures are known.
    pub kind: Option<CallKind>,
    /// The type of each capture, once they are known: a reference for a
    /// borrowed place.
    pub captures: Option<Vec<TyId>>,
    /// As a function value, it is an `extern "C"` one (spec 10.14.9).
    pub is_c: bool,
}

/// The types of the captures, of the parameters, and of the result of the
/// closure `id`, whose type has the arguments `args`. The captures are `None`
/// while they are not known.
fn parts(db: &mut Db, env: Env, id: ClosureId, args: List<Arg>) -> (Option<Vec<TyId>>, Vec<TyId>, TyId) {
    let Closure { def, params, ret, ref captures, .. } = db.closures[id.0 as usize];
    let mut captures = captures.clone();
    let mut params = db.types.list(params).to_vec();
    let mut ret = ret;
    let carried = db.types.carried(args);
    if carried.is_none() && (args == db.member_args(def)) {
        return (captures, params, ret);
    }
    let own = db.types.without_carried(args);
    let subst = db.member_subst(def, own);
    let mut origins = carried
        .map_or(Vec::new(), |carried| db.types.list(carried).to_vec())
        .into_iter();
    let erased = db.types.erased;
    let mut next = |_: &mut Types| match origins.next() {
        Some(Arg::Origin(origin)) => origin,
        _ => erased,
    };
    for ty in captures.iter_mut().flatten().chain(&mut params).chain([&mut ret]) {
        if carried.is_some() {
            *ty = carried::liven(db, *ty, &mut next);
        }
        *ty = subst.ty(db, env, *ty);
    }
    (captures, params, ret)
}

/// The parameter types and the result type of a closure whose type has the
/// arguments `args`.
pub fn signature(db: &mut Db, env: Env, id: ClosureId, args: List<Arg>) -> (List<TyId>, TyId) {
    let (_, params, ret) = parts(db, env, id, args);
    (db.types.list_of(&params), ret)
}

/// The parameter types and the result type of the declared function `def`, whose
/// own type has the arguments `args`. An origin that names a parameter names it
/// here too.
pub fn declared(db: &mut Db, env: Env, def: DefId, args: List<Arg>) -> (List<TyId>, TyId) {
    let kind = declared_pointer(db, env, def, args);
    match db.types.kind(kind) {
        TyKind::Fn { params, ret, .. } => (params, ret),
        _ => unreachable!("it is a function type"),
    }
}

/// The function type that the declared function `def` becomes, whose own type
/// has the arguments `args`.
pub fn declared_pointer(db: &mut Db, env: Env, def: DefId, args: List<Arg>) -> TyId {
    let signature = db.signature(def);
    // Calling any value of a type with a calling convention is `unsafe`, so its
    // type does not say so again (spec 10.10.3).
    let mut marks = signature.marks;
    marks.is_unsafe &= marks.abi.is_none();
    let params = db.types.list_of(&signature.params);
    let ty = db.types.intern(TyKind::Fn { marks, params, ret: signature.ret });
    let subst = db.member_subst(def, args);
    subst.ty(db, env, ty)
}

/// The types that the closure type `ty` holds. `None` while its captures are
/// not known.
pub fn held(db: &mut Db, env: Env, ty: TyId) -> Option<Vec<TyId>> {
    let TyKind::Closure { id, args } = db.types.kind(ty) else { return None };
    parts(db, env, id, args).0
}
