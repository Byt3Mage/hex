//! What is known of each closure of a program. Every closure has a type of its
//! own (spec 9.14.3), which holds only its id: its signature and its captures
//! are kept here, in terms of the parameters of the function around it. They
//! are filled in while that function's body is checked.

use hex_syntax::{ast::ExprId, list::List};

use super::{
    traits::Env,
    ty::{Arg, ClosureId, TyId, TyKind},
};
use crate::{db::Db, resolve::DefId};

/// Which call traits a closure implements: its own and those after it (spec
/// 10.14.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
    pub expr: ExprId,
    pub params: List<TyId>,
    pub ret: TyId,
    /// `None` until its captures are known.
    pub kind: Option<CallKind>,
    /// The type of each capture, once they are known: a reference for a
    /// borrowed place.
    pub captures: Option<Vec<TyId>>,
}

/// The parameter types and the result type of a closure whose type has the
/// arguments `args`.
pub fn signature(db: &mut Db, env: Env, id: ClosureId, args: List<Arg>) -> (List<TyId>, TyId) {
    let Closure { def, params, ret, .. } = db.closures[id.0 as usize];
    if args == db.member_args(def) {
        return (params, ret);
    }
    let subst = db.member_subst(def, args);
    let params: Vec<TyId> = db.types.list(params).to_vec();
    let params: Vec<TyId> = params.into_iter().map(|ty| subst.ty(db, env, ty)).collect();
    (db.types.list_of(&params), subst.ty(db, env, ret))
}

/// The types that the closure type `ty` holds. `None` while its captures are
/// not known.
pub fn held(db: &mut Db, env: Env, ty: TyId) -> Option<Vec<TyId>> {
    let TyKind::Closure { id, args } = db.types.kind(ty) else { return None };
    let closure = &db.closures[id.0 as usize];
    let (def, captures) = (closure.def, closure.captures.clone()?);
    if args == db.member_args(def) {
        return Some(captures);
    }
    let subst = db.member_subst(def, args);
    Some(captures.into_iter().map(|ty| subst.ty(db, env, ty)).collect())
}
