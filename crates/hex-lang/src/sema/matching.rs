//! Matching one argument against another: the one walk behind finding an
//! impl for a type, choosing among a parameter's bounds, telling whether a
//! bound is satisfied, and the coherence check (spec 6.2.4).
//!
//! The walk compares two arguments part by part. Each side may hold:
//!
//! - parameters the match binds, those of one impl (`Match::binding`):
//!   matching `List(T)` against `List(int)` gives `T := int`;
//! - parameters that stand for anything (`Match::overlap`), those of two
//!   impls compared for coherence, each occurrence on its own;
//! - inference variables, which may turn out to be anything of their kind;
//! - the error type, which matches anything, its error being reported;
//! - any other parameter, such as one of the body being checked, which is
//!   only ever itself.
//!
//! The answer is a `Fit`: the two are the same, cannot be, or may be once
//! what stands in the way is known.

use super::{
    infer::VALUE_VARS,
    subst::Subst,
    ty::{Arg, GenericId, List, PolyId, TyId, TyKind, Types, VarKind},
};
use crate::resolve::DefId;

/// How two arguments match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fit {
    /// They cannot be the same.
    No,
    /// They may be, once inference variables are known, a computation is
    /// run, or, for coherence, some parameters are chosen.
    Maybe,
    /// They are the same, given the bindings made.
    Yes,
}

impl Fit {
    /// Both matches at once.
    pub fn and(self, other: Fit) -> Fit {
        match (self, other) {
            (Fit::No, _) | (_, Fit::No) => Fit::No,
            (Fit::Yes, Fit::Yes) => Fit::Yes,
            _ => Fit::Maybe,
        }
    }

    /// Whether the two may be the same.
    pub fn possible(self) -> bool {
        self != Fit::No
    }
}

/// One match, with the parameters it binds and those that stand for
/// anything.
pub struct Match<'t> {
    types: &'t Types,
    /// The item whose parameters the match binds, on the first side only.
    binder: Option<DefId>,
    /// Whether a parameter is bound to an argument that still holds
    /// inference variables. An impl's head binds to whatever the type
    /// holds; a parameter standing for a whole trait argument waits until
    /// the argument is known, and matches it as `Maybe` meanwhile.
    bind_open: bool,
    /// Items whose parameters stand for anything, on either side.
    wild: [Option<DefId>; 2],
    /// The bindings made.
    pub subst: Subst,
}

impl<'t> Match<'t> {
    /// A match that binds nothing: each parameter is only itself.
    pub fn new(types: &'t Types) -> Match<'t> {
        Match {
            types,
            binder: None,
            bind_open: false,
            wild: [None, None],
            subst: Subst::new(),
        }
    }

    /// A match that binds the parameters of `owner` on its first side,
    /// starting from `subst`.
    pub fn binding(types: &'t Types, owner: DefId, bind_open: bool, subst: Subst) -> Match<'t> {
        Match {
            binder: Some(owner),
            bind_open,
            subst,
            ..Match::new(types)
        }
    }

    /// A match where the parameters of the impls `a` and `b` stand for
    /// anything: whether some arguments could match both.
    pub fn overlap(types: &'t Types, a: DefId, b: DefId) -> Match<'t> {
        Match { wild: [Some(a), Some(b)], ..Match::new(types) }
    }

    /// Matches two lists of arguments, position by position.
    pub fn args(&mut self, first: List<Arg>, second: List<Arg>) -> Fit {
        if first.len() != second.len() {
            return Fit::No;
        }
        let mut fit = Fit::Yes;
        for i in 0..first.len() {
            let (a, b) = (self.types.at(first, i), self.types.at(second, i));
            fit = fit.and(self.arg(a, b));
            if fit == Fit::No {
                break;
            }
        }
        fit
    }

    /// Matches two arguments; a type never matches a value.
    pub fn arg(&mut self, first: Arg, second: Arg) -> Fit {
        match (first, second) {
            (Arg::Ty(a), Arg::Ty(b)) => self.ty(a, b),
            (Arg::Value(a), Arg::Value(b)) => self.value(a, b),
            _ => Fit::No,
        }
    }

    /// Matches two types.
    pub fn ty(&mut self, first: TyId, second: TyId) -> Fit {
        crate::stack::deep(|| self.ty_parts(first, second))
    }

    fn ty_parts(&mut self, first: TyId, second: TyId) -> Fit {
        let types = self.types;
        if (first == second) && !self.mentions_binder(Arg::Ty(first)) {
            return Fit::Yes;
        }
        let (a, b) = (types.kind(first), types.kind(second));
        if matches!(a, TyKind::Error(_)) || matches!(b, TyKind::Error(_)) {
            return Fit::Yes;
        }
        if let TyKind::Param(param) = a
            && Some(param.owner) == self.binder
        {
            return self.bind(param, Arg::Ty(second));
        }
        match (a, b) {
            (TyKind::Var(_, VarKind::Any), _) | (_, TyKind::Var(_, VarKind::Any)) => return Fit::Maybe,
            (TyKind::Var(_, x), TyKind::Var(_, y)) => return if x == y { Fit::Maybe } else { Fit::No },
            (TyKind::Var(_, kind), other) | (other, TyKind::Var(_, kind)) => {
                return match (kind, other) {
                    (VarKind::Int, TyKind::Prim(prim)) if prim.is_int() => Fit::Maybe,
                    (VarKind::Float, TyKind::Prim(prim)) if prim.is_float() => Fit::Maybe,
                    (_, TyKind::Param(param)) if self.is_wild(param) => Fit::Maybe,
                    (_, TyKind::Assoc { .. } | TyKind::Call { .. }) => Fit::Maybe,
                    _ => Fit::No,
                };
            }
            _ => {}
        }
        if let (TyKind::Param(param), _) | (_, TyKind::Param(param)) = (a, b)
            && self.is_wild(param)
        {
            return Fit::Maybe;
        }
        // A type not computed yet may be anything.
        if matches!(a, TyKind::Assoc { .. } | TyKind::Call { .. })
            || matches!(b, TyKind::Assoc { .. } | TyKind::Call { .. })
        {
            return Fit::Maybe;
        }
        match (a, b) {
            // Any other parameter is only itself, and the two differ.
            (TyKind::Param(_), _) | (_, TyKind::Param(_)) => Fit::No,
            // These are compared whole: they differ, unless what they hold
            // is not known yet.
            (TyKind::Enum { .. } | TyKind::Any(_) | TyKind::Type(_) | TyKind::Closure { .. }, _)
            | (_, TyKind::Enum { .. } | TyKind::Any(_) | TyKind::Type(_) | TyKind::Closure { .. }) => {
                let erroneous = types.contains_error(first) || types.contains_error(second);
                let open = types.mentions_params(first) || types.mentions_params(second);
                match (same_constructor(types, a, b), erroneous, open) {
                    (false, _, _) => Fit::No,
                    (true, true, _) => Fit::Yes,
                    (true, false, true) => Fit::Maybe,
                    (true, false, false) => Fit::No,
                }
            }
            _ if same_constructor(types, a, b) => {
                let mut parts: [Vec<Arg>; 2] = [Vec::new(), Vec::new()];
                types.each_part(a, &mut |part| parts[0].push(part));
                types.each_part(b, &mut |part| parts[1].push(part));
                if parts[0].len() != parts[1].len() {
                    return Fit::No;
                }
                let mut fit = Fit::Yes;
                for (&x, &y) in parts[0].iter().zip(parts[1].iter()) {
                    fit = fit.and(self.arg(x, y));
                    if fit == Fit::No {
                        break;
                    }
                }
                fit
            }
            _ => Fit::No,
        }
    }

    /// Matches two values.
    fn value(&mut self, first: PolyId, second: PolyId) -> Fit {
        let types = self.types;
        if (first == second) && !self.mentions_binder(Arg::Value(first)) {
            return Fit::Yes;
        }
        if let Some(param) = types.poly(first).as_param()
            && Some(param.owner) == self.binder
        {
            return self.bind(param, Arg::Value(second));
        }
        let open = |value: PolyId| {
            let poly = types.poly(value);
            poly.has_var_terms()
                || poly.has_comptime_terms()
                || poly.mentions(&|param| (param.owner == VALUE_VARS) || self.is_wild(param))
                || self.mentions_binder(Arg::Value(value))
        };
        match open(first) || open(second) {
            true => Fit::Maybe,
            // Two values known in full, or written with the same
            // parameters, which only equal ones can be: interned values
            // that differ are not equal.
            false => Fit::No,
        }
    }

    /// Binds `param` to `arg`, or matches `arg` against what it is bound
    /// to already.
    fn bind(&mut self, param: GenericId, arg: Arg) -> Fit {
        if let Some(bound) = self.subst.get(param) {
            let mut inner = Match {
                types: self.types,
                binder: None,
                bind_open: false,
                wild: self.wild,
                subst: Subst::new(),
            };
            return inner.arg(bound, arg);
        }
        if !self.bind_open && self.types.arg_has_vars(arg) {
            return Fit::Maybe;
        }
        self.subst.insert(param, arg);
        Fit::Yes
    }

    fn is_wild(&self, param: GenericId) -> bool {
        self.wild.contains(&Some(param.owner))
    }

    /// Whether `arg` holds a parameter the match binds.
    fn mentions_binder(&self, arg: Arg) -> bool {
        let Some(binder) = self.binder else { return false };
        match arg {
            Arg::Value(value) => self.types.poly(value).mentions(&|param| param.owner == binder),
            Arg::Ty(ty) => {
                if !self.types.mentions_params(ty) {
                    return false;
                }
                let mut found = false;
                let kind = self.types.kind(ty);
                if let TyKind::Param(param) = kind {
                    return param.owner == binder;
                }
                self.types
                    .each_part(kind, &mut |part| found = found || self.mentions_binder(part));
                found
            }
        }
    }
}

/// Whether two types have the same constructor, so that matching them
/// matches their parts in order: `List` and `List`, `[_; _]` and
/// `[_; _]`, two anonymous structs with the same field names.
fn same_constructor(types: &Types, a: TyKind, b: TyKind) -> bool {
    match (a, b) {
        (TyKind::Prim(x), TyKind::Prim(y)) => x == y,
        (TyKind::Ref { mutable: x, .. }, TyKind::Ref { mutable: y, .. }) => x == y,
        (TyKind::Raw(_), TyKind::Raw(_))
        | (TyKind::Optional(_), TyKind::Optional(_))
        | (TyKind::Slice(_), TyKind::Slice(_))
        | (TyKind::Array(..), TyKind::Array(..)) => true,
        (TyKind::Fn { params: x, .. }, TyKind::Fn { params: y, .. }) => x.len() == y.len(),
        (TyKind::Named { def: x, .. }, TyKind::Named { def: y, .. }) => x == y,
        (TyKind::Record { union: u, fields: x }, TyKind::Record { union: v, fields: y }) => {
            let (x, y) = (types.list(x), types.list(y));
            (u == v) && (x.len() == y.len()) && x.iter().zip(y.iter()).all(|(f, g)| f.0 == g.0)
        }
        (TyKind::Enum { .. }, TyKind::Enum { .. })
        | (TyKind::Any(_), TyKind::Any(_))
        | (TyKind::Type(_), TyKind::Type(_))
        | (TyKind::Closure { .. }, TyKind::Closure { .. }) => true,
        _ => false,
    }
}

/// Whether some values of `owner`'s parameters make `a` and `b` the same
/// type: unification, each parameter given at most one type, with the
/// occurs check, so `T` and `Wrapper(T)` never unify while `Pair(T, U)`
/// and `Pair(U, T)` do, with `T = U`. What is not known in full is taken
/// to match anything: a value with a parameter in it, as the `N + 1` of
/// `[int; N + 1]`, another item's parameter or an associated type, and a
/// type compared whole, as an anonymous enum is, holding one of `owner`'s
/// parameters. Two types are then called unifiable that may not be, and an
/// impl is refused that could have been accepted, never the other way.
pub fn unifiable(types: &Types, owner: DefId, a: TyId, b: TyId) -> bool {
    let mut unify = Unify { types, owner, bound: Vec::new() };
    unify.ty(a, b)
}

/// One unification: the types `owner`'s parameters are given, by index.
struct Unify<'t> {
    types: &'t Types,
    owner: DefId,
    bound: Vec<(u32, TyId)>,
}

impl Unify<'_> {
    /// The parameter of `owner` that `ty` is, if it is one.
    fn param(&self, ty: TyId) -> Option<u32> {
        match self.types.kind(ty) {
            TyKind::Param(param) if param.owner == self.owner => Some(param.index),
            _ => None,
        }
    }

    /// `ty`, or what its parameter is given, followed to the end.
    fn walk(&self, mut ty: TyId) -> TyId {
        while let Some(index) = self.param(ty)
            && let Some(&(_, to)) = self.bound.iter().find(|(i, _)| *i == index)
        {
            ty = to;
        }
        ty
    }

    /// Whether `ty`, with the types given so far put in, holds the
    /// parameter `index`.
    fn occurs(&self, index: u32, ty: TyId) -> bool {
        crate::stack::deep(|| {
            let ty = self.walk(ty);
            if self.param(ty) == Some(index) {
                return true;
            }
            let mut found = false;
            self.types.each_part(self.types.kind(ty), &mut |part| {
                found = found
                    || match part {
                        Arg::Ty(part) => self.occurs(index, part),
                        Arg::Value(_) => false,
                    };
            });
            found
        })
    }

    fn ty(&mut self, a: TyId, b: TyId) -> bool {
        crate::stack::deep(|| self.ty_parts(a, b))
    }

    fn ty_parts(&mut self, a: TyId, b: TyId) -> bool {
        let (a, b) = (self.walk(a), self.walk(b));
        if a == b {
            return true;
        }
        for (param, other) in [(a, b), (b, a)] {
            if let Some(index) = self.param(param) {
                if self.occurs(index, other) {
                    return false;
                }
                self.bound.push((index, other));
                return true;
            }
        }
        let types = self.types;
        let (x, y) = (types.kind(a), types.kind(b));
        let unknown = |kind: TyKind| {
            matches!(
                kind,
                TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var(..) | TyKind::Error(_)
            )
        };
        if unknown(x) || unknown(y) {
            return true;
        }
        if !same_constructor(types, x, y) {
            return false;
        }
        // Compared whole: equal ids were taken above, so they differ unless
        // a parameter inside makes them the same.
        if matches!(
            x,
            TyKind::Enum { .. } | TyKind::Any(_) | TyKind::Type(_) | TyKind::Closure { .. }
        ) {
            return types.mentions_params(a) || types.mentions_params(b);
        }
        let mut parts: [Vec<Arg>; 2] = [Vec::new(), Vec::new()];
        types.each_part(x, &mut |part| parts[0].push(part));
        types.each_part(y, &mut |part| parts[1].push(part));
        if parts[0].len() != parts[1].len() {
            return false;
        }
        for (&p, &q) in parts[0].iter().zip(parts[1].iter()) {
            let fits = match (p, q) {
                (Arg::Ty(p), Arg::Ty(q)) => self.ty(p, q),
                (Arg::Value(p), Arg::Value(q)) => {
                    let open = |value: PolyId| {
                        let poly = types.poly(value);
                        poly.has_var_terms() || poly.has_comptime_terms() || poly.mentions(&|_| true)
                    };
                    (p == q) || open(p) || open(q)
                }
                _ => false,
            };
            if !fits {
                return false;
            }
        }
        true
    }
}
