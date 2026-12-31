//! Replacing the parameters of a declaration with the arguments a use gives
//! them, and matching a type against one written with parameters.
//!
//! Once its parts are known, an associated type is replaced by the type it
//! stands for (`traits::project`), a value is worked out, and a call is run
//! (`calls`).

use hex_syntax::list::List;

use super::{
    TypeErrorKind,
    traits::{self, Env},
    ty::{
        Arg, Bounds, Field, Fold, GenericId, Origin, OriginPart, TraitRef, TyId, TyKind, Types, ValueId, fold_calls,
        fold_kind,
    },
    value::{Atom, Call, Failed, Place, Value},
    values,
};
use crate::{db::Db, diagnostics::Diagnostic, resolve::DefId};

/// The arguments for the parameters of some declarations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Subst {
    args: Vec<(DefId, List<Arg>)>,
    /// `Self` in traits.
    selves: Vec<(DefId, TyId)>,
}

impl Subst {
    /// `args` for the parameters of `owner`.
    pub fn of(owner: DefId, args: List<Arg>) -> Subst {
        Subst::default().and(owner, args)
    }

    pub fn and(mut self, owner: DefId, args: List<Arg>) -> Subst {
        self.args.push((owner, args));
        self
    }

    /// The arguments of a trait, for its implementation by `self_ty`.
    pub fn of_trait(def: DefId, args: List<Arg>, self_ty: TyId) -> Subst {
        let mut subst = Subst::of(def, args);
        subst.selves.push((def, self_ty));
        subst
    }

    fn get(&self, types: &Types, param: GenericId) -> Option<Arg> {
        if param.index == GenericId::SELF {
            let found = self.selves.iter().find(|(owner, _)| *owner == param.owner);
            return found.map(|&(_, ty)| Arg::Ty(ty));
        }
        let (_, args) = self.args.iter().find(|(owner, _)| *owner == param.owner)?;
        types.list(*args).get(param.index as usize).copied()
    }

    pub fn ty(&self, db: &mut Db, env: Env, ty: TyId) -> TyId {
        self.apply(db, env).fold_ty(ty)
    }

    pub fn arg(&self, db: &mut Db, env: Env, arg: Arg) -> Arg {
        self.apply(db, env).fold_arg(arg)
    }

    pub fn trait_ref(&self, db: &mut Db, env: Env, trait_ref: TraitRef) -> TraitRef {
        self.apply(db, env).fold_trait_ref(trait_ref)
    }

    pub fn bounds(&self, db: &mut Db, env: Env, bounds: Bounds) -> Bounds {
        self.apply(db, env).fold_bounds(bounds)
    }

    pub fn apply_origin(&self, db: &mut Db, env: Env, origin: Origin) -> Origin {
        match origin.is_empty() {
            true => origin,
            false => self.apply(db, env).fold_origin(origin),
        }
    }

    fn apply<'a>(&'a self, db: &'a mut Db, env: Env) -> Apply<'a> {
        Apply { db, env, subst: self, depth: 0 }
    }
}

struct Apply<'a> {
    db: &'a mut Db,
    env: Env,
    subst: &'a Subst,
    /// The function types gone into, whose signatures are between the place
    /// an argument is put in and the one it is from.
    depth: u32,
}

impl Fold for Apply<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn enter(&mut self, by: i32) {
        self.depth = self.depth.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_params(Arg::Ty(ty)) {
            return ty;
        }
        let kind = self.db.types.kind(ty);
        if let TyKind::Param(param) = kind {
            return match self.subst.get(&self.db.types, param) {
                Some(Arg::Ty(arg)) => self.db.types.shift(arg, self.depth),
                _ => ty,
            };
        }
        let kind = fold_kind(self, kind);
        if let TyKind::Assoc { of, trait_args, item, args } = kind
            && let Some(found) = traits::project(self.db, self.env, of, trait_args, item, args)
        {
            return found;
        }
        if let TyKind::Call { def, args } = kind
            && self.db.types.are_known(args)
        {
            return self.db.called_ty(self.env, Call { def, args });
        }
        let ty = self.db.types.intern(kind);
        match values::misplaced(self.db, ty) {
            Some(kind) => {
                let reported = self.db.late_error(self.env, kind);
                self.db.types.error(reported)
            }
            None => ty,
        }
    }

    fn fold_value(&mut self, id: ValueId) -> ValueId {
        if !self.db.types.has_params(Arg::Value(id)) {
            return id;
        }
        let id = fold_calls(self, id);
        let id = self.db.with_calls_run(self.env, id);
        let value = self.db.types.value(id).clone();
        let at = self.db.place_of(self.env);
        let types = &self.db.types;
        let result = value.map(at, &mut |atom| match atom {
            Atom::Param(param) => match self.subst.get(types, *param) {
                Some(Arg::Value(arg)) => Some(types.value(arg).clone()),
                _ => None,
            },
            _ => None,
        });
        match result {
            Ok(value) => self.db.types.intern_value(value),
            Err(failed) => {
                report_failed(self.db, failed);
                id
            }
        }
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = Vec::new();
        for index in 0..origin.len() {
            match self.db.types.at(origin, index) {
                OriginPart::Generic(param) if let Some(Arg::Origin(arg)) = self.subst.get(&self.db.types, param) => {
                    let arg = self.db.types.shift_origin(arg, self.depth);
                    parts.extend_from_slice(self.db.types.list(arg));
                }
                part => parts.push(part),
            }
        }
        self.db.types.origin(parts)
    }
}

/// Reports an operation in a type with no result, where it is written.
pub(super) fn report_failed(db: &mut Db, failed: Failed) {
    let Place(file, span) = failed.at;
    let kind = TypeErrorKind::ValueFailed {
        op: failed.op.symbol(),
        lhs: values::show(db, &failed.lhs),
        rhs: values::show(db, &failed.rhs),
    };
    db.late(Diagnostic::ty(file, span, kind));
}

// -------------------------------------------------------------------------
// Matching

/// Whether two types can be the same. No origin is compared (spec 10.13.3) but
/// those that name a parameter of a function type, which are part of what the
/// type is (spec 10.15.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fit {
    No,
    /// They may be, for some arguments, or once an associated or computed
    /// type is known.
    Maybe,
    Yes,
}

impl Fit {
    pub fn and(self, other: Fit) -> Fit {
        match (self, other) {
            (Fit::No, _) | (_, Fit::No) => Fit::No,
            (Fit::Yes, Fit::Yes) => Fit::Yes,
            _ => Fit::Maybe,
        }
    }
}

/// One match of patterns against types.
pub struct Match<'t> {
    types: &'t mut Types,
    /// The declaration whose parameters, in the patterns, are bound to what
    /// they match, and what each is bound to.
    binder: Option<DefId>,
    pub bound: Vec<Option<Arg>>,
    /// Declarations whose parameters may be anything, on either side.
    wild: [Option<DefId>; 2],
}

impl<'t> Match<'t> {
    /// Each parameter matches only itself.
    pub fn new(types: &'t mut Types) -> Match<'t> {
        Match {
            types,
            binder: None,
            bound: Vec::new(),
            wild: [None, None],
        }
    }

    /// The `count` parameters of `binder` are bound.
    pub fn binding(types: &'t mut Types, binder: DefId, count: usize) -> Match<'t> {
        Match {
            binder: Some(binder),
            bound: vec![None; count],
            ..Match::new(types)
        }
    }

    /// The parameters of `a` and `b` may be anything.
    pub fn overlap(types: &'t mut Types, a: DefId, b: DefId) -> Match<'t> {
        Match { wild: [Some(a), Some(b)], ..Match::new(types) }
    }

    pub fn args(&mut self, patterns: List<Arg>, args: List<Arg>) -> Fit {
        if patterns.len() != args.len() {
            return Fit::No;
        }
        let mut fit = Fit::Yes;
        for index in 0..patterns.len() {
            let (pattern, arg) = (self.types.at(patterns, index), self.types.at(args, index));
            fit = fit.and(self.arg(pattern, arg));
        }
        fit
    }

    pub fn arg(&mut self, pattern: Arg, arg: Arg) -> Fit {
        match (pattern, arg) {
            (Arg::Ty(pattern), Arg::Ty(ty)) => self.ty(pattern, ty),
            (Arg::Value(pattern), Arg::Value(value)) => self.value(pattern, value),
            (Arg::Origin(pattern), Arg::Origin(_)) => {
                if let &[OriginPart::Generic(param)] = self.types.list(pattern)
                    && (Some(param.owner) == self.binder)
                {
                    self.bind(param, arg);
                }
                Fit::Yes
            }
            _ => Fit::No,
        }
    }

    pub fn ty(&mut self, pattern: TyId, ty: TyId) -> Fit {
        hex_syntax::stack::deep(|| self.ty_kinds(pattern, ty))
    }

    fn ty_kinds(&mut self, pattern: TyId, ty: TyId) -> Fit {
        let (a, b) = (self.types.kind(pattern), self.types.kind(ty));
        if let TyKind::Param(param) = a
            && (Some(param.owner) == self.binder)
        {
            return self.bind(param, Arg::Ty(ty));
        }
        if matches!(a, TyKind::Error(_)) || matches!(b, TyKind::Error(_)) {
            return Fit::Yes;
        }
        if let (TyKind::Param(param), _) | (_, TyKind::Param(param)) = (a, b)
            && self.is_wild(param)
        {
            return Fit::Maybe;
        }
        if !self.has_binder(pattern) {
            if self.types.erase(pattern) == self.types.erase(ty) {
                return Fit::Yes;
            }
            if !self.types.is_open(Arg::Ty(pattern)) && !self.types.is_open(Arg::Ty(ty)) {
                return Fit::No;
            }
        }
        let unknown = |kind| matches!(kind, TyKind::Assoc { .. } | TyKind::Call { .. } | TyKind::Var { .. });
        if unknown(a) || unknown(b) {
            return Fit::Maybe;
        }
        if !same_constructor(self.types, a, b) {
            return Fit::No;
        }
        // The most common ones have their parts at hand.
        match (a, b) {
            (TyKind::Named { args: patterns, .. }, TyKind::Named { args, .. }) => return self.args(patterns, args),
            (TyKind::Ref { origin: x, to: pattern, .. }, TyKind::Ref { origin: y, to, .. }) => {
                self.arg(Arg::Origin(x), Arg::Origin(y));
                return self.ty(pattern, to);
            }
            _ => {}
        }
        let (mut patterns, mut parts) = (Vec::new(), Vec::new());
        self.types.each_part(a, &mut |part| patterns.push(part));
        self.types.each_part(b, &mut |part| parts.push(part));
        if patterns.len() != parts.len() {
            return Fit::No;
        }
        let mut fit = Fit::Yes;
        for (pattern, part) in patterns.into_iter().zip(parts) {
            fit = fit.and(self.arg(pattern, part));
            if fit == Fit::No {
                break;
            }
        }
        fit
    }

    fn value(&mut self, pattern: ValueId, value: ValueId) -> Fit {
        if let Some(param) = self.types.value(pattern).as_param()
            && (Some(param.owner) == self.binder)
        {
            return self.bind(param, Arg::Value(value));
        }
        if pattern == value {
            return Fit::Yes;
        }
        let mut open = false;
        for id in [pattern, value] {
            open |= self.types.has_vars(Arg::Value(id));
            self.types.each_param_of(id, &mut |param| {
                open |= self.is_wild(param) || (Some(param.owner) == self.binder)
            });
        }
        if open { Fit::Maybe } else { Fit::No }
    }

    fn bind(&mut self, param: GenericId, arg: Arg) -> Fit {
        match self.bound.get(param.index as usize).copied() {
            Some(None) => {
                self.bound[param.index as usize] = Some(arg);
                Fit::Yes
            }
            Some(Some(before)) => {
                if (before != arg) && (self.types.has_regions(before) || self.types.has_regions(arg)) {
                    self.types.equal.push((before, arg));
                }
                Match { wild: self.wild, ..Match::new(self.types) }.arg(before, arg)
            }
            None => Fit::No,
        }
    }

    fn is_wild(&self, param: GenericId) -> bool {
        self.wild.contains(&Some(param.owner))
    }

    /// Whether a parameter that is bound is in `ty`.
    fn has_binder(&self, ty: TyId) -> bool {
        self.binder
            .is_some_and(|binder| mentions(self.types, Arg::Ty(ty), &|param| param.owner == binder))
    }

    /// The arguments bound, with an erased origin for each origin parameter
    /// that nothing gives. `None` when another parameter has none.
    pub fn finish(self, is_origin: impl Fn(usize) -> bool) -> Option<List<Arg>> {
        let erased = self.types.erased;
        let args: Option<Vec<Arg>> = self
            .bound
            .iter()
            .enumerate()
            .map(|(index, arg)| arg.or_else(|| is_origin(index).then_some(Arg::Origin(erased))))
            .collect();
        args.map(|args| self.types.list_of(&args))
    }
}

/// Whether a parameter that `test` accepts is in `arg`, origins included.
pub fn mentions(types: &Types, arg: Arg, test: &dyn Fn(GenericId) -> bool) -> bool {
    if !types.has_params(arg) {
        return false;
    }
    match arg {
        Arg::Ty(ty) => match types.kind(ty) {
            TyKind::Param(param) => test(param),
            kind => {
                let mut found = false;
                types.each_part(kind, &mut |part| found = found || mentions(types, part, test));
                found
            }
        },
        Arg::Value(value) => {
            let mut found = false;
            types.each_param_of(value, &mut |param| found = found || test(param));
            found
        }
        Arg::Origin(origin) => types
            .list(origin)
            .iter()
            .any(|part| matches!(part, OriginPart::Generic(param) if test(*param))),
    }
}

/// Whether two types differ only in their parts, so that matching them is
/// matching the parts in order.
pub fn same_constructor(types: &Types, a: TyKind, b: TyKind) -> bool {
    let names = |fields: List<(Field, TyId)>| types.list(fields).iter().map(|&(name, _)| name);
    let traits = |ids| types.list(ids).iter().map(|&id| types.trait_ref(id));
    let same_traits = |x, y| {
        traits(x)
            .map(|t| (t.def, t.is_signature, t.fixed.len()))
            .eq(traits(y).map(|t| (t.def, t.is_signature, t.fixed.len())))
    };
    match (a, b) {
        (TyKind::Ref { mutable: x, .. }, TyKind::Ref { mutable: y, .. })
        | (TyKind::Raw { mutable: x, .. }, TyKind::Raw { mutable: y, .. }) => x == y,
        (TyKind::Own(_), TyKind::Own(_))
        | (TyKind::Array(..), TyKind::Array(..))
        | (TyKind::Slice(_), TyKind::Slice(_))
        | (TyKind::Simd(..), TyKind::Simd(..)) => true,
        (TyKind::Pattern { base: x, set: a }, TyKind::Pattern { base: y, set: b }) => (x == y) && (a.len() == b.len()),
        (TyKind::Fn { marks: m, params: x, .. }, TyKind::Fn { marks: n, params: y, .. }) => {
            (m == n) && (x.len() == y.len())
        }
        (TyKind::Named { def: x, .. }, TyKind::Named { def: y, .. }) => x == y,
        (TyKind::Record { union: u, fields: x }, TyKind::Record { union: v, fields: y }) => {
            (u == v) && names(x).eq(names(y))
        }
        (TyKind::Any { traits: x, .. }, TyKind::Any { traits: y, .. }) => same_traits(x, y),
        (TyKind::Type(x), TyKind::Type(y)) => {
            (x.outlives.is_empty() == y.outlives.is_empty()) && same_traits(x.traits, y.traits)
        }
        (TyKind::Opaque { def: x, index: i, .. }, TyKind::Opaque { def: y, index: j, .. }) => (x, i) == (y, j),
        (TyKind::Closure { id: x, .. }, TyKind::Closure { id: y, .. }) => x == y,
        (TyKind::FnDef { def: x, .. }, TyKind::FnDef { def: y, .. }) => x == y,
        _ => false,
    }
}

/// The value of a parameter as itself.
pub fn param_value(types: &mut Types, param: GenericId) -> ValueId {
    types.intern_value(Value::param(param))
}
