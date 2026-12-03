//! Trait solving inside a body: proving that a type implements a trait from
//! the generic environment, built-in rules and user impls, and normalizing
//! associated-constant projections.

use std::rc::Rc;

use super::{AdtKind, ConstVar, GenericArg, IntTy, Level, ParamKind, Subst, TraitRef, Ty, TyKind, check::Checker};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
    syntax::{ast::BinOp, span::Span, symbol::Symbol},
};

/// The items of `core` that the checker gives meaning to.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CoreItems {
    pub copy: Option<DefId>,
    pub discard: Option<DefId>,
    pub eq: Option<DefId>,
    pub ord: Option<DefId>,
    pub add: Option<DefId>,
    pub sub: Option<DefId>,
    pub mul: Option<DefId>,
    pub div: Option<DefId>,
    pub rem: Option<DefId>,
    pub neg: Option<DefId>,
    pub bit_and: Option<DefId>,
    pub bit_or: Option<DefId>,
    pub bit_xor: Option<DefId>,
    pub bit_not: Option<DefId>,
    pub shl: Option<DefId>,
    pub shr: Option<DefId>,
    pub try_: Option<DefId>,
    pub from_residual: Option<DefId>,
    pub call: Option<DefId>,
    pub destroy: Option<DefId>,
    pub range: Option<DefId>,
    pub range_inclusive: Option<DefId>,
    pub range_from: Option<DefId>,
    pub range_to: Option<DefId>,
    pub range_to_inclusive: Option<DefId>,
    pub range_full: Option<DefId>,
}

impl CoreItems {
    pub fn load(db: &mut Db) -> Self {
        let mut get = |name: &str| db.core_item(name);
        CoreItems {
            copy: get("Copy"),
            discard: get("Discard"),
            eq: get("Eq"),
            ord: get("Ord"),
            add: get("Add"),
            sub: get("Sub"),
            mul: get("Mul"),
            div: get("Div"),
            rem: get("Rem"),
            neg: get("Neg"),
            bit_and: get("BitAnd"),
            bit_or: get("BitOr"),
            bit_xor: get("BitXor"),
            bit_not: get("BitNot"),
            shl: get("Shl"),
            shr: get("Shr"),
            try_: get("Try"),
            from_residual: get("FromResidual"),
            call: get("Call"),
            destroy: get("Destroy"),
            range: get("Range"),
            range_inclusive: get("RangeInclusive"),
            range_from: get("RangeFrom"),
            range_to: get("RangeTo"),
            range_to_inclusive: get("RangeToInclusive"),
            range_full: get("RangeFull"),
        }
    }

    /// The trait behind a binary operator, if it has one.
    pub fn op_trait(&self, op: BinOp) -> Option<DefId> {
        match op {
            BinOp::Add => self.add,
            BinOp::Sub => self.sub,
            BinOp::Mul => self.mul,
            BinOp::Div => self.div,
            BinOp::Rem => self.rem,
            BinOp::BitAnd => self.bit_and,
            BinOp::BitOr => self.bit_or,
            BinOp::BitXor => self.bit_xor,
            BinOp::Shl => self.shl,
            BinOp::Shr => self.shr,
            BinOp::Eq | BinOp::Ne => self.eq,
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.ord,
            BinOp::Concat | BinOp::And | BinOp::Or => None,
        }
    }
}

/// The outcome of trying to prove that a type implements a trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Proof {
    Yes,
    No,
    /// Depends on inference variables not yet bound.
    Ambiguous,
}

impl Proof {
    fn and(self, other: Proof) -> Proof {
        match (self, other) {
            (Proof::No, _) | (_, Proof::No) => Proof::No,
            (Proof::Ambiguous, _) | (_, Proof::Ambiguous) => Proof::Ambiguous,
            _ => Proof::Yes,
        }
    }

    fn of(value: bool) -> Proof {
        if value { Proof::Yes } else { Proof::No }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Obligation {
    pub ty: Ty,
    pub trait_ref: TraitRef,
    pub span: Span,
}

/// The bounds that hold inside `def`'s body: its generic parameters' bounds
/// and `where` predicates, those of its impl or trait, `Self` of a trait, and
/// every supertrait of all of these.
pub(crate) fn build_env(db: &mut Db, def: DefId) -> Vec<(Ty, TraitRef)> {
    let mut owners = vec![def];
    if let Some(parent) = db.def(def).parent
        && matches!(db.def(parent).kind, DefKind::Impl | DefKind::Trait)
    {
        owners.push(parent);
    }
    let mut env: Vec<(Ty, TraitRef)> = Vec::new();
    for &owner in &owners {
        let generics = db.generics(owner);
        for (index, param) in generics.params.iter().enumerate() {
            if let ParamKind::Type(bounds) = &param.kind {
                let ty = db.intern_ty(TyKind::Param(ConstVar::Generic { owner, index: index as u32 }));
                env.extend(bounds.iter().map(|b| (ty, b.clone())));
            }
        }
        match db.def(owner).kind {
            DefKind::Fn => {
                let sig = db.fn_sig(owner);
                env.extend(
                    sig.preds
                        .iter()
                        .flat_map(|p| p.bounds.iter().map(move |b| (p.ty, b.clone()))),
                );
                for (index, param) in sig.params.iter().enumerate() {
                    if let TyKind::Type(bounds) = db.ty(param.ty).clone() {
                        let ty = db.intern_ty(TyKind::Param(ConstVar::Param { owner, index: index as u32 }));
                        env.extend(bounds.into_iter().map(|b| (ty, b)));
                    }
                }
            }
            DefKind::Impl => {
                let header = db.impl_header(owner);
                env.extend(
                    header
                        .preds
                        .iter()
                        .flat_map(|p| p.bounds.iter().map(move |b| (p.ty, b.clone()))),
                );
            }
            DefKind::Trait => {
                let info = db.trait_def(owner);
                env.extend(
                    info.preds
                        .iter()
                        .flat_map(|p| p.bounds.iter().map(move |b| (p.ty, b.clone()))),
                );
                let self_ty = db.intern_ty(TyKind::TraitSelf(owner));
                let args = generics.identity_args(db);
                env.push((self_ty, TraitRef { def: owner, args, bindings: Vec::new() }));
            }
            _ => {}
        }
    }
    elaborate(db, &mut env);
    env
}

/// Adds every supertrait of every bound, substituted for that bound.
pub(crate) fn elaborate(db: &mut Db, env: &mut Vec<(Ty, TraitRef)>) {
    let mut index = 0;
    while index < env.len() {
        let (ty, trait_ref) = env[index].clone();
        index += 1;
        let supers = db.trait_def(trait_ref.def).supers.clone();
        if supers.is_empty() {
            continue;
        }
        let mut subst = Subst {
            trait_self: Some((trait_ref.def, ty)),
            ..Subst::default()
        };
        for (i, arg) in trait_ref.args.iter().enumerate() {
            subst
                .vars
                .insert(ConstVar::Generic { owner: trait_ref.def, index: i as u32 }, arg.clone());
        }
        for sup in supers {
            let sup = db.subst_trait_ref(&sup, &subst);
            if !env.iter().any(|(t, r)| *t == ty && *r == sup) {
                env.push((ty, sup));
            }
        }
    }
}

/// Every impl in every package, trait impls and inherent impls alike.
pub(crate) fn all_impls(db: &mut Db) -> Rc<Vec<DefId>> {
    let mut out = Vec::new();
    let packages: Vec<_> = db.packages().collect();
    for package in packages {
        let items = db.package_items(package);
        out.extend(items.defs.iter().copied().filter(|&d| db.def(d).kind == DefKind::Impl));
    }
    Rc::new(out)
}

/// The inherent impls whose self type is headed by the named type `adt`.
pub(crate) fn inherent_impls(db: &mut Db, adt: DefId) -> Rc<Vec<DefId>> {
    let impls = db.all_impls();
    let mut out = Vec::new();
    for &imp in impls.iter() {
        let header = db.impl_header(imp);
        if header.trait_ref.is_none()
            && let TyKind::Adt { def, .. } = db.ty(header.self_ty)
            && *def == adt
        {
            out.push(imp);
        }
    }
    Rc::new(out)
}

/// Whether two types have the same head constructor, ignoring arguments.
fn same_head(db: &Db, a: Ty, b: Ty) -> bool {
    match (db.ty(a), db.ty(b)) {
        (TyKind::Adt { def: x, .. }, TyKind::Adt { def: y, .. }) => x == y,
        (TyKind::Intrinsic { kind: x, .. }, TyKind::Intrinsic { kind: y, .. }) => x == y,
        (x, y) => std::mem::discriminant(x) == std::mem::discriminant(y),
    }
}

impl Checker<'_> {
    pub(crate) fn obligation(&mut self, ty: Ty, trait_ref: TraitRef, span: Span) {
        self.obligations.push(Obligation { ty, trait_ref, span });
    }

    /// Requires `ty: trait_def` with no arguments, if the core trait exists.
    pub(crate) fn require(&mut self, ty: Ty, trait_def: Option<DefId>, span: Span) {
        if let Some(def) = trait_def {
            self.obligation(ty, TraitRef { def, args: Vec::new(), bindings: Vec::new() }, span);
        }
    }

    /// Tries every pending obligation until none makes progress. With
    /// `report`, the ones still failing or undecided become errors.
    pub(crate) fn select(&mut self, report: bool) {
        loop {
            let pending = std::mem::take(&mut self.obligations);
            let count = pending.len();
            let mut progress = false;
            let mut kept = Vec::new();
            for obligation in pending {
                self.infer.span = obligation.span;
                match self.prove(obligation.ty, &obligation.trait_ref, obligation.span) {
                    Proof::Yes => progress = true,
                    Proof::No => {
                        progress = true;
                        self.report_unsatisfied(&obligation);
                    }
                    Proof::Ambiguous => kept.push(obligation),
                }
            }
            kept.append(&mut self.obligations);
            self.obligations = kept;
            if !progress || self.obligations.is_empty() {
                break;
            }
            if self.obligations.len() > (count * 4) + 64 {
                break;
            }
        }
        if report {
            for obligation in std::mem::take(&mut self.obligations) {
                let ty = self.show(obligation.ty);
                self.error(
                    obligation.span,
                    super::SemaErrorKind::CannotInfer { what: format!("`{ty}`") },
                );
            }
        }
    }

    fn report_unsatisfied(&mut self, obligation: &Obligation) {
        let ty = self.show(obligation.ty);
        let resolved = self.infer.resolve_trait_ref(self.lower.db, &obligation.trait_ref);
        let trait_name = self.db().display_trait_ref(&resolved);
        if ty.contains("{error}") || trait_name.contains("{error}") {
            return;
        }
        self.error(obligation.span, super::SemaErrorKind::Unsatisfied { ty, trait_name });
    }

    /// Unifies on a copy of the bindings and keeps the result only if every
    /// step succeeds.
    pub(crate) fn probe(&mut self, f: impl FnOnce(&mut Self) -> bool) -> bool {
        let saved = self.infer.clone();
        if f(self) {
            true
        } else {
            self.infer = saved;
            false
        }
    }

    pub(crate) fn try_unify(&mut self, a: Ty, b: Ty) -> bool {
        self.probe(|this| {
            let (a, b) = (this.norm(a), this.norm(b));
            let db = &mut *this.lower.db;
            this.infer.unify(db, a, b)
        })
    }

    /// Follows bindings and normalizes a projection at the top of `ty`.
    pub(crate) fn norm(&mut self, ty: Ty) -> Ty {
        let ty = self.infer.shallow(self.lower.db, ty);
        let TyKind::Projection { base, name } = self.db().ty(ty).clone() else {
            return ty;
        };
        let base = self.norm(base);
        match self.project(base, name) {
            Some(value) => self.norm(value),
            None => self.db().intern_ty(TyKind::Projection { base, name }),
        }
    }

    /// The value of the associated type `base::name`, if it can be found.
    pub(crate) fn project(&mut self, base: Ty, name: Symbol) -> Option<Ty> {
        let text = self.db().name(name).to_string();
        match self.db().ty(base).clone() {
            TyKind::Optional(inner) if self.core.try_.is_some() => match text.as_str() {
                "Output" => return Some(inner),
                "Residual" => {
                    let never = self.db().intern_ty(TyKind::Never);
                    return Some(self.db().intern_ty(TyKind::Optional(never)));
                }
                _ => {}
            },
            TyKind::Fn { ret, .. } | TyKind::Closure { ret, .. } if text == "Output" => return Some(ret),
            TyKind::Infer(_) | TyKind::Error => return None,
            _ => {}
        }
        if matches!(
            self.db().ty(base),
            TyKind::Param(_) | TyKind::TraitSelf(_) | TyKind::Projection { .. } | TyKind::Dyn(_)
        ) {
            for (ety, etr) in self.env.clone() {
                if let Some(&(_, value)) = etr.bindings.iter().find(|(n, _)| *n == name)
                    && self.try_unify(ety, base)
                {
                    return Some(value);
                }
            }
            return None;
        }
        // A concrete type: search the impls headed by its constructor for a
        // constant `name` whose value is a type.
        let impls = self.db().all_impls();
        for &imp in impls.iter() {
            let header = self.db().impl_header(imp);
            if !same_head(self.db(), header.self_ty, base) {
                continue;
            }
            let member = {
                let package = self.db().def(imp).package;
                let items = self.db().package_items(package);
                items.defs.iter().copied().find(|&d| {
                    let data = self.lower.db.def(d);
                    data.parent == Some(imp) && data.kind == DefKind::Const && data.name == Some(name)
                })
            };
            let Some(member) = member else {
                continue;
            };
            let subst = self.fresh_subst(imp);
            let self_ty = self.db().subst_ty(header.self_ty, &subst);
            if !self.try_unify(self_ty, base) {
                continue;
            }
            let Ok(level) = self.db().const_level(member) else {
                return None;
            };
            if let Level::Type(value) = level.level {
                return Some(self.db().subst_ty(value, &subst));
            }
        }
        None
    }

    /// A substitution that maps every generic parameter of `owner` to a fresh
    /// inference variable.
    pub(crate) fn fresh_subst(&mut self, owner: DefId) -> Subst {
        let mut subst = Subst::default();
        self.extend_fresh(owner, &mut subst);
        subst
    }

    pub(crate) fn extend_fresh(&mut self, owner: DefId, subst: &mut Subst) -> Vec<GenericArg> {
        let generics = self.db().generics(owner);
        let mut args = Vec::with_capacity(generics.params.len());
        for (index, param) in generics.params.iter().enumerate() {
            let arg = match &param.kind {
                ParamKind::Type(_) => GenericArg::Type(self.infer.var(self.lower.db)),
                ParamKind::Const(ty) => {
                    let int = matches!(self.db().ty(*ty), TyKind::Int(_));
                    GenericArg::Const(self.infer.const_var(int))
                }
            };
            subst
                .vars
                .insert(ConstVar::Generic { owner, index: index as u32 }, arg.clone());
            args.push(arg);
        }
        args
    }

    /// The bounds and predicates of `owner`'s generics under `subst`, as
    /// obligations.
    pub(crate) fn require_generics(&mut self, owner: DefId, subst: &Subst, span: Span) {
        let generics = self.db().generics(owner);
        for (index, param) in generics.params.iter().enumerate() {
            if let ParamKind::Type(bounds) = &param.kind {
                let ty = self
                    .db()
                    .intern_ty(TyKind::Param(ConstVar::Generic { owner, index: index as u32 }));
                let ty = self.db().subst_ty(ty, subst);
                for bound in bounds {
                    let bound = self.db().subst_trait_ref(bound, subst);
                    self.obligation(ty, bound, span);
                }
            }
        }
        let preds = match self.db().def(owner).kind {
            DefKind::Fn => self.db().fn_sig(owner).preds.clone(),
            DefKind::Impl => self.db().impl_header(owner).preds.clone(),
            DefKind::Struct | DefKind::Union => self.db().adt(owner).preds.clone(),
            _ => Vec::new(),
        };
        for pred in preds {
            let ty = self.db().subst_ty(pred.ty, subst);
            for bound in &pred.bounds {
                let bound = self.db().subst_trait_ref(bound, subst);
                self.obligation(ty, bound, span);
            }
        }
    }

    /// Whether `ty` implements `trait_ref`. A `Yes` commits the unifications
    /// it made and may add obligations for the chosen impl's bounds.
    pub(crate) fn prove(&mut self, ty: Ty, trait_ref: &TraitRef, span: Span) -> Proof {
        let ty = self.norm(ty);
        let kind = self.db().ty(ty).clone();
        let def = trait_ref.def;
        let c = self.core;
        if matches!(kind, TyKind::Error) {
            return Proof::Yes;
        }
        if Some(def) == c.copy {
            return self.is_copy(ty, &mut Vec::new());
        }
        if Some(def) == c.discard {
            return self.is_discard(ty, &mut Vec::new());
        }
        match kind {
            TyKind::Infer(super::ty::InferTy::Var(_)) => return Proof::Ambiguous,
            TyKind::Infer(super::ty::InferTy::Int(_)) => {
                let all_ints = [
                    c.add, c.sub, c.mul, c.div, c.rem, c.bit_and, c.bit_or, c.bit_xor, c.bit_not, c.shl, c.shr, c.eq,
                    c.ord,
                ];
                return if all_ints.contains(&Some(def)) {
                    Proof::Yes
                } else if Some(def) == c.neg {
                    Proof::Ambiguous
                } else {
                    Proof::No
                };
            }
            TyKind::Infer(super::ty::InferTy::Float(_)) => {
                let floats = [c.add, c.sub, c.mul, c.div, c.rem, c.neg, c.eq, c.ord];
                return Proof::of(floats.contains(&Some(def)));
            }
            _ => {}
        }
        if let Some(proof) = self.builtin_proof(ty, trait_ref, span) {
            return proof;
        }
        if matches!(
            kind,
            TyKind::Param(_) | TyKind::TraitSelf(_) | TyKind::Projection { .. } | TyKind::Dyn(_)
        ) {
            let mut env = self.env.clone();
            if let TyKind::Dyn(bounds) = &kind {
                env = bounds.iter().map(|b| (ty, b.clone())).collect();
                elaborate(self.lower.db, &mut env);
            }
            for (ety, etr) in env {
                if etr.def != def {
                    continue;
                }
                let found = self.probe(|this| {
                    let db = &mut *this.lower.db;
                    if !this.infer.unify(db, ety, ty) || !this.infer.unify_args(db, &etr.args, &trait_ref.args) {
                        return false;
                    }
                    trait_ref.bindings.iter().all(|&(name, value)| {
                        match etr.bindings.iter().find(|(n, _)| *n == name) {
                            Some(&(_, bound)) => this.try_unify(bound, value),
                            None => {
                                let projected = this.lower.db.intern_ty(TyKind::Projection { base: ty, name });
                                this.try_unify(projected, value)
                            }
                        }
                    })
                });
                if found {
                    return Proof::Yes;
                }
            }
            return Proof::No;
        }
        self.prove_by_impl(ty, trait_ref, span)
    }

    fn prove_by_impl(&mut self, ty: Ty, trait_ref: &TraitRef, span: Span) -> Proof {
        let impls = self.db().trait_impls(trait_ref.def);
        let mut matching = Vec::new();
        for &imp in impls.impls.iter() {
            let header = self.db().impl_header(imp);
            let Some(impl_trait) = header.trait_ref.clone() else {
                continue;
            };
            if !same_head(self.db(), header.self_ty, ty) {
                continue;
            }
            let saved = self.infer.clone();
            let subst = self.fresh_subst(imp);
            let self_ty = self.db().subst_ty(header.self_ty, &subst);
            let impl_trait = self.db().subst_trait_ref(&impl_trait, &subst);
            let fits = {
                let db = &mut *self.lower.db;
                self.infer.unify(db, self_ty, ty) && self.infer.unify_args(db, &impl_trait.args, &trait_ref.args)
            };
            self.infer = saved;
            if fits {
                matching.push(imp);
            }
        }
        match matching.as_slice() {
            [] => Proof::No,
            [imp] => {
                let imp = *imp;
                let header = self.db().impl_header(imp);
                let subst = self.fresh_subst(imp);
                let self_ty = self.db().subst_ty(header.self_ty, &subst);
                let impl_trait = header.trait_ref.clone().expect("matched as a trait impl");
                let impl_trait = self.db().subst_trait_ref(&impl_trait, &subst);
                {
                    let db = &mut *self.lower.db;
                    self.infer.unify(db, self_ty, ty);
                    self.infer.unify_args(db, &impl_trait.args, &trait_ref.args);
                }
                for &(name, value) in &trait_ref.bindings {
                    let projected = self.db().intern_ty(TyKind::Projection { base: ty, name });
                    let projected = self.norm(projected);
                    if !self.try_unify(projected, value) {
                        return Proof::No;
                    }
                }
                self.require_generics(imp, &subst, span);
                Proof::Yes
            }
            _ => Proof::Ambiguous,
        }
    }

    /// The rules the compiler supplies: operators and comparisons on
    /// primitives, `Call` on functions and closures, and `Try` on `?T`.
    fn builtin_proof(&mut self, ty: Ty, trait_ref: &TraitRef, span: Span) -> Option<Proof> {
        let c = self.core;
        let def = Some(trait_ref.def);
        let kind = self.db().ty(ty).clone();
        let is_enum = match &kind {
            TyKind::Enum { .. } => true,
            TyKind::Adt { def, .. } => self.db().def(*def).kind == DefKind::Enum,
            _ => false,
        };
        if def == c.eq || def == c.ord {
            return match kind {
                TyKind::Int(_) | TyKind::Float(_) | TyKind::Char | TyKind::Bool => Some(Proof::Yes),
                _ if is_enum => Some(Proof::Yes),
                TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => {
                    if matches!(self.db().ty(inner), TyKind::Str) {
                        return Some(Proof::Yes);
                    }
                    let copy = self.is_copy(inner, &mut Vec::new());
                    let inner_proof = self.prove(inner, trait_ref, span);
                    Some(copy.and(inner_proof))
                }
                _ => None,
            };
        }
        let arith = [c.add, c.sub, c.mul, c.div, c.rem];
        let bits = [c.bit_and, c.bit_or, c.bit_xor, c.bit_not, c.shl, c.shr];
        match kind {
            TyKind::Int(int) => {
                if arith.contains(&def) || bits.contains(&def) {
                    return Some(Proof::Yes);
                }
                if def == c.neg {
                    return Some(Proof::of(int.signed()));
                }
            }
            TyKind::Float(_) => {
                if arith.contains(&def) || def == c.neg {
                    return Some(Proof::Yes);
                }
                if bits.contains(&def) {
                    return Some(Proof::No);
                }
            }
            TyKind::Fn { params, ret } | TyKind::Closure { params, ret, .. } if def == c.call => {
                let fields = params.iter().map(|&p| super::FieldTy { name: None, ty: p }).collect();
                let args_ty = self.db().intern_ty(TyKind::Struct(fields));
                let fits = self.probe(|this| {
                    let arg_ok = match trait_ref.args.first() {
                        Some(GenericArg::Type(arg)) => this.try_unify(*arg, args_ty),
                        _ => false,
                    };
                    arg_ok && trait_ref.bindings.iter().all(|&(_, value)| this.try_unify(value, ret))
                });
                return Some(Proof::of(fits));
            }
            TyKind::Optional(_) if def == c.try_ => {
                let fits = self.probe(|this| {
                    trait_ref
                        .bindings
                        .iter()
                        .all(|&(name, value)| match this.project(ty, name) {
                            Some(projected) => this.try_unify(projected, value),
                            None => false,
                        })
                });
                return Some(Proof::of(fits));
            }
            TyKind::Optional(_) if def == c.from_residual => {
                let never = self.db().intern_ty(TyKind::Never);
                let residual = self.db().intern_ty(TyKind::Optional(never));
                let fits = match trait_ref.args.first() {
                    Some(GenericArg::Type(arg)) => self.try_unify(*arg, residual),
                    _ => false,
                };
                return Some(Proof::of(fits));
            }
            _ => {}
        }
        None
    }

    /// Whether values of `ty` are copied rather than moved. `seen` holds the
    /// named types being checked, which are assumed `Copy` while they are.
    pub(crate) fn is_copy(&mut self, ty: Ty, seen: &mut Vec<Ty>) -> Proof {
        let ty = self.norm(ty);
        match self.db().ty(ty).clone() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Void
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Enum { .. }
            | TyKind::Ref(_)
            | TyKind::RefMut(_)
            | TyKind::RefStatic(_)
            | TyKind::Raw(_)
            | TyKind::Fn { .. }
            | TyKind::Type(_)
            | TyKind::Error => Proof::Yes,
            TyKind::Infer(super::ty::InferTy::Var(_)) => Proof::Ambiguous,
            TyKind::Infer(_) => Proof::Yes,
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(_) | TyKind::Owned(_) | TyKind::Intrinsic { .. } => Proof::No,
            TyKind::Optional(inner) | TyKind::Array(inner, _) => self.is_copy(inner, seen),
            TyKind::Struct(fields) | TyKind::Union(fields) => {
                let mut proof = Proof::Yes;
                for field in fields {
                    proof = proof.and(self.is_copy(field.ty, seen));
                }
                proof
            }
            TyKind::Closure { captures, .. } => {
                let mut proof = Proof::Yes;
                for capture in captures {
                    proof = proof.and(self.is_copy(capture, seen));
                }
                proof
            }
            TyKind::Adt { def, args } => {
                if seen.contains(&ty) {
                    return Proof::Yes;
                }
                let adt = self.db().adt(def);
                if adt.kind == AdtKind::Enum {
                    return Proof::Yes;
                }
                if adt.linear {
                    return Proof::No;
                }
                seen.push(ty);
                let subst = self.adt_subst(def, &args);
                let mut proof = Proof::Yes;
                for field in &adt.fields {
                    let field_ty = self.db().subst_ty(field.ty, &subst);
                    proof = proof.and(self.is_copy(field_ty, seen));
                }
                seen.pop();
                proof
            }
            TyKind::Param(_) | TyKind::TraitSelf(_) | TyKind::Projection { .. } => self.env_has(ty, self.core.copy),
        }
    }

    /// Whether values of `ty` may go out of scope unconsumed, which is every
    /// type that is not linear.
    pub(crate) fn is_discard(&mut self, ty: Ty, seen: &mut Vec<Ty>) -> Proof {
        let ty = self.norm(ty);
        match self.db().ty(ty).clone() {
            TyKind::Infer(super::ty::InferTy::Var(_)) => Proof::Ambiguous,
            TyKind::Owned(inner) | TyKind::Optional(inner) | TyKind::Array(inner, _) | TyKind::Slice(inner) => {
                self.is_discard(inner, seen)
            }
            TyKind::Intrinsic { args, .. } => {
                let mut proof = Proof::Yes;
                for arg in args {
                    proof = proof.and(self.is_discard(arg, seen));
                }
                proof
            }
            TyKind::Struct(fields) | TyKind::Union(fields) => {
                let mut proof = Proof::Yes;
                for field in fields {
                    proof = proof.and(self.is_discard(field.ty, seen));
                }
                proof
            }
            TyKind::Closure { captures, .. } => {
                let mut proof = Proof::Yes;
                for capture in captures {
                    proof = proof.and(self.is_discard(capture, seen));
                }
                proof
            }
            TyKind::Dyn(bounds) => Proof::of(!bounds.iter().any(|b| Some(b.def) == self.core.destroy)),
            TyKind::Adt { def, args } => {
                if seen.contains(&ty) {
                    return Proof::Yes;
                }
                let adt = self.db().adt(def);
                if adt.linear {
                    return Proof::No;
                }
                seen.push(ty);
                let subst = self.adt_subst(def, &args);
                let mut proof = Proof::Yes;
                for field in &adt.fields {
                    let field_ty = self.db().subst_ty(field.ty, &subst);
                    proof = proof.and(self.is_discard(field_ty, seen));
                }
                seen.pop();
                proof
            }
            TyKind::Param(_) | TyKind::TraitSelf(_) | TyKind::Projection { .. } => self.env_has(ty, self.core.discard),
            _ => Proof::Yes,
        }
    }

    /// Whether the environment bounds `ty` by the core trait `trait_def`.
    fn env_has(&mut self, ty: Ty, trait_def: Option<DefId>) -> Proof {
        let Some(trait_def) = trait_def else {
            return Proof::No;
        };
        let found = self
            .env
            .clone()
            .into_iter()
            .any(|(ety, etr)| etr.def == trait_def && ety == ty);
        Proof::of(found)
    }

    /// The substitution of a named type's parameters by `args`.
    pub(crate) fn adt_subst(&mut self, def: DefId, args: &[GenericArg]) -> Subst {
        let mut subst = Subst::default();
        for (index, arg) in args.iter().enumerate() {
            subst
                .vars
                .insert(ConstVar::Generic { owner: def, index: index as u32 }, arg.clone());
        }
        subst
    }

    /// Whether a trait can be used in `any(...)`: every method takes its
    /// receiver first as `&Self`, `&mut Self` or `*Self`, has no generic or
    /// comptime parameters, and mentions `Self` nowhere else, and the trait
    /// has no associated constants. `Call` is allowed with its `Output` fixed.
    pub(crate) fn object_safe(&mut self, trait_def: DefId) -> bool {
        let info = self.db().trait_def(trait_def);
        if Some(trait_def) == self.core.call {
            return true;
        }
        if !info.consts.is_empty() {
            return false;
        }
        let self_ty = self.db().intern_ty(TyKind::TraitSelf(trait_def));
        for &(_, method) in &info.methods {
            if !self.db().generics(method).params.is_empty() {
                return false;
            }
            let sig = self.db().fn_sig(method);
            let Some(first) = sig.params.first() else {
                return false;
            };
            let receiver_ok = match self.db().ty(first.ty) {
                TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::Owned(inner) => *inner == self_ty,
                _ => false,
            };
            if !receiver_ok || sig.params.iter().any(|p| p.comptime) {
                return false;
            }
            let rest: Vec<Ty> = sig.params[1..]
                .iter()
                .map(|p| p.ty)
                .chain(std::iter::once(sig.ret))
                .collect();
            if rest.into_iter().any(|t| mentions_self(self.lower.db, t, self_ty)) {
                return false;
            }
        }
        true
    }
}

fn mentions_self(db: &mut Db, ty: Ty, self_ty: Ty) -> bool {
    struct Finder {
        self_ty: Ty,
        found: bool,
    }
    impl super::ty::TyFolder for Finder {
        fn ty(&mut self, _db: &mut Db, ty: Ty) -> Option<Ty> {
            if ty == self.self_ty {
                self.found = true;
            }
            None
        }
    }
    let mut finder = Finder { self_ty, found: false };
    db.fold_ty(ty, &mut finder);
    finder.found
}

/// The integer type a range of `char` or an integer type is over, used for
/// exhaustiveness and `for`.
pub(crate) fn int_domain(kind: &TyKind) -> Option<(i128, i128)> {
    match kind {
        TyKind::Int(int) => Some((IntTy::min(*int), IntTy::max(*int))),
        TyKind::Char => Some((0, 0x10FFFF)),
        _ => None,
    }
}

pub(crate) fn default_int(db: &mut Db) -> Ty {
    db.intern_ty(TyKind::Int(IntTy::I64))
}
