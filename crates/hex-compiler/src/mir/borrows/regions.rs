//! The variables of the borrow check, and the types that have them.
//!
//! A region is a variable for an origin: at each point of the body it stands for
//! a set of loans. Each origin in the type of a local is a region of its own.
//! The origins of the signature are regions too, whose loans the caller knows
//! and the body does not (`Kind::Outer`).

use hex_syntax::{fx::HashMap, list::List};

use crate::{
    db::Db,
    mir::{LocalId, Step},
    resolve::DefId,
    types::{
        carried, implied,
        items::{Fact, ParamKind},
        kinds,
        subst::{Subst, mentions},
        traits::{self, Env},
        ty::{Arg, Bounds, ClosureId, Field, Fold, GenericId, Origin, OriginPart, TyId, TyKind, Types, fold_kind},
        variance,
    },
};

pub type Region = u32;

/// The region of `'static`, which holds no loans.
pub const STATIC: Region = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// It is the same at every point, and lives past the end of the body.
    Outer(Outer),
    /// In the type of this local.
    Local(LocalId),
    /// It is used in one statement alone, as an origin of a function that is
    /// called.
    Temp,
    /// An origin of a parameter of a function type, for any call: only what it
    /// is given may be in it.
    Any,
}

/// What an outer region stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outer {
    Static,
    /// An origin that the signature names.
    Part(OriginPart),
    /// Every origin in a type that is not known here.
    Hidden(TyId),
    /// All that is in any of these regions, for a result that may borrow from
    /// each of the origins of a parameter (spec 10.8.5).
    Either(Origin),
    /// An origin of the closure whose body it is, by its place in the type.
    Own(u32),
    /// The borrow through which the closure is called.
    Closure,
    /// One that a closure of another body needs, by its place in what that needs. It
    /// is known there, and stands here only for itself.
    Foreign(ClosureId, u32),
}

/// Whose signature the origins of parameters are of, as `'w.players` or one that
/// is not written.
#[derive(Debug)]
pub enum Scope {
    /// None: they are of the body, where each is found out.
    Body,
    /// The signature of the body that is checked. They are outer regions.
    Own,
    /// The signature of a function that is called, with the regions that it has
    /// for this call.
    Call(Vec<(OriginPart, Region)>),
}

/// The regions of one body.
pub struct Regions<'a> {
    pub db: &'a mut Db,
    pub env: Env,
    pub kinds: Vec<Kind>,
    outer: HashMap<Outer, Region>,
    /// Origins that are part of another: `'x.f` with the parameter, the fields
    /// that lead to it behind the reference, and its region.
    pub parts: Vec<(u32, Vec<u32>, Region)>,
    /// What the declaration states: that the first holds no loan that is not in
    /// the second.
    pub facts: Vec<(Region, Region)>,
    /// What a type with only named origins is with regions.
    settled: HashMap<TyId, TyId>,
    /// Whether an origin that is new is of a local or of a statement.
    pub next: Kind,
    pub scope: Scope,
    plain: HashMap<DefId, Vec<bool>>,
}

impl<'a> Regions<'a> {
    pub fn new(db: &'a mut Db, env: Env) -> Regions<'a> {
        let mut regions = Regions {
            db,
            env,
            kinds: Vec::new(),
            outer: HashMap::default(),
            parts: Vec::new(),
            facts: Vec::new(),
            settled: HashMap::default(),
            next: Kind::Temp,
            scope: Scope::Body,
            plain: HashMap::default(),
        };
        regions.outer(Outer::Static);
        regions
    }

    pub fn outer(&mut self, outer: Outer) -> Region {
        if let Some(&region) = self.outer.get(&outer) {
            return region;
        }
        let region = self.add(Kind::Outer(outer));
        self.outer.insert(outer, region);
        region
    }

    /// The regions that a loan goes to when it goes to `origin`. One of these is
    /// enough where the declaration names several, so they are one region then.
    pub fn goes_to(&mut self, origin: Origin) -> Vec<Region> {
        let mut to = Vec::with_capacity(origin.len());
        self.each(origin, &mut |region| to.push(region));
        let is_outer = |&region: &Region| matches!(self.kinds[region as usize], Kind::Outer(_));
        if (to.len() < 2) || !to.iter().all(is_outer) {
            return to;
        }
        let parts: Vec<OriginPart> = to.iter().map(|&region| OriginPart::Region(region)).collect();
        let whole = self.db.types.list_of(&parts);
        let is_new = !self.outer.contains_key(&Outer::Either(whole));
        let either = self.outer(Outer::Either(whole));
        if is_new {
            self.facts.extend(to.into_iter().map(|region| (region, either)));
        }
        vec![either]
    }

    pub fn add(&mut self, kind: Kind) -> Region {
        self.kinds.push(kind);
        (self.kinds.len() - 1) as Region
    }

    pub fn origin(&mut self, region: Region) -> Origin {
        self.db.types.list_of(&[OriginPart::Region(region)])
    }

    /// `ty` with a region for each origin: a new one of the kind `next` for one
    /// that is missing.
    pub fn settle(&mut self, ty: TyId) -> TyId {
        let is_known = |types: &Types, ty: TyId| !types.has_origins(Arg::Ty(ty)) && !types.has_slots(Arg::Ty(ty));
        if is_known(&self.db.types, ty) {
            return ty;
        }
        let is_call = matches!(self.scope, Scope::Call(_));
        if let Some(&settled) = self.settled.get(&ty).filter(|_| !is_call) {
            return settled;
        }
        let settled = Settle { regions: self, inside: 0 }.fold_ty(ty);
        if !is_call && !self.db.types.has_slots(Arg::Ty(ty)) {
            self.settled.insert(ty, settled);
        }
        settled
    }

    pub fn settle_arg(&mut self, arg: Arg) -> Arg {
        Settle { regions: self, inside: 0 }.fold_arg(arg)
    }

    /// The region of a part of an origin of the declaration.
    fn named(&mut self, part: OriginPart) -> Region {
        match part {
            OriginPart::Region(region) => region,
            OriginPart::Static => STATIC,
            OriginPart::Erased => self.add(self.next),
            OriginPart::Fresh { .. } | OriginPart::Place { .. } if let Scope::Call(regions) = &mut self.scope => {
                if let Some(&(_, region)) = regions.iter().find(|&&(own, _)| own == part) {
                    return region;
                }
                let region = self.kinds.len() as Region;
                self.kinds.push(Kind::Temp);
                regions.push((part, region));
                region
            }
            part => self.outer(Outer::Part(part)),
        }
    }

    /// Calls `f` with each region of `origin`, which has only those.
    pub fn each(&mut self, origin: Origin, f: &mut dyn FnMut(Region)) {
        for index in 0..origin.len() {
            let part = self.db.types.at(origin, index);
            f(self.named(part));
        }
    }

    /// Every region in `ty`, and that of each type in it which is not known.
    pub fn regions_in(&mut self, ty: TyId, out: &mut Vec<Region>) {
        let kind = self.db.types.kind(ty);
        match kind {
            TyKind::Param(_) => out.push(self.outer(Outer::Hidden(ty))),
            TyKind::Assoc { .. } | TyKind::Call { .. } => {
                let erased = self.db.types.erase(ty);
                out.push(self.outer(Outer::Hidden(erased)));
            }
            _ => {}
        }
        let mut parts = Vec::new();
        self.db.types.each_part(kind, &mut |part| parts.push(part));
        for part in parts {
            match part {
                Arg::Ty(part) => self.regions_in(part, out),
                Arg::Origin(origin) => {
                    for index in 0..origin.len() {
                        let part = self.db.types.at(origin, index);
                        // One that a function type has as its own names no loan.
                        if !matches!(part, OriginPart::Fresh { .. } | OriginPart::Place { .. }) {
                            out.push(self.named(part));
                        }
                    }
                }
                Arg::Value(_) => {}
            }
        }
    }

    // ---------------------------------------------------------------------
    // Places

    /// The type of the part of a place of the type `ty` at `step`.
    pub fn part_ty(&mut self, ty: TyId, step: Step) -> TyId {
        let found = match (step, self.db.types.kind(ty)) {
            (Step::Field(index) | Step::Payload(index), _) => {
                kinds::held_by_value(self.db, self.env, ty)[index as usize]
            }
            (Step::Deref, TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to)) => to,
            (Step::Index(_) | Step::FromStart(_) | Step::FromEnd { .. }, _) => self.elem(ty),
            (Step::Range { .. } | Step::Middle { .. }, TyKind::Str) => ty,
            (Step::Range { .. } | Step::Middle { .. }, _) => {
                let elem = self.elem(ty);
                self.db.types.intern(TyKind::Slice(elem))
            }
            _ => ty,
        };
        self.settle(found)
    }

    fn elem(&mut self, ty: TyId) -> TyId {
        match self.db.types.kind(ty) {
            TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Simd(elem, _) => elem,
            _ => ty,
        }
    }

    // ---------------------------------------------------------------------
    // What a type states

    /// Calls `f` with each pair of regions of which the first may hold no loan
    /// that is not in the second, for `ty` to be well-formed (spec 10.9.5).
    pub fn well_formed(&mut self, ty: TyId, f: &mut dyn FnMut(Region, Region)) {
        // What a parameter borrows does not show.
        if !self.db.types.has_origins(Arg::Ty(ty)) && !self.db.types.has_params(Arg::Ty(ty)) {
            return;
        }
        let kind = self.db.types.kind(ty);
        match kind {
            TyKind::Ref { origin, to, .. } => {
                let mut inner = Vec::new();
                self.regions_in(to, &mut inner);
                self.outlives(&inner, origin, f);
                self.well_formed(to, f);
                return;
            }
            // Its signature is checked where it is called.
            TyKind::Fn { .. } => return,
            TyKind::Named { def, args } => {
                let subst = Subst::of(def, args);
                self.declared(def, &subst, f);
                for &(inner, outlived) in implied::of(self.db, def).iter() {
                    let inner = self.regions_of_arg(Arg::Ty(inner), &subst);
                    let outlived = subst.apply_origin(self.db, self.env, outlived);
                    self.outlives(&inner, outlived, f);
                }
            }
            _ => {}
        }
        let mut parts = Vec::new();
        self.db.types.each_part(kind, &mut |part| parts.push(part));
        for part in parts {
            if let Arg::Ty(part) = part {
                self.well_formed(part, f);
            }
        }
    }

    /// Each of `inner` outlives `origin`.
    pub fn outlives(&mut self, inner: &[Region], origin: Origin, f: &mut dyn FnMut(Region, Region)) {
        let mut outer = Vec::new();
        self.each(origin, &mut |region| outer.push(region));
        for &inner in inner {
            outer.iter().for_each(|&outer| f(inner, outer));
        }
    }

    /// What the parameters of `def` state of origins, for the arguments that
    /// `subst` gives them.
    pub fn declared(&mut self, def: DefId, subst: &Subst, f: &mut dyn FnMut(Region, Region)) {
        let generics = self.db.generics(def);
        for (index, param) in generics.params.iter().enumerate() {
            let outlived = match param.kind {
                ParamKind::Type(bounds) => self.outlived_by(bounds),
                ParamKind::Origin { outlives } => outlives,
                ParamKind::Value(_) => List::EMPTY,
            };
            if outlived.is_empty() {
                continue;
            }
            let own = self.db.identity_args(def);
            let own = self.db.types.at(own, index);
            let inner = self.regions_of_arg(own, subst);
            let outlived = subst.apply_origin(self.db, self.env, outlived);
            self.outlives(&inner, outlived, f);
        }
        for fact in &generics.facts {
            let (inner, outlived) = match *fact {
                Fact::Bound { assoc, bounds } => (Arg::Ty(assoc), self.outlived_by(bounds)),
                Fact::Outlives { origin, outlived } => (Arg::Origin(origin), outlived),
                Fact::Equal { .. } => continue,
            };
            if !outlived.is_empty() {
                let inner = self.regions_of_arg(inner, subst);
                let outlived = subst.apply_origin(self.db, self.env, outlived);
                self.outlives(&inner, outlived, f);
            }
        }
    }

    fn regions_of_arg(&mut self, arg: Arg, subst: &Subst) -> Vec<Region> {
        let arg = subst.arg(self.db, self.env, arg);
        let mut out = Vec::new();
        match self.settle_arg(arg) {
            Arg::Ty(ty) => self.regions_in(ty, &mut out),
            Arg::Origin(origin) => self.each(origin, &mut |region| out.push(region)),
            Arg::Value(_) => {}
        }
        out
    }

    /// What a type with these bounds outlives, by itself or by one of the
    /// traits; empty for nothing.
    fn outlived_by(&mut self, bounds: Bounds) -> Origin {
        if !bounds.outlives.is_empty() {
            return bounds.outlives;
        }
        for index in 0..bounds.traits.len() {
            let id = self.db.types.at(bounds.traits, index);
            let trait_ref = self.db.types.trait_ref(id);
            let outlives = self.db.trait_item(trait_ref.def).outlives;
            if !outlives.is_empty() {
                return outlives;
            }
        }
        List::EMPTY
    }

    /// Whether the declaration states that every loan in `inner` is in `outer`.
    pub fn is_known(&self, inner: Region, outer: Region) -> bool {
        let mut seen = vec![inner];
        let mut next = 0;
        while let Some(&region) = seen.get(next) {
            if (region == outer) || (region == STATIC) {
                return true;
            }
            for &(a, b) in &self.facts {
                if (a == region) && !seen.contains(&b) {
                    seen.push(b);
                }
            }
            next += 1;
        }
        false
    }

    // ---------------------------------------------------------------------
    // Drops

    /// The regions that dropping a value of the type `ty` uses (spec 10.16.2).
    pub fn dropped(&mut self, ty: TyId, seen: &mut Vec<TyId>, out: &mut Vec<Region>) {
        let kind = self.db.types.kind(ty);
        match kind {
            TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Fn { .. } | TyKind::FnDef { .. } => return,
            TyKind::Own(to) => return self.dropped(to, seen, out),
            TyKind::Any { .. } | TyKind::Opaque { .. } | TyKind::Assoc { .. } | TyKind::Call { .. } => {
                return self.regions_in(ty, out);
            }
            _ => {}
        }
        if !self.db.types.has_origins(Arg::Ty(ty)) || seen.contains(&ty) {
            return;
        }
        seen.push(ty);
        if let TyKind::Named { def, args } = kind
            && self.has_drop(ty)
        {
            let plain = self.plain(def);
            for (index, is_plain) in plain.into_iter().enumerate().take(args.len()) {
                match self.db.types.at(args, index) {
                    Arg::Ty(arg) if is_plain => self.dropped(arg, seen, out),
                    Arg::Ty(arg) => self.regions_in(arg, out),
                    Arg::Origin(origin) => self.each(origin, &mut |region| out.push(region)),
                    Arg::Value(_) => {}
                }
            }
        }
        for part in kinds::held_by_value(self.db, self.env, ty) {
            let part = self.settle(part);
            self.dropped(part, seen, out);
        }
    }

    /// Whether `ty` has a `drop` of its own.
    pub fn has_drop(&mut self, ty: TyId) -> bool {
        let TyKind::Named { def, .. } = self.db.types.kind(ty) else { return false };
        let drop = self.db.core_def("Drop");
        drop.is_some_and(|drop| traits::impl_for(self.db, drop, def).is_some())
    }

    /// Whether each parameter of the type `def` is one that code which has a
    /// value of it can only move, store, and drop (spec 10.16.3).
    fn plain(&mut self, def: DefId) -> Vec<bool> {
        if let Some(plain) = self.plain.get(&def) {
            return plain.clone();
        }
        let generics = self.db.generics(def);
        let holds_code = self.holds_code(def, &mut Vec::new());
        let mut plain = Vec::with_capacity(generics.params.len());
        for (index, param) in generics.params.iter().enumerate() {
            let ParamKind::Type(bounds) = param.kind else {
                plain.push(false);
                continue;
            };
            let traits = self.db.types.list(bounds.traits).to_vec();
            let is_dull = |db: &Db, id| {
                let def = db.types.trait_ref(id).def;
                matches!(db.core_name(def), Some("Sized" | "Copy" | "Send" | "Sync" | "Bits"))
            };
            let is_own = |param: GenericId| (param.owner == def) && (param.index as usize == index);
            let is_named_in = |db: &Db, arg: Arg| mentions(&db.types, arg, &is_own);
            let is_named = |db: &Db, bounds: Bounds| {
                db.types.list(bounds.traits).iter().any(|&id| {
                    let trait_ref = db.types.trait_ref(id);
                    let args = db.types.list(trait_ref.args).iter().copied();
                    let fixed = db.types.list(trait_ref.fixed).iter().map(|&(_, arg)| arg);
                    args.chain(fixed).any(|arg| is_named_in(db, arg))
                })
            };
            let in_bounds = generics.params.iter().any(|other| match other.kind {
                ParamKind::Type(bounds) => is_named(self.db, bounds),
                _ => false,
            });
            let in_facts = generics.facts.iter().any(|fact| match *fact {
                Fact::Bound { assoc, bounds } => is_named_in(self.db, Arg::Ty(assoc)) || is_named(self.db, bounds),
                Fact::Equal { assoc, to } => [assoc, to].into_iter().any(|ty| is_named_in(self.db, Arg::Ty(ty))),
                Fact::Outlives { .. } => false,
            });
            let is_elsewhere = in_bounds || in_facts;
            plain.push(!holds_code && !is_elsewhere && traits.into_iter().all(|id| is_dull(self.db, id)));
        }
        self.plain.insert(def, plain.clone());
        plain
    }

    /// Whether a value of the type `def` may hold a function value or an
    /// `any(...)`, but for one in an argument.
    fn holds_code(&mut self, def: DefId, seen: &mut Vec<DefId>) -> bool {
        if seen.contains(&def) {
            return false;
        }
        seen.push(def);
        let mut left: Vec<TyId> = self.db.fields(def).fields.iter().map(|field| field.ty).collect();
        while let Some(ty) = left.pop() {
            let kind = self.db.types.kind(ty);
            match kind {
                TyKind::Fn { .. } | TyKind::Any { .. } => return true,
                // It may be either, once it is computed.
                TyKind::Call { .. } => return true,
                TyKind::Named { def, .. } if self.holds_code(def, seen) => return true,
                _ => {}
            }
            self.db.types.each_part(kind, &mut |part| {
                if let Arg::Ty(part) = part {
                    left.push(part);
                }
            });
        }
        false
    }

    // ---------------------------------------------------------------------
    // Variance

    /// Marks in `fixed` each region that is in `ty` where its loans may not
    /// grow, so that what flows into it later was always meant to be there.
    pub fn mark_fixed(&mut self, ty: TyId, is_fixed: bool, fixed: &mut Vec<bool>) {
        if !self.db.types.has_origins(Arg::Ty(ty)) {
            return;
        }
        let kind = self.db.types.kind(ty);
        for (part, is_fixed_part) in self.varied(kind) {
            let is_fixed = is_fixed || is_fixed_part;
            match part {
                Arg::Ty(part) => self.mark_fixed(part, is_fixed, fixed),
                Arg::Origin(origin) if is_fixed => {
                    for &part in self.db.types.list(origin) {
                        if let OriginPart::Region(region) = part {
                            fixed[region as usize] = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// The parts of a type, and whether each is invariant in it.
    pub fn varied(&mut self, kind: TyKind) -> Vec<(Arg, bool)> {
        let mut parts = Vec::new();
        self.db.types.each_part(kind, &mut |part| parts.push((part, false)));
        if let TyKind::Named { def, .. } = kind {
            let fixed = variance::of(self.db, def);
            for (part, &is_fixed) in parts.iter_mut().zip(fixed.iter()) {
                part.1 = is_fixed;
            }
        } else {
            for (index, part) in parts.iter_mut().enumerate() {
                part.1 = variance::is_fixed_in(self.db, kind, index);
            }
        }
        parts
    }

    // ---------------------------------------------------------------------
    // Origins that are part of another

    /// The fields at `path` in the struct `ty`, by index.
    pub fn path(&mut self, ty: TyId, path: List<Field>) -> Vec<u32> {
        let mut ty = ty;
        let mut out = Vec::with_capacity(path.len());
        for name in self.db.types.list(path).to_vec() {
            let Some((index, next)) = kinds::field_of(self.db, self.env, ty, name) else { break };
            out.push(index);
            ty = next;
        }
        out
    }
}

/// Gives each origin its region.
struct Settle<'r, 'a> {
    regions: &'r mut Regions<'a>,
    inside: u32,
}

impl Fold for Settle<'_, '_> {
    fn types(&mut self) -> &mut Types {
        &mut self.regions.db.types
    }

    fn enter(&mut self, by: i32) {
        self.inside = self.inside.wrapping_add_signed(by);
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let types = &self.regions.db.types;
        if !types.has_origins(Arg::Ty(ty)) && !types.has_slots(Arg::Ty(ty)) {
            return ty;
        }
        let kind = match types.kind(ty) {
            // In a signature, what a `some(...)` says of the parameters is known.
            TyKind::Opaque { def, index, args }
                if !matches!(self.regions.scope, Scope::Body) && types.carried(args).is_none() =>
            {
                let mut args = types.list(args).to_vec();
                args.iter_mut().for_each(|arg| *arg = self.fold_arg(*arg));
                let mut origins = Vec::new();
                for part in carried::opaque_parts(self.regions.db, def, index) {
                    let region = self.regions.named(part);
                    origins.push(Arg::Origin(self.regions.origin(region)));
                }
                if !origins.is_empty() {
                    let types = &mut self.regions.db.types;
                    let origins = types.list_of(&origins);
                    args.push(Arg::Ty(types.intern(TyKind::Carried(origins))));
                }
                TyKind::Opaque {
                    def,
                    index,
                    args: self.regions.db.types.list_of(&args),
                }
            }
            // It has origins that do not show.
            TyKind::Closure { args, .. } | TyKind::Opaque { args, .. }
                if types.has_slots(Arg::Ty(ty)) && types.carried(args).is_none() =>
            {
                let Regions { db, kinds, next, .. } = &mut *self.regions;
                let ty = carried::liven(db, ty, &mut |types| {
                    kinds.push(*next);
                    types.list_of(&[OriginPart::Region((kinds.len() - 1) as Region)])
                });
                let kind = self.regions.db.types.kind(ty);
                fold_kind(self, kind)
            }
            kind => fold_kind(self, kind),
        };
        self.regions.db.types.intern(kind)
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        let mut parts = self.regions.db.types.list(origin).to_vec();
        for part in &mut parts {
            let is_own = match *part {
                OriginPart::Fresh { param, .. } if param == OriginPart::HEADER => false,
                OriginPart::Fresh { depth, .. } | OriginPart::Place { depth, .. } => depth < self.inside,
                _ => false,
            };
            if !is_own {
                *part = OriginPart::Region(self.regions.named(*part));
            }
        }
        self.regions.db.types.origin(parts)
    }
}
