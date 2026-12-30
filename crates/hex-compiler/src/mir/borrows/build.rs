//! What each statement of a body does to its regions: the constraints between
//! them, the loans it makes, and the regions it uses.

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    index::Idx,
    list::List,
};

use super::{
    Needs,
    flow::{Event, Events, Graph, Liveness, Point},
    regions::{Kind, Outer, Region, Regions, STATIC, Scope},
};
use crate::{
    bodies::tree::{Body as Tree, FnRef, Later},
    made::Made,
    mir::{
        AsmBind, Body, Callee, ConstKind, ConstSlot, Exit, LocalId, Operand, Owner, Part, PlaceId, Step, Stmt, Value,
    },
    resolve::{DefId, DefKind},
    types::{
        carried,
        closures::{self, CallKind},
        impls,
        items::{Fact, ParamKind},
        kinds,
        subst::Subst,
        traits::{self, Answer, Source},
        ty::{Arg, Bounds, ClosureId, Field, Origin, OriginPart, TraitRef, TyId, TyKind, Types},
    },
};

/// A place that is borrowed. It may be one that no statement names, as the part
/// that a result borrows of what a call is given.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Way {
    pub root: LocalId,
    pub steps: Vec<Step>,
    /// The type of the root, and after each step.
    pub tys: Vec<TyId>,
}

#[derive(Clone, Debug)]
pub struct Loan {
    pub mutable: bool,
    pub way: Way,
    pub region: Region,
    pub point: Point,
}

/// What a declaration without a body has to keep to.
#[derive(Clone, Copy, Debug)]
pub enum Rule {
    /// The type or trait `def` is written with `args`.
    Args { def: DefId, args: List<Arg> },
    /// The type implements the trait.
    Trait { self_ty: TyId, trait_ref: TraitRef },
    /// The type is given to a constant that has `bounds`.
    Value { ty: TyId, bounds: Bounds },
}

pub struct Builder<'b, 'a> {
    pub regions: Regions<'a>,
    pub body: &'b Body,
    tree: &'b Tree,
    pub graph: Graph,
    pub loans: Vec<Loan>,
    /// The type of each local, with its regions.
    tys: Vec<TyId>,
    /// The regions of each local, from the first up to and without the second.
    of_local: Vec<(Region, Region)>,
    /// The type of each place that is asked for.
    place_tys: Vec<Option<TyId>>,
    /// The declared type of the result, with the origins of the signature.
    ret: TyId,
    needs: &'b HashMap<ClosureId, Rc<Needs>>,
    /// The locals that refer to a thread-local static, which only the call that
    /// is given one may use (spec 10.24.7).
    of_thread: HashSet<LocalId>,
    /// Whether something was mixed (`Builder::mix`).
    mixed: bool,
    /// The point that is being built.
    now: Point,
}

impl<'b, 'a> Builder<'b, 'a> {
    pub fn new(
        regions: Regions<'a>,
        body: &'b Body,
        tree: &'b Tree,
        needs: &'b HashMap<ClosureId, Rc<Needs>>,
    ) -> Builder<'b, 'a> {
        let void = regions.db.types.intern(TyKind::Void);
        let mut builder = Builder {
            regions,
            body,
            tree,
            graph: Graph::default(),
            loans: Vec::new(),
            tys: Vec::with_capacity(body.locals.len()),
            of_local: Vec::with_capacity(body.locals.len()),
            place_tys: vec![None; body.places.len()],
            ret: void,
            needs,
            of_thread: HashSet::default(),
            mixed: false,
            now: 0,
        };
        builder.graph.number(body);
        builder.locals();
        builder
    }

    /// Gives each local its type. Those of the parameters are the declared ones,
    /// so what they borrow from is outside.
    fn locals(&mut self) {
        self.regions.scope = Scope::Own;
        let params = self.signature();
        self.regions.scope = Scope::Body;
        for index in 0..self.body.locals.len() {
            let local = LocalId::from_index(index);
            let data = self.body[local];
            let start = self.regions.kinds.len() as Region;
            let ty = match index.checked_sub(1).and_then(|index| params.get(index)) {
                Some(&param) => param,
                None => {
                    self.regions.next = Kind::Local(local);
                    let ty = self.body.tables[data.declared.unwrap_or(data.ty)];
                    let ty = self.regions.settle(ty);
                    self.regions.next = Kind::Temp;
                    ty
                }
            };
            self.of_local.push((start, self.regions.kinds.len() as Region));
            self.tys.push(ty);
        }
    }

    /// The types of the parameters, whose origins are outer regions. What the
    /// declaration states of those is in `facts` from here on.
    fn signature(&mut self) -> Vec<TyId> {
        let mut params = Vec::new();
        match self.body.owner {
            Owner::Def(def) if self.regions.db.def(def).kind == DefKind::Fn => {
                self.origins_of_parts();
                for &(_, ty) in &self.tree.params {
                    params.push(self.regions.settle(ty));
                }
                self.ret = self.regions.settle(self.tree.ret);
                self.stated(def);
            }
            Owner::Closure(id) => {
                let env = self.body.tables[self.body[LocalId::from_index(1)].ty];
                let (reference, own) = match self.regions.db.types.kind(env) {
                    TyKind::Ref { mutable, to, .. } => (Some(mutable), to),
                    _ => (None, env),
                };
                let mut count = 0;
                let Regions { db, .. } = &mut self.regions;
                let own = carried::liven(db, own, &mut |types| {
                    count += 1;
                    types.list_of(&[OriginPart::Region(u32::MAX - count)])
                });
                // The regions are made now that their number is known.
                let mut outer = Vec::with_capacity(count as usize);
                for index in 0..count {
                    outer.push(self.regions.outer(Outer::Own(index)));
                }
                let own = self.renamed(own, &|region| {
                    let index = u32::MAX - region;
                    outer[(index - 1) as usize]
                });
                let TyKind::Closure { args, .. } = self.regions.db.types.kind(own) else {
                    unreachable!("a closure is called with itself");
                };
                let (inputs, ret) = closures::signature(self.regions.db, self.regions.env, id, args);
                let env = match reference {
                    Some(mutable) => {
                        let region = self.regions.outer(Outer::Closure);
                        let origin = self.regions.origin(region);
                        self.regions.db.types.intern(TyKind::Ref { mutable, origin, to: own })
                    }
                    None => own,
                };
                params.push(env);
                for ty in self.regions.db.types.list(inputs).to_vec() {
                    params.push(self.regions.settle(ty));
                }
                self.ret = self.regions.settle(ret);
            }
            // What is computed at compile time is static data.
            _ => {
                let ty = self.body.tables[self.body[LocalId::RESULT].ty];
                self.ret = self.lasting(ty);
            }
        }
        for &param in &params {
            self.assume(param);
        }
        self.assume(self.ret);
        params
    }

    /// What `def` and the impl or trait around it state of their origins is known
    /// in it.
    fn stated(&mut self, def: DefId) {
        let given = self.regions.db.given(def).unwrap_or_default();
        let is_instance = matches!(self.regions.db.made(def), Some(Made::Instance(_)));
        let def = self.regions.db.declared_as(def).def;
        for def in std::iter::once(def).chain(self.regions.db.impl_or_trait(def)) {
            let mut facts = Vec::new();
            self.regions.declared(def, &given, &mut |a, b| facts.push((a, b)));
            self.regions.facts.extend(facts);
            if is_instance {
                self.promised(def, &given);
            }
            if self.regions.db.def(def).kind == DefKind::Impl {
                let header = self.regions.db.impl_header(def).self_ty;
                let header = given.ty(self.regions.db, self.regions.env, header);
                let header = self.regions.settle(header);
                self.assume(header);
            }
        }
    }

    /// What the bounds of `def` say of the origins of the arguments in `given` holds in
    /// an instance, since every use of it is checked for that.
    fn promised(&mut self, def: DefId, given: &Subst) {
        let before = self.graph.constraints.len();
        self.generics(def, given);
        let found = self.graph.constraints.split_off(before);
        // What is only asked for lack of an answer was not promised.
        if !std::mem::take(&mut self.mixed) {
            self.regions.facts.extend(found);
        }
    }

    /// The one point of a declaration that has no body, where `rule` holds for all
    /// the arguments that the declaration allows.
    pub fn declare(&mut self, def: DefId, rule: Rule) {
        self.stated(def);
        self.graph.constraint_starts.push(0);
        match rule {
            Rule::Args { def, args } => {
                self.generics(def, &Subst::of(def, args));
            }
            Rule::Trait { self_ty, trait_ref } => {
                self.generics(trait_ref.def, &Subst::of_trait(trait_ref.def, trait_ref.args, self_ty));
                for needed in traits::supertraits(self.regions.db, self.regions.env, trait_ref, self_ty) {
                    self.meets(self_ty, needed);
                }
                let outlives = self.regions.db.trait_item(trait_ref.def).outlives;
                self.bounds(self_ty, Bounds { traits: List::EMPTY, outlives });
            }
            Rule::Value { ty, bounds } => {
                self.bounds(ty, bounds);
                self.require(ty);
            }
        }
        self.settle_equal();
        self.graph.constraint_starts.push(self.graph.constraints.len() as u32);
        self.graph.kinds = self.regions.kinds.clone();
        self.graph.is_fixed = vec![false; self.graph.kinds.len()];
        self.graph.given = vec![None];
    }

    /// The caller has checked that `ty` is well-formed (spec 10.9.6).
    fn assume(&mut self, ty: TyId) {
        let mut facts = Vec::new();
        self.regions.well_formed(ty, &mut |a, b| facts.push((a, b)));
        self.regions.facts.extend(facts);
    }

    /// Makes the regions of origins like `'w.players`, each of which is a part of
    /// `'w`.
    fn origins_of_parts(&mut self) {
        let mut found = Vec::new();
        for ty in [self.tree.ret]
            .into_iter()
            .chain(self.tree.params.iter().map(|&(_, ty)| ty))
        {
            let origins = self.regions.db.types.lists_origins(ty);
            found.extend(
                origins
                    .into_iter()
                    .filter(|part| matches!(part, OriginPart::Place { .. })),
            );
        }
        if let Owner::Def(def) = self.body.owner {
            let def = self.regions.db.declared_as(def).def;
            for fact in &self.regions.db.generics(def).facts {
                if let Fact::Outlives { origin, outlived } = *fact {
                    for origin in [origin, outlived] {
                        found.extend_from_slice(self.regions.db.types.list(origin));
                    }
                }
            }
        }
        for part in found {
            let OriginPart::Place { depth: 0, param, path } = part else { continue };
            let TyKind::Ref { origin, to, .. } = self.regions.db.types.kind(self.tree.params[param as usize].1) else {
                continue;
            };
            let region = self.regions.outer(Outer::Part(part));
            let path = self.regions.path(to, path);
            if self.regions.parts.iter().any(|&(.., own)| own == region) {
                continue;
            }
            self.regions.parts.push((param, path, region));
            let mut whole = Vec::new();
            self.regions.each(origin, &mut |own| whole.push(own));
            self.regions.facts.extend(whole.into_iter().map(|own| (region, own)));
        }
    }

    /// `ty` where each missing origin is `'static`.
    fn lasting(&mut self, ty: TyId) -> TyId {
        let ty = carried::liven(self.regions.db, ty, &mut |types| {
            types.list_of(&[OriginPart::Region(STATIC)])
        });
        self.regions.settle(ty)
    }

    fn renamed(&mut self, ty: TyId, f: &dyn Fn(Region) -> Region) -> TyId {
        self.regions.db.types.rename_regions(ty, f)
    }

    // ---------------------------------------------------------------------
    // Constraints

    fn add(&mut self, a: Region, b: Region) {
        if (a != STATIC) && (a != b) {
            self.graph.constraints.push((a, b));
        }
    }

    /// Every loan in `a` is in `b`.
    fn flow(&mut self, a: Origin, b: Origin) {
        let mut from = Vec::with_capacity(a.len());
        self.regions.each(a, &mut |region| from.push(region));
        let to = self.regions.goes_to(b);
        for &a in &from {
            if !to.contains(&a) {
                to.iter().for_each(|&b| self.add(a, b));
            }
        }
    }

    /// A value of the type `a` goes where one of the type `b` is, or for
    /// `is_fixed`, the two are one type.
    fn relate(&mut self, a: TyId, b: TyId, is_fixed: bool) {
        if a == b {
            return;
        }
        let types = &self.regions.db.types;
        if !types.has_origins(Arg::Ty(a)) && !types.has_origins(Arg::Ty(b)) {
            return;
        }
        hex_syntax::stack::deep(|| self.relate_kinds(a, b, is_fixed));
    }

    fn relate_kinds(&mut self, a: TyId, b: TyId, is_fixed: bool) {
        let (x, y) = (self.regions.db.types.kind(a), self.regions.db.types.kind(b));
        // What a function gives stands for its `some(...)`.
        if let TyKind::Opaque { def, .. } = y
            && !matches!(x, TyKind::Opaque { def: own, .. } if own == def)
        {
            if let Some(bounds) = traits::bounds_of(self.regions.db, self.regions.env, b) {
                self.bounds(a, bounds);
            }
            return;
        }
        // Nothing can put another value behind a `&mut any(...)`, so it becomes one
        // that may borrow more, as in going to fewer traits (spec 8.2.2).
        if let (TyKind::Ref { origin: x, to: a, .. }, TyKind::Ref { origin: y, to: b, .. }) = (x, y)
            && let (TyKind::Any { origin: from, .. }, TyKind::Any { origin: to, traits }) =
                (self.regions.db.types.kind(a), self.regions.db.types.kind(b))
            && !is_fixed
        {
            self.flow(x, y);
            self.flow(from, to);
            return self.bounds(a, Bounds { traits, outlives: List::EMPTY });
        }
        // Two function types are one only if the origins of their own are the same
        // too (spec 10.10.3): each can be called as the other says.
        if let (TyKind::Fn { .. } | TyKind::Any { .. }, TyKind::Fn { .. } | TyKind::Any { .. }) = (x, y)
            && (self.regions.db.types.erase(a) != self.regions.db.types.erase(b))
        {
            self.stands_for(a, y);
            self.stands_for(b, x);
        }
        let is_alike = std::mem::discriminant(&x) == std::mem::discriminant(&y);
        let (x, y) = (self.regions.varied(x), self.regions.varied(y));
        if !is_alike || (x.len() != y.len()) {
            return self.mix(&[a, b], is_fixed);
        }
        for ((a, is_fixed_part), (b, _)) in x.into_iter().zip(y) {
            let is_fixed = is_fixed || is_fixed_part;
            match (a, b) {
                (Arg::Ty(a), Arg::Ty(b)) => self.relate(a, b, is_fixed),
                (Arg::Origin(a), Arg::Origin(b)) if self.is_for_loans(a) && self.is_for_loans(b) => {
                    self.flow(a, b);
                    if is_fixed {
                        self.flow(b, a);
                    }
                }
                _ => {}
            }
        }
    }

    /// Nothing tells which borrows of the first of `tys` go to which origins of the
    /// others, so each may go to all of them, and back for `is_fixed`. No program
    /// is known that comes here. One that does may be refused for no reason, and
    /// is never accepted for lack of one.
    fn mix(&mut self, tys: &[TyId], is_fixed: bool) {
        let mut all: Vec<Vec<Region>> = Vec::with_capacity(tys.len());
        for &ty in tys {
            // One with an error says nothing, and is reported.
            if self.regions.db.types.error_in(ty).is_some() {
                return;
            }
            let mut own = Vec::new();
            self.regions.regions_in(ty, &mut own);
            all.push(own);
        }
        debug_assert!(false, "the borrows of these types have no order: {tys:?}");
        self.mixed = true;
        for (index, from) in all.iter().enumerate() {
            for to in all.iter().skip(if is_fixed { 0 } else { index }) {
                for &a in from {
                    to.iter().for_each(|&b| self.add(a, b));
                }
            }
        }
    }

    /// A value of the type `ty` can be called as the type `other` says, a function
    /// type or an `any(...)`.
    fn stands_for(&mut self, ty: TyId, other: TyKind) {
        match other {
            TyKind::Fn { params, ret, .. } => {
                let inputs = self.regions.db.types.list(params).to_vec();
                self.meets_call(ty, &inputs, Some(ret), true);
            }
            TyKind::Any { traits, .. } => self.bounds(ty, Bounds { traits, outlives: List::EMPTY }),
            _ => {}
        }
    }

    /// Whether `origin` is of loans, and not one that a function type has as its
    /// own.
    fn is_for_loans(&self, origin: Origin) -> bool {
        let parts = self.regions.db.types.list(origin);
        !parts
            .iter()
            .any(|part| matches!(part, OriginPart::Fresh { .. } | OriginPart::Place { .. }))
    }

    /// Everything that `ty` states of its regions holds here.
    fn require(&mut self, ty: TyId) {
        let mut pairs = Vec::new();
        self.regions.well_formed(ty, &mut |a, b| pairs.push((a, b)));
        pairs.into_iter().for_each(|(a, b)| self.add(a, b));
    }

    /// The types that were found to be the same in matching an impl are.
    fn settle_equal(&mut self) {
        while let Some((a, b)) = self.regions.db.types.equal.pop() {
            match (self.regions.settle_arg(a), self.regions.settle_arg(b)) {
                (Arg::Ty(a), Arg::Ty(b)) => self.relate(a, b, true),
                (Arg::Origin(a), Arg::Origin(b)) => {
                    self.flow(a, b);
                    self.flow(b, a);
                }
                _ => {}
            }
        }
    }

    // ---------------------------------------------------------------------
    // Places

    pub fn local_ty(&self, local: LocalId) -> TyId {
        self.tys[local.index()]
    }

    pub fn place_ty(&mut self, place: PlaceId) -> TyId {
        if let Some(ty) = self.place_tys[place.index()] {
            return ty;
        }
        let here = self.body[place];
        let ty = match (here.parent, here.step) {
            (Some(parent), step) => {
                let parent = self.place_ty(parent);
                self.regions.part_ty(parent, step)
            }
            (None, Step::Local(local)) => self.tys[local.index()],
            (None, _) => {
                let ty = self.body.tables[here.ty];
                self.lasting(ty)
            }
        };
        self.place_tys[place.index()] = Some(ty);
        ty
    }

    /// `place` from its root. `None` for a part of a static.
    pub fn way(&mut self, place: PlaceId) -> Option<Way> {
        let mut steps = Vec::new();
        let mut tys = vec![self.place_ty(place)];
        let mut here = self.body[place];
        while let Some(parent) = here.parent {
            steps.push(here.step);
            tys.push(self.place_ty(parent));
            here = self.body[parent];
        }
        let Step::Local(root) = here.step else { return None };
        steps.reverse();
        tys.reverse();
        Some(Way { root, steps, tys })
    }

    /// The regions of the references that the way to `place` goes through.
    fn reached(&mut self, place: PlaceId, out: &mut Vec<Region>) {
        let mut here = self.body[place];
        while let Some(parent) = here.parent {
            if here.step == Step::Deref {
                let ty = self.place_ty(parent);
                if let TyKind::Ref { origin, .. } = self.regions.db.types.kind(ty) {
                    self.regions.each(origin, &mut |region| out.push(region));
                }
            }
            here = self.body[parent];
        }
    }

    /// A borrow of `way`, whose loan is in `region`. What it goes through lives as
    /// long, up to a shared reference (spec 10.8.7).
    fn lend(&mut self, mutable: bool, way: Way, region: Region, used: &mut Vec<Region>) {
        let mut is_ours = true;
        for index in (0..way.steps.len()).rev() {
            if way.steps[index] != Step::Deref {
                continue;
            }
            match self.regions.db.types.kind(way.tys[index]) {
                TyKind::Ref { mutable, origin, .. } => {
                    self.regions.each(origin, &mut |own| used.push(own));
                    match self.part_borrowed(&way, index) {
                        Some(part) => self.add(part, region),
                        None => {
                            let own = self.regions.origin(region);
                            self.flow(origin, own);
                        }
                    }
                    if !mutable {
                        is_ours = false;
                        break;
                    }
                }
                TyKind::Raw { .. } => {
                    is_ours = false;
                    break;
                }
                _ => {}
            }
        }
        // What a shared reference or a raw pointer leads to is not ours to
        // guard.
        if is_ours {
            self.loans.push(Loan { mutable, way, region, point: self.now });
        }
    }

    /// The region of an origin like `'w.players`, when `way` goes from the
    /// parameter `w` by the reference at `index` into that part.
    fn part_borrowed(&self, way: &Way, index: usize) -> Option<Region> {
        let param = way.root.index().checked_sub(1)? as u32;
        if (index != 0) || self.body[way.root].mutable {
            return None;
        }
        let is_in = |path: &[u32]| {
            let steps = &way.steps[1..];
            (path.len() <= steps.len()) && path.iter().zip(steps).all(|(&field, &step)| step == Step::Field(field))
        };
        let parts = self
            .regions
            .parts
            .iter()
            .filter(|(own, path, _)| (*own == param) && is_in(path));
        parts.max_by_key(|(_, path, _)| path.len()).map(|&(.., region)| region)
    }

    // ---------------------------------------------------------------------
    // Statements

    /// Builds the graph of the whole body. What happens to regions at each point
    /// is found on the way, and then where they are live.
    pub fn build(&mut self) {
        let points = self.graph.blocks.len();
        self.graph.given = vec![None; points];
        self.regions.db.types.equal.clear();
        let mut events = Events::default();
        let mut used = Vec::new();
        for point in 0..(points as Point) {
            self.now = point;
            self.graph.constraint_starts.push(self.graph.constraints.len() as u32);
            events.starts.push(events.all.len() as u32);
            used.clear();
            let given = match self.graph.stmt(self.body, point) {
                Some(index) => self.stmt(index, &mut used),
                None => {
                    self.exit(point, &mut used);
                    None
                }
            };
            self.settle_equal();
            debug_assert!(
                self.is_used(point, given, &used),
                "what goes somewhere is used at {point}"
            );
            // The others are live everywhere, or in one statement.
            used.retain(|&region| matches!(self.regions.kinds[region as usize], Kind::Local(_)));
            used.sort_unstable();
            used.dedup();
            events.all.extend(used.iter().map(|&region| Event::Use(region)));
            if let Some(local) = given {
                events.all.push(Event::Give(local));
                self.graph.given[point as usize] = Some(local);
                let (start, end) = self.of_local[local as usize];
                let is_own = |region: &Region| (start..end).contains(region);
                assert!(
                    !used.iter().any(is_own),
                    "a value made from the old one goes through a temporary"
                );
            }
        }
        events.starts.push(events.all.len() as u32);
        self.graph.constraint_starts.push(self.graph.constraints.len() as u32);
        self.graph.kinds = self.regions.kinds.clone();
        self.graph.is_fixed = vec![false; self.graph.kinds.len()];
        for index in 0..self.tys.len() {
            let ty = self.tys[index];
            self.regions.mark_fixed(ty, false, &mut self.graph.is_fixed);
        }
        let first = self.of_local.first().map_or(0, |&(start, _)| start) as usize;
        let last = self.of_local.last().map_or(0, |&(_, end)| end) as usize;
        let liveness = Liveness { first, count: last - first };
        liveness.find(&mut self.graph, &events, &self.of_local);
    }

    /// Whether each region of a local that goes somewhere at `point` is used there.
    /// Nothing is in it otherwise, and what is asked of it would count for nothing.
    /// The local that is `given` a value has nothing left in it.
    fn is_used(&self, point: Point, given: Option<u32>, used: &[Region]) -> bool {
        let first = self.graph.constraint_starts[point as usize] as usize;
        self.graph.constraints[first..]
            .iter()
            .all(|&(from, _)| match self.regions.kinds[from as usize] {
                Kind::Local(local) => (Some(local.index() as u32) == given) || used.contains(&from),
                _ => true,
            })
    }

    /// Everything in a value that is read from `place` is used, and what leads to
    /// it.
    fn read(&mut self, place: PlaceId, used: &mut Vec<Region>) {
        self.reached(place, used);
        let ty = self.place_ty(place);
        if self.regions.db.types.has_origins(Arg::Ty(ty)) {
            self.regions.regions_in(ty, used);
        }
    }

    fn operand(&mut self, operand: Operand, used: &mut Vec<Region>) -> TyId {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                self.read(place, used);
                self.place_ty(place)
            }
            Operand::Const(slot) => self.constant(slot),
        }
    }

    /// Gives the local that gets a whole new value.
    fn stmt(&mut self, index: usize, used: &mut Vec<Region>) -> Option<u32> {
        match self.body.stmts[index] {
            Stmt::Set { to, value } => {
                self.set(to, value, used);
                self.write(to, used)
            }
            Stmt::Call { to, callee, args } => {
                self.call(index, to, self.body.tables[callee], args, used);
                self.write(to, used)
            }
            Stmt::Drop(parts) => {
                for &part in &self.body[parts] {
                    let (Part::Value(place) | Part::Block(place)) = part;
                    self.reached(place, used);
                    if let Part::Value(place) = part {
                        let ty = self.place_ty(place);
                        self.regions.dropped(ty, &mut Vec::new(), used);
                    }
                }
                None
            }
            Stmt::Use(place) => {
                self.read(place, used);
                None
            }
            Stmt::Asm(asm) => {
                for &(_, bind) in &self.body[asm].binds {
                    match bind {
                        AsmBind::In(value) => _ = self.operand(value, used),
                        AsmBind::Out { place, .. } => self.reached(place, used),
                    }
                }
                None
            }
            Stmt::Bounds(place) => {
                self.reached(place, used);
                None
            }
            Stmt::End(_) => None,
        }
    }

    fn write(&mut self, to: PlaceId, used: &mut Vec<Region>) -> Option<u32> {
        self.reached(to, used);
        match self.body[to] {
            crate::mir::Place { parent: None, step: Step::Local(local), .. } => Some(local.index() as u32),
            // What is behind a pointer may have another name, so what goes there is
            // tied to all that the pointer was made from.
            _ => {
                let ty = self.place_ty(to);
                self.regions.regions_in(ty, used);
                None
            }
        }
    }

    fn set(&mut self, to: PlaceId, value: Value, used: &mut Vec<Region>) {
        let target = self.place_ty(to);
        match value {
            Value::Use(operand) => {
                let ty = self.operand(operand, used);
                self.relate(ty, target, false);
            }
            Value::Unary(_, operand) => _ = self.operand(operand, used),
            Value::Binary(_, a, b) => {
                self.operand(a, used);
                self.operand(b, used);
            }
            Value::Convert(_, operand) => {
                let ty = self.operand(operand, used);
                self.convert(ty, target);
            }
            Value::Build(parts) => {
                let held = kinds::held_by_value(self.regions.db, self.regions.env, target);
                for (index, &part) in self.body[parts].iter().enumerate() {
                    let ty = self.operand(part, used);
                    if let Some(&field) = held.get(index).or(held.first()) {
                        let field = self.regions.settle(field);
                        self.relate(ty, field, false);
                    }
                }
                self.require(target);
                if let TyKind::Closure { id, args } = self.regions.db.types.kind(target) {
                    self.closure_needs(id, args, None);
                }
            }
            Value::Variant { index, payload } => {
                let ty = self.operand(payload, used);
                let field = self.regions.part_ty(target, Step::Payload(index));
                self.relate(ty, field, false);
                self.require(target);
            }
            Value::Repeat { value, .. } => {
                let ty = self.operand(value, used);
                let elem = self.regions.part_ty(target, Step::FromStart(0));
                self.relate(ty, elem, false);
            }
            Value::Borrow { mutable, place, only } => {
                if let (Step::Static(def), Step::Local(local)) = (self.body[place].step, self.body[to].step)
                    && self.regions.db.has_attr(def, "thread_local")
                {
                    self.of_thread.insert(local);
                }
                let TyKind::Ref { origin, to, .. } = self.regions.db.types.kind(target) else {
                    unreachable!("a borrow gives a reference");
                };
                let mut region = STATIC;
                self.regions.each(origin, &mut |own| region = own);
                let ty = self.place_ty(place);
                self.relate(ty, to, mutable);
                self.read(place, used);
                let places = match only.is_empty() {
                    true => vec![place],
                    false => self.body[only].to_vec(),
                };
                for place in places {
                    if let Some(way) = self.way(place) {
                        self.lend(mutable, way, region, used);
                    }
                }
            }
            Value::Address { mutable, place } => {
                self.read(place, used);
                let ty = self.place_ty(place);
                if let TyKind::Raw { to, .. } = self.regions.db.types.kind(target) {
                    self.relate(ty, to, mutable);
                }
            }
            Value::Tag(place) | Value::Len(place) => self.reached(place, used),
            Value::TypeOf(place) => {
                self.read(place, used);
                // A type id says nothing of origins, so what the trait object hides
                // has none but `'static` (spec 8.6.2, 8.6.4).
                let ty = self.place_ty(place);
                let TyKind::Any { origin, .. } = self.regions.db.types.kind(ty) else {
                    unreachable!("only a trait object knows its type as it runs");
                };
                self.flow(origin, self.regions.db.types.statics);
            }
        }
    }

    /// A pointer of the type `a` becomes one of the type `b`.
    fn convert(&mut self, a: TyId, b: TyId) {
        let (x, y) = (self.regions.db.types.kind(a), self.regions.db.types.kind(b));
        let (from, to, mutable) = match (x, y) {
            (TyKind::Ref { origin: x, to: from, .. }, TyKind::Ref { origin: y, to, mutable }) => {
                self.flow(x, y);
                (from, to, mutable)
            }
            (TyKind::Ref { to: from, .. } | TyKind::Raw { to: from, .. }, TyKind::Raw { to, mutable }) => {
                // One to another type is for `unsafe` code to use rightly.
                let is_same = self.regions.db.types.erase(from) == self.regions.db.types.erase(to);
                let is_seen =
                    is_same || matches!(self.regions.db.types.kind(to), TyKind::Any { .. } | TyKind::Slice(_));
                if !is_seen {
                    return;
                }
                (from, to, mutable)
            }
            (TyKind::Own(from), TyKind::Own(to)) => (from, to, false),
            // One that may be `.none`.
            (_, TyKind::Named { args, .. }) if let Some(&Arg::Ty(to)) = self.regions.db.types.list(args).first() => {
                let from = match x {
                    TyKind::Named { args, .. } => self.regions.db.types.list(args).first().copied(),
                    _ => None,
                };
                return self.convert(if let Some(Arg::Ty(from)) = from { from } else { a }, to);
            }
            _ => return self.relate(a, b, false),
        };
        match (self.regions.db.types.kind(from), self.regions.db.types.kind(to)) {
            (TyKind::Any { origin: x, .. }, TyKind::Any { origin: y, traits }) => {
                self.flow(x, y);
                self.bounds(from, Bounds { traits, outlives: List::EMPTY });
            }
            (_, TyKind::Any { traits, origin }) => self.bounds(from, Bounds { traits, outlives: origin }),
            // What a trait object hides is known by a type id, which says nothing of
            // origins, so it holds no borrow but `'static` ones (spec 8.6.2).
            (TyKind::Any { .. }, _) => {
                let outlives = self.regions.db.types.statics;
                self.bounds(to, Bounds { traits: List::EMPTY, outlives });
            }
            (TyKind::Array(x, _), TyKind::Slice(y)) => self.relate(x, y, mutable),
            _ => self.relate(from, to, mutable),
        }
    }

    /// The type of a constant.
    fn constant(&mut self, slot: ConstSlot) -> TyId {
        let constant = self.body.tables[slot];
        let ty = constant.ty;
        match constant.kind {
            ConstKind::Fn(of) => {
                let own = self.function(of);
                match self.regions.db.types.kind(ty) {
                    TyKind::FnDef { .. } => own,
                    _ => self.as_pointer(own, ty),
                }
            }
            ConstKind::Closure(own) => {
                let own = self.regions.settle(own);
                self.as_pointer(own, ty)
            }
            _ if !self.regions.db.types.has_slots(Arg::Ty(ty)) => ty,
            _ => self.lasting(ty),
        }
    }

    /// The function type `ty` of a pointer to a closure or a declared function of
    /// the type `own`, which can be called as `ty` says.
    fn as_pointer(&mut self, own: TyId, ty: TyId) -> TyId {
        let ty = self.regions.settle(ty);
        if let TyKind::Fn { params, ret, .. } = self.regions.db.types.kind(ty) {
            let inputs = self.regions.db.types.list(params).to_vec();
            self.meets_call(own, &inputs, Some(ret), true);
        }
        ty
    }

    /// The type of its own that the function `of` has.
    fn function(&mut self, of: FnRef) -> TyId {
        let args = self.fresh_args(of);
        self.regions.scope = Scope::Call(Vec::new());
        self.states(of, args);
        self.regions.scope = Scope::Body;
        self.regions.db.types.intern(TyKind::FnDef { def: of.def, args })
    }

    /// The arguments of a call, with a region for each origin in them. Those that compile-time
    /// code carries in a type are no borrow of its own.
    fn fresh_args(&mut self, of: FnRef) -> List<Arg> {
        let mut args = self.regions.db.types.list(of.args).to_vec();
        for arg in &mut args {
            let own = match self.regions.db.types.has_given(*arg) {
                true => self.regions.db.types.erase_arg(*arg),
                false => *arg,
            };
            *arg = self.regions.settle_arg(own);
        }
        self.regions.db.types.list_of(&args)
    }

    /// Goes on at the exit of a block.
    fn exit(&mut self, point: Point, used: &mut Vec<Region>) {
        match self.body[self.graph.blocks[point as usize]].exit {
            Exit::Switch { on, .. } => _ = self.operand(on, used),
            Exit::Return => {
                let ty = self.tys[0];
                self.regions.regions_in(ty, used);
                self.relate(ty, self.ret, false);
            }
            Exit::Goto(_) | Exit::Trap(_) | Exit::Unreachable => {}
        }
    }

    // ---------------------------------------------------------------------
    // Calls

    fn call(&mut self, index: usize, to: PlaceId, callee: Callee, args: List<Operand>, used: &mut Vec<Region>) {
        let target = self.place_ty(to);
        let operands = self.body[args].to_vec();
        let given: Vec<TyId> = operands.iter().map(|&arg| self.given(arg, used)).collect();
        match callee {
            Callee::Fn(of) if self.is_destruct(of) => {
                let whole = self.parts_of(given[0]);
                for (from, to) in whole.into_iter().zip(self.parts_of(target)) {
                    self.relate(from, to, false);
                }
            }
            // It gives a name or a tag, which borrows nothing.
            Callee::Fn(of) if matches!(self.regions.db.builtin_name(of.def), Some("tag" | "tagname")) => {}
            Callee::Fn(of) => self.call_fn(index, of, (&operands, &given), target, used),
            Callee::Value { kind, .. } => {
                let (own, env) = match (kind, self.regions.db.types.kind(given[0])) {
                    (CallKind::Call | CallKind::CallMut, TyKind::Ref { origin, to, .. }) => (to, Some(origin)),
                    _ => (given[0], None),
                };
                self.call_value(own, env, &given[1..], target);
            }
            // What the code computes comes first, and holds no loans.
            Callee::Later(Later::Apply { of, places }) if self.regions.db.def(of.def).kind == DefKind::Fn => {
                let own = places.len();
                self.call_fn(index, of, (&operands[own..], &given[own..]), target, used);
            }
            Callee::Later(_) | Callee::Compare { .. } => {}
        }
    }

    /// The type of the argument `arg` of a call.
    fn given(&mut self, arg: Operand, used: &mut Vec<Region>) -> TyId {
        let ty = self.operand(arg, used);
        let place = arg.place().map(|place| self.body[place]);
        let is_of_thread = matches!(place, Some(crate::mir::Place { parent: None, step: Step::Local(local), .. })
            if self.of_thread.contains(&local));
        match self.regions.db.types.kind(ty) {
            TyKind::Ref { mutable, to, .. } if is_of_thread => {
                let region = self.regions.add(Kind::Any);
                let origin = self.regions.origin(region);
                self.regions.db.types.intern(TyKind::Ref { mutable, origin, to })
            }
            _ => ty,
        }
    }

    fn is_destruct(&self, of: FnRef) -> bool {
        self.regions.db.builtin_name(of.def) == Some("destruct")
    }

    fn parts_of(&mut self, ty: TyId) -> Vec<TyId> {
        let held = kinds::held_by_value(self.regions.db, self.regions.env, ty);
        held.into_iter().map(|ty| self.regions.settle(ty)).collect()
    }

    /// Calls the function `of`: each origin in its signature gets the loans that
    /// the arguments bring to it (spec 10.11.7).
    fn call_fn(
        &mut self,
        index: usize,
        of: FnRef,
        (operands, given): (&[Operand], &[TyId]),
        target: TyId,
        used: &mut Vec<Region>,
    ) {
        let signature = self.regions.db.signature(of.def);
        let args = self.fresh_args(of);
        let subst = self.regions.db.member_subst(of.def, args);
        self.regions.scope = Scope::Call(Vec::new());
        for (&from, &param) in given.iter().zip(&signature.params) {
            let to = subst.ty(self.regions.db, self.regions.env, param);
            let to = self.regions.settle(to);
            self.relate(from, to, false);
            self.require(to);
        }
        let ret = subst.ty(self.regions.db, self.regions.env, signature.ret);
        let ret = self.regions.settle(ret);
        self.states(of, args);
        self.require(ret);
        // A part of what a parameter refers to is borrowed for the result alone.
        if let Scope::Call(origins) = std::mem::replace(&mut self.regions.scope, Scope::Body) {
            for (part, region) in origins {
                if let OriginPart::Place { param, path, .. } = part
                    && let Some(&operand) = operands.get(param as usize)
                {
                    self.lend_part(index, operand, path, region, used);
                }
            }
        }
        self.relate(ret, target, false);
    }

    /// Borrows the fields at `path` of what `operand` refers to.
    fn lend_part(&mut self, index: usize, operand: Operand, path: List<Field>, region: Region, used: &mut Vec<Region>) {
        let Some(place) = operand.place() else { return };
        let ty = self.place_ty(place);
        let TyKind::Ref { mutable, .. } = self.regions.db.types.kind(ty) else { return };
        // An argument written `&mut p` is a part of `p`, whose own loan ends with
        // the call.
        let block = self.body[self.graph.blocks[self.now as usize]].stmts.range();
        let made = (block.start..index)
            .rev()
            .find_map(|index| match self.body.stmts[index] {
                Stmt::Set { to, value: Value::Borrow { place, .. } } if Some(to) == operand.place() => Some(place),
                _ => None,
            });
        let is_temp = matches!(self.body[place], crate::mir::Place { parent: None, step: Step::Local(local), .. }
            if self.body[local].name.is_none());
        let way = match made.filter(|_| is_temp) {
            Some(place) => self.way(place),
            None => self.way(place).map(|mut way| {
                let ty = way.tys[way.tys.len() - 1];
                way.steps.push(Step::Deref);
                way.tys.push(self.regions.part_ty(ty, Step::Deref));
                way
            }),
        };
        let Some(mut way) = way else { return };
        let of = way.tys[way.tys.len() - 1];
        for field in self.regions.path(of, path) {
            let ty = way.tys[way.tys.len() - 1];
            way.steps.push(Step::Field(field));
            way.tys.push(self.regions.part_ty(ty, Step::Field(field)));
        }
        self.lend(mutable, way, region, used);
    }

    /// The bounds of `of` and of what it is in hold for `args`.
    fn states(&mut self, of: FnRef, args: List<Arg>) {
        let list = self.regions.db.types.list(args);
        if !list
            .iter()
            .any(|&arg| self.regions.db.types.has_origins(arg) || matches!(arg, Arg::Ty(_)))
        {
            return;
        }
        for index in 0..args.len() {
            if let Arg::Ty(ty) = self.regions.db.types.at(args, index) {
                self.require(ty);
            }
        }
        let subst = self.regions.db.member_subst(of.def, args);
        self.generics(of.def, &subst);
        if let Some(parent) = self.regions.db.impl_or_trait(of.def) {
            self.generics(parent, &subst);
            // Its functions take it that the type is well-formed.
            if self.regions.db.def(parent).kind == DefKind::Impl {
                let own = self.regions.db.impl_header(parent).self_ty;
                let own = subst.ty(self.regions.db, self.regions.env, own);
                let own = self.regions.settle(own);
                self.require(own);
            }
            if self.regions.db.def(parent).kind == DefKind::Trait
                && let Some(&Arg::Ty(own)) = self.regions.db.types.list(args).first()
            {
                let own_args = self.regions.db.identity_args(parent);
                let trait_ref = TraitRef::new(parent, own_args);
                let trait_ref = subst.trait_ref(self.regions.db, self.regions.env, trait_ref);
                self.meets(own, trait_ref);
            }
        }
    }

    /// What the parameters of `def` are declared to be holds for the arguments
    /// that `subst` gives them.
    fn generics(&mut self, def: crate::resolve::DefId, subst: &Subst) {
        let mut pairs = Vec::new();
        self.regions.declared(def, subst, &mut |a, b| pairs.push((a, b)));
        pairs.into_iter().for_each(|(a, b)| self.add(a, b));
        let generics = self.regions.db.generics(def);
        let own = self.regions.db.identity_args(def);
        for (index, param) in generics.params.iter().enumerate() {
            let ParamKind::Type(bounds) = param.kind else { continue };
            let own = self.regions.db.types.at(own, index);
            if let Arg::Ty(ty) = subst.arg(self.regions.db, self.regions.env, own) {
                let bounds = subst.bounds(self.regions.db, self.regions.env, bounds);
                let ty = self.regions.settle(ty);
                self.bounds(ty, Bounds { outlives: List::EMPTY, ..bounds });
            }
        }
        for fact in &generics.facts {
            match *fact {
                Fact::Bound { assoc, bounds } => {
                    let ty = subst.ty(self.regions.db, self.regions.env, assoc);
                    let bounds = subst.bounds(self.regions.db, self.regions.env, bounds);
                    let ty = self.regions.settle(ty);
                    self.bounds(ty, Bounds { outlives: List::EMPTY, ..bounds });
                }
                Fact::Equal { assoc, to } => {
                    let assoc = subst.ty(self.regions.db, self.regions.env, assoc);
                    let to = subst.ty(self.regions.db, self.regions.env, to);
                    let (assoc, to) = (self.regions.settle(assoc), self.regions.settle(to));
                    self.relate(assoc, to, true);
                }
                Fact::Outlives { .. } => {}
            }
        }
        self.settle_equal();
    }

    /// `ty` is what `bounds` say, origins included.
    fn bounds(&mut self, ty: TyId, bounds: Bounds) {
        if !bounds.outlives.is_empty() {
            let mut inner = Vec::new();
            self.regions.regions_in(ty, &mut inner);
            let mut pairs = Vec::new();
            self.regions
                .outlives(&inner, bounds.outlives, &mut |a, b| pairs.push((a, b)));
            pairs.into_iter().for_each(|(a, b)| self.add(a, b));
        }
        for index in 0..bounds.traits.len() {
            let id = self.regions.db.types.at(bounds.traits, index);
            let trait_ref = self.regions.db.types.trait_ref(id);
            hex_syntax::stack::deep(|| self.meets(ty, trait_ref));
        }
    }

    /// `ty` implements `trait_ref` with the origins that it has there. That it
    /// implements the trait at all is known.
    fn meets(&mut self, ty: TyId, trait_ref: TraitRef) {
        let args = self.regions.db.types.list(trait_ref.args).iter().copied();
        let fixed = self.regions.db.types.list(trait_ref.fixed).iter().map(|&(_, arg)| arg);
        let types = &self.regions.db.types;
        // What a parameter borrows does not show.
        let may_borrow = |arg| types.has_origins(arg) || types.has_params(arg);
        if !args.chain(fixed).chain([Arg::Ty(ty)]).any(may_borrow) {
            return;
        }
        if let Some("Call" | "CallMut" | "CallOnce") = self.regions.db.core_name(trait_ref.def)
            && self.is_called_by_type(ty)
        {
            let Arg::Ty(inputs) = self.regions.db.types.at(trait_ref.args, 0) else {
                unreachable!("a call trait is given a type");
            };
            let TyKind::Record { fields, .. } = self.regions.db.types.kind(inputs) else {
                // Only a bound can say this, of arguments that it does not know.
                return self.meets_listed(ty, trait_ref);
            };
            let inputs: Vec<TyId> = self.regions.db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
            // A bound may leave the type of the result open.
            let output = match self.regions.db.types.list(trait_ref.fixed).first() {
                Some(&(_, Arg::Ty(output))) => Some(output),
                _ => None,
            };
            return self.meets_call(ty, &inputs, output, trait_ref.is_signature);
        }
        self.meets_listed(ty, trait_ref);
    }

    /// `ty` implements `trait_ref`, as an impl, a bound, or the list of an
    /// `any(...)` says.
    fn meets_listed(&mut self, ty: TyId, trait_ref: TraitRef) {
        // What is called through a `*own` is what it points at.
        if let TyKind::Own(to) = self.regions.db.types.kind(ty)
            && let Some("Call" | "CallMut" | "CallOnce") = self.regions.db.core_name(trait_ref.def)
        {
            return self.meets_listed(to, trait_ref);
        }
        let statics = self.regions.db.types.statics;
        let trait_ref = self.regions.db.types.called_with(trait_ref, statics);
        let mut args = self.regions.db.types.list(trait_ref.args).to_vec();
        args.iter_mut().for_each(|arg| *arg = self.regions.settle_arg(*arg));
        let args = self.regions.db.types.list_of(&args);
        for index in 0..trait_ref.fixed.len() {
            let (item, arg) = self.regions.db.types.at(trait_ref.fixed, index);
            let found = traits::project(self.regions.db, self.regions.env, ty, args, item, List::EMPTY);
            if let (Some(found), Arg::Ty(wanted)) = (found, arg) {
                let (found, wanted) = (self.regions.settle(found), self.regions.settle(wanted));
                self.relate(found, wanted, true);
            }
        }
        let mark = self.regions.db.types.equal.len();
        let answer = traits::solve(self.regions.db, self.regions.env, trait_ref.def, args, ty);
        self.regions.db.types.equal.truncate(mark);
        // A bound, or the list of an `any(...)`, has origins of its own.
        let listed = match self.regions.db.types.kind(ty) {
            TyKind::Any { traits, .. } => Some(traits),
            _ => traits::bounds_of(self.regions.db, self.regions.env, ty).map(|bounds| bounds.traits),
        };
        if let Some(listed) = listed {
            for own in traits::elaborate(self.regions.db, self.regions.env, listed, ty) {
                if own.def == trait_ref.def {
                    self.relate_args(own.args, args);
                }
            }
        }
        // An impl may state more of the origins than its header shows (spec
        // 10.13.3).
        if let Answer::Yes(found) = answer
            && let Source::Impl { def, .. } = found.source
            && let Some((Some(impl_args), _)) = impls::matched(self.regions.db, self.regions.env, def, ty, args)
        {
            self.generics(def, &Subst::of(def, impl_args));
        }
        self.settle_equal();
    }

    /// The arguments `a` and `b` of one trait are the same, where they are when
    /// their origins are left out.
    fn relate_args(&mut self, a: List<Arg>, b: List<Arg>) {
        let types = &self.regions.db.types;
        let pairs: Vec<(Arg, Arg)> = types
            .list(a)
            .iter()
            .copied()
            .zip(types.list(b).iter().copied())
            .collect();
        let is_same = |types: &mut Types, (a, b): (Arg, Arg)| match (a, b) {
            (Arg::Ty(a), Arg::Ty(b)) => types.erase(a) == types.erase(b),
            (Arg::Origin(_), Arg::Origin(_)) => true,
            _ => a == b,
        };
        if !pairs.iter().all(|&pair| is_same(&mut self.regions.db.types, pair)) {
            return;
        }
        for (a, b) in pairs {
            match (self.regions.settle_arg(a), self.regions.settle_arg(b)) {
                (Arg::Ty(a), Arg::Ty(b)) => self.relate(a, b, true),
                (Arg::Origin(a), Arg::Origin(b)) => {
                    self.flow(a, b);
                    self.flow(b, a);
                }
                _ => {}
            }
        }
    }

    /// Whether what `ty` is says how it is called.
    fn is_called_by_type(&mut self, ty: TyId) -> bool {
        match self.regions.db.types.kind(ty) {
            TyKind::Closure { .. } | TyKind::Fn { .. } | TyKind::FnDef { .. } | TyKind::Any { .. } => true,
            TyKind::Own(to) => self.is_called_by_type(to),
            _ => traits::stands_for_itself(&self.regions.db.types, ty),
        }
    }

    /// `ty` can be called with values of the types `inputs`, for one of the type
    /// `output` when that is known. With `is_signature`, those are of a function type, whose own
    /// origins may be any.
    fn meets_call(&mut self, ty: TyId, inputs: &[TyId], output: Option<TyId>, is_signature: bool) {
        let mut origins: Vec<(OriginPart, Region)> = Vec::new();
        let mut made = |this: &mut Self, part: TyId| {
            let ty = match is_signature {
                true => this.instance(part, Kind::Any, &mut origins),
                false => part,
            };
            this.regions.settle(ty)
        };
        let inputs: Vec<TyId> = inputs.iter().map(|&input| made(self, input)).collect();
        let output = output.map(|output| made(self, output));
        // What it gives may not borrow from it, since it is called again or is gone
        // after the call (spec 10.14.8).
        let env = self.regions.add(Kind::Any);
        let env = self.regions.origin(env);
        self.called(ty, Some(env), &inputs, output, !origins.is_empty());
    }

    /// Calls the value `ty`, which is borrowed for `env`.
    fn call_value(&mut self, ty: TyId, env: Option<Origin>, inputs: &[TyId], output: TyId) {
        self.called(ty, env, inputs, Some(output), true);
    }

    /// `ty` as one signature has it, with a region of the kind `kind` for each
    /// origin that is the signature's own.
    fn instance(&mut self, ty: TyId, kind: Kind, origins: &mut Vec<(OriginPart, Region)>) -> TyId {
        let Regions { db, kinds, .. } = &mut self.regions;
        carried::replace(db, ty, &mut |part| {
            if !origins.iter().any(|&(own, _)| own == part) {
                kinds.push(kind);
                origins.push((part, (kinds.len() - 1) as Region));
            }
            None
        });
        let with: Vec<(OriginPart, Origin)> = origins
            .iter()
            .map(|&(part, region)| (part, db.types.list_of(&[OriginPart::Region(region)])))
            .collect();
        carried::replace(db, ty, &mut |part| {
            with.iter().find(|&&(own, _)| own == part).map(|&(_, origin)| origin)
        })
    }

    /// The constraints of a call of a value of the type `ty`. With `is_new`, the
    /// origins of a closure's parameters are new for this call.
    fn called(&mut self, ty: TyId, env: Option<Origin>, inputs: &[TyId], output: Option<TyId>, is_new: bool) {
        let (params, ret, is_fixed) = match self.regions.db.types.kind(ty) {
            TyKind::Own(to) => return self.called(to, env, inputs, output, is_new),
            TyKind::Closure { id, args } => {
                let args = match is_new {
                    true => self.new_call(id, args),
                    false => args,
                };
                self.closure_needs(id, args, env);
                let (params, ret) = closures::signature(self.regions.db, self.regions.env, id, args);
                (self.regions.db.types.list(params).to_vec(), ret, !is_new)
            }
            kind @ (TyKind::Fn { .. } | TyKind::FnDef { .. }) => {
                let (params, ret) = match kind {
                    TyKind::Fn { params, ret, .. } => (params, ret),
                    TyKind::FnDef { def, args } => closures::declared(self.regions.db, self.regions.env, def, args),
                    _ => unreachable!("it is a function"),
                };
                let mut origins = Vec::new();
                let params = self.regions.db.types.list(params).to_vec();
                let params: Vec<TyId> = params
                    .into_iter()
                    .map(|ty| self.instance(ty, Kind::Temp, &mut origins))
                    .collect();
                (params, self.instance(ret, Kind::Temp, &mut origins), false)
            }
            _ => match self.call_bound(ty) {
                Some((params, ret)) => (params, ret, false),
                None => return self.call_impl(ty, inputs, output),
            },
        };
        for (&from, to) in inputs.iter().zip(params) {
            let to = self.regions.settle(to);
            self.relate(from, to, false);
            self.require(to);
        }
        let ret = self.regions.settle(ret);
        self.require(ret);
        if let Some(output) = output {
            self.relate(ret, output, is_fixed);
        }
    }

    /// The parameters and the result that a bound on `ty`, or what an `any(...)`
    /// lists, gives a call of it.
    fn call_bound(&mut self, ty: TyId) -> Option<(Vec<TyId>, TyId)> {
        let traits = match self.regions.db.types.kind(ty) {
            TyKind::Any { traits, .. } => traits,
            _ => traits::bounds_of(self.regions.db, self.regions.env, ty)?.traits,
        };
        let all = traits::elaborate(self.regions.db, self.regions.env, traits, ty);
        let is_call = |db: &crate::db::Db, trait_ref: &TraitRef| {
            matches!(db.core_name(trait_ref.def), Some("Call" | "CallMut" | "CallOnce"))
        };
        let bound = all.into_iter().find(|trait_ref| is_call(self.regions.db, trait_ref))?;
        let Some(&Arg::Ty(inputs)) = self.regions.db.types.list(bound.args).first() else { return None };
        let TyKind::Record { fields, .. } = self.regions.db.types.kind(inputs) else { return None };
        let ret = match self.regions.db.types.list(bound.fixed).first().copied() {
            Some((_, Arg::Ty(ret))) => ret,
            // The bound leaves the result open.
            _ => {
                let name = self.regions.db.interner.intern("Output");
                let item = self.regions.db.member(bound.def, name, DefKind::Const)?;
                let found = traits::project(self.regions.db, self.regions.env, ty, bound.args, item, List::EMPTY);
                let own = TyKind::Assoc {
                    of: ty,
                    trait_args: bound.args,
                    item,
                    args: List::EMPTY,
                };
                found.unwrap_or_else(|| self.regions.db.types.intern(own))
            }
        };
        let params: Vec<TyId> = self.regions.db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
        if !bound.is_signature {
            return Some((params, ret));
        }
        let mut origins = Vec::new();
        let params = params
            .into_iter()
            .map(|ty| self.instance(ty, Kind::Temp, &mut origins))
            .collect();
        Some((params, self.instance(ret, Kind::Temp, &mut origins)))
    }

    /// Calls a value of a type with an impl of a call trait of its own.
    fn call_impl(&mut self, ty: TyId, inputs: &[TyId], output: Option<TyId>) {
        let inputs = self.regions.db.types.list_of(inputs);
        let args = traits::call_args(self.regions.db, inputs);
        let Some(def) = self.regions.db.core_def("CallOnce") else { return };
        let name = self.regions.db.interner.intern("Output");
        let Some(item) = self.regions.db.member(def, name, DefKind::Const) else { return };
        if let Some(output) = output
            && let Some(found) = traits::project(self.regions.db, self.regions.env, ty, args, item, List::EMPTY)
        {
            let found = self.regions.settle(found);
            self.relate(found, output, false);
        }
        self.meets(ty, TraitRef::new(def, args));
    }

    /// The arguments of a closure's type for one call of it: the origins of its
    /// parameters and its result are new.
    fn new_call(&mut self, id: ClosureId, args: List<Arg>) -> List<Arg> {
        let Some(carried) = self.regions.db.types.carried(args) else { return args };
        let kept = carried::captured(self.regions.db, id);
        let mut origins = self.regions.db.types.list(carried).to_vec();
        for origin in origins.iter_mut().skip(kept) {
            let region = self.regions.add(Kind::Temp);
            *origin = Arg::Origin(self.regions.origin(region));
        }
        let origins = self.regions.db.types.list_of(&origins);
        let own = self.regions.db.types.without_carried(args);
        let mut args = self.regions.db.types.list(own).to_vec();
        args.push(Arg::Ty(self.regions.db.types.intern(TyKind::Carried(origins))));
        self.regions.db.types.list_of(&args)
    }

    /// What the body of the closure `id` needs of its origins holds for those in
    /// `args`, where a call borrows it for `env`. Making it is no call, so what it
    /// lends of itself is not asked for then.
    fn closure_needs(&mut self, id: ClosureId, args: List<Arg>, env: Option<Origin>) {
        let carried = self.regions.db.types.carried(args).unwrap_or(List::EMPTY);
        let own = self.needs.get(&id).cloned();
        let is_foreign = own.is_none();
        let Some(needs) = own.or_else(|| self.regions.db.needs_of(id)) else {
            let own = self.regions.db.types.intern(TyKind::Closure { id, args });
            return self.mix(&[own], true);
        };
        for &(a, b) in &needs.pairs {
            if env.is_none() && ((a == Outer::Closure) || (b == Outer::Closure)) {
                continue;
            }
            let (a, b) = match is_foreign {
                true => (needs.seen_outside(id, a), needs.seen_outside(id, b)),
                false => (a, b),
            };
            let (a, b) = (self.outer_of(a, carried, env), self.outer_of(b, carried, env));
            self.flow(a, b);
        }
    }

    /// The origin that `outer` is for a closure with the origins `carried`, which
    /// is borrowed for `env`.
    fn outer_of(&mut self, outer: Outer, carried: List<Arg>, env: Option<Origin>) -> Origin {
        let region = match (outer, env) {
            (Outer::Own(index), _) => match self.regions.db.types.at(carried, index as usize) {
                Arg::Origin(origin) => return origin,
                _ => unreachable!("a closure carries origins alone"),
            },
            (Outer::Closure, Some(env)) => return env,
            (Outer::Closure, None) => unreachable!("it is asked for in a call alone"),
            (Outer::Static, _) => STATIC,
            (Outer::Part(_) | Outer::Hidden(_) | Outer::Foreign(..), _) => self.regions.outer(outer),
            (Outer::Either(_), _) => unreachable!("a closure needs each part of it"),
        };
        self.regions.origin(region)
    }
}
