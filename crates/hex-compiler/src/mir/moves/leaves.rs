//! The parts of the locals of a body that are moved or assigned on their own.
//!
//! A local that is only ever moved whole is one leaf. When a part of it is moved
//! or assigned, it is split into all of its parts, and so on down to that part.
//! The leaves below a place are next to each other, so a place is a range of
//! them, and whether it holds a whole value is whether each of its leaves does.

use hex_syntax::{fx::HashMap, index::Idx};

use crate::{
    db::Db,
    mir::{Body, LocalId, Place, PlaceId, Step},
    resolve::DefKind,
    types::{
        kinds,
        traits::{self, Env},
        ty::{TyId, TyKind},
    },
};

/// A range of leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub start: usize,
    pub end: usize,
}

impl Range {
    pub fn iter(self) -> std::ops::Range<usize> {
        self.start..self.end
    }

    pub fn has(self, leaf: usize) -> bool {
        self.iter().contains(&leaf)
    }
}

/// A local or a part of one.
#[derive(Debug)]
pub struct Path {
    pub place: PlaceId,
    pub range: Range,
    pub kind: PathKind,
    /// Its parts, in the order they are dropped, by index.
    pub parts: Vec<usize>,
    /// It has parts, and its type has a `drop`, which runs when it is whole.
    pub has_drop: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathKind {
    /// The value in the place, whether it is split or not.
    Value,
    /// The heap block of the `*own` in the place.
    Block,
    /// What a union holds when it is none of the variants beside this.
    Rest,
}

#[derive(Default)]
pub struct Leaves {
    pub paths: Vec<Path>,
    /// By the index of a place, its leaves, for one that is a path.
    ranges: Vec<Option<Range>>,
    /// By the index of a place, its path, but for some of the parts of an array.
    path_of: Vec<Option<usize>>,
    /// By the index of a local, its path, for one that is followed.
    locals: Vec<Option<usize>>,
    /// The leaves of each union, and of each struct with a `drop`, that has
    /// parts. Where ways join, one of these stays or goes as one.
    pub units: Vec<Range>,
    /// Whether dropping what each leaf holds runs code.
    pub drops: Vec<bool>,
}

/// Splits the locals of a body.
pub struct Splitter<'a> {
    pub db: &'a mut Db,
    pub env: Env,
    pub body: &'a mut Body,
    /// Whether what is behind the reference in each local is split too, as for a
    /// parameter with a field list.
    pub listed: Vec<bool>,
    known: HashMap<TyId, bool>,
    /// By the index of a local, the place of the whole of it.
    whole: Vec<Option<PlaceId>>,
    /// Whether each place is split.
    split: Vec<bool>,
    /// The parts of an array, or the variants of a union, that are used on their
    /// own.
    wanted: HashMap<PlaceId, Vec<PlaceId>>,
    places: HashMap<(PlaceId, Step), PlaceId>,
    pub leaves: Leaves,
}

impl<'a> Splitter<'a> {
    pub fn new(db: &'a mut Db, env: Env, body: &'a mut Body, listed: Vec<bool>) -> Splitter<'a> {
        let mut places = HashMap::default();
        let mut whole = vec![None; body.locals.len()];
        for (index, place) in body.places.iter().enumerate() {
            let id = PlaceId::from_index(index);
            match (place.parent, place.step) {
                (Some(parent), step) => _ = places.insert((parent, step), id),
                (None, Step::Local(local)) => whole[local.index()] = Some(id),
                _ => {}
            }
        }
        let split = vec![false; body.places.len()];
        Splitter {
            db,
            env,
            body,
            listed,
            known: HashMap::default(),
            whole,
            split,
            wanted: HashMap::default(),
            places,
            leaves: Leaves::default(),
        }
    }

    fn ty(&self, place: PlaceId) -> TyId {
        self.body.tables[self.body[place].ty]
    }

    pub fn needs_drop(&mut self, ty: TyId) -> bool {
        kinds::needs_drop(self.db, self.env, ty, &mut self.known)
    }

    /// Whether `ty` has a `drop` of its own.
    pub fn has_drop(&mut self, ty: TyId) -> bool {
        let TyKind::Named { def, .. } = self.db.types.kind(ty) else { return false };
        let drop = self.db.core_def("Drop");
        drop.is_some_and(|drop| traits::impl_for(self.db, drop, def).is_some())
    }

    /// Splits what `place` is in, as far down as it can be told apart. A write
    /// (`is_write`) leaves unions and arrays whole, since only the fields of a
    /// struct are given their first values one by one (spec 9.2.7).
    pub fn want(&mut self, place: PlaceId, is_write: bool) {
        let mut way = vec![place];
        while let Some(parent) = way.last().and_then(|&place| self.body[place].parent) {
            way.push(parent);
        }
        for pair in way.windows(2).rev() {
            let (part, parent) = (pair[0], pair[1]);
            let step = self.body[part].step;
            let is_listed = matches!(
                step,
                Step::Payload(_) | Step::FromStart(_) | Step::FromEnd { .. } | Step::Middle { .. }
            );
            if !self.splits(parent, step) || (is_write && is_listed) {
                return;
            }
            if self.split.len() <= parent.index() {
                self.split.resize(self.body.places.len(), false);
            }
            self.split[parent.index()] = true;
            if is_listed {
                let wanted = self.wanted.entry(parent).or_default();
                if !wanted.contains(&part) {
                    wanted.push(part);
                }
            }
        }
    }

    /// Whether the part of `parent` at `step` can be there without the rest.
    fn splits(&mut self, parent: PlaceId, step: Step) -> bool {
        let kind = self.db.types.kind(self.ty(parent));
        match (step, kind) {
            (Step::Field(_), TyKind::Named { def, .. }) => {
                (self.db.def(def).kind == DefKind::Struct) && self.db.fields(def).backing.is_none()
            }
            (Step::Field(_), TyKind::Record { .. } | TyKind::Closure { .. }) => true,
            (Step::Payload(_), _) | (Step::Deref, TyKind::Own(_)) => true,
            (Step::Deref, TyKind::Ref { .. }) => match self.body[parent].step {
                Step::Local(local) => self.listed[local.index()],
                _ => false,
            },
            (Step::FromStart(_) | Step::FromEnd { .. } | Step::Middle { .. }, TyKind::Array(_, len)) => {
                self.db.types.value(len).as_constant().is_some()
            }
            _ => false,
        }
    }

    /// Gives leaves to `local`.
    pub fn add(&mut self, local: LocalId) {
        let place = self.local_place(local);
        let path = self.path(place, PathKind::Value);
        self.leaves.locals.resize(self.body.locals.len(), None);
        self.leaves.locals[local.index()] = Some(path);
    }

    pub fn finish(mut self) -> Leaves {
        self.leaves.locals.resize(self.body.locals.len(), None);
        self.leaves.ranges.resize(self.body.places.len(), None);
        self.leaves.path_of.resize(self.body.places.len(), None);
        self.leaves
    }

    fn path(&mut self, place: PlaceId, kind: PathKind) -> usize {
        let start = self.leaves.drops.len();
        let ty = self.ty(place);
        let is_split = (kind == PathKind::Value) && self.split.get(place.index()).is_some_and(|split| *split);
        let index = self.leaves.paths.len();
        let has_drop = is_split && self.has_drop(ty);
        self.leaves.paths.push(Path {
            place,
            range: Range { start, end: start },
            kind,
            parts: Vec::new(),
            has_drop,
        });
        let parts = match is_split {
            true => hex_syntax::stack::deep(|| self.parts(place, ty)),
            false => {
                let drops = match kind {
                    PathKind::Value => self.needs_drop(ty),
                    PathKind::Block => true,
                    PathKind::Rest => self.rest_drops(place, ty),
                };
                self.leaves.drops.push(drops);
                Vec::new()
            }
        };
        let range = Range { start, end: self.leaves.drops.len() };
        self.leaves.paths[index].range = range;
        let is_union = parts
            .last()
            .is_some_and(|&last| self.leaves.paths[last].kind == PathKind::Rest);
        if has_drop || is_union {
            self.leaves.units.push(range);
        }
        self.leaves.paths[index].parts = parts;
        if kind == PathKind::Value {
            self.record(place, range, Some(index));
        }
        index
    }

    fn record(&mut self, place: PlaceId, range: Range, path: Option<usize>) {
        let count = self.body.places.len();
        self.leaves.ranges.resize(count, None);
        self.leaves.path_of.resize(count, None);
        self.leaves.ranges[place.index()] = Some(range);
        self.leaves.path_of[place.index()] = path;
    }

    /// The parts of `place`, each as a path.
    fn parts(&mut self, place: PlaceId, ty: TyId) -> Vec<usize> {
        match self.db.types.kind(ty) {
            TyKind::Own(to) => {
                let behind = self.place(place, Step::Deref, to);
                vec![self.path(behind, PathKind::Value), self.path(place, PathKind::Block)]
            }
            TyKind::Ref { to, .. } => {
                let behind = self.place(place, Step::Deref, to);
                vec![self.path(behind, PathKind::Value)]
            }
            TyKind::Array(elem, len) => {
                let len = self.db.types.value(len).as_constant().unwrap_or(0);
                self.array_parts(place, elem, u64::try_from(len).unwrap_or(0))
            }
            _ if self.wanted.contains_key(&place) => {
                let mut variants = self.wanted[&place].clone();
                variants.sort();
                let mut parts: Vec<usize> = variants
                    .into_iter()
                    .map(|variant| self.path(variant, PathKind::Value))
                    .collect();
                parts.push(self.path(place, PathKind::Rest));
                parts
            }
            _ => {
                let held = kinds::held_by_value(self.db, self.env, ty);
                let mut parts = Vec::with_capacity(held.len());
                for (index, ty) in held.into_iter().enumerate() {
                    let field = self.place(place, Step::Field(index as u32), ty);
                    parts.push(self.path(field, PathKind::Value));
                }
                parts
            }
        }
    }

    /// An array is cut where the patterns on it begin and end a part.
    fn array_parts(&mut self, place: PlaceId, elem: TyId, len: u64) -> Vec<usize> {
        let wanted = self.wanted.get(&place).cloned().unwrap_or_default();
        let bounds = |step: Step| match step {
            Step::FromStart(index) => (u64::from(index), u64::from(index) + 1),
            Step::FromEnd { back: count, .. } => (
                len.saturating_sub(count.into()),
                len.saturating_sub(u64::from(count) - 1),
            ),
            Step::Middle { front, back } => (u64::from(front), len.saturating_sub(back.into())),
            _ => (0, len),
        };
        let mut cuts = vec![0, len];
        for &part in &wanted {
            let (start, end) = bounds(self.body[part].step);
            cuts.extend([start.min(len), end.min(len)]);
        }
        cuts.sort_unstable();
        cuts.dedup();
        let mut parts = Vec::with_capacity(cuts.len());
        for pair in cuts.windows(2) {
            let (start, end) = (pair[0], pair[1]);
            let own = wanted
                .iter()
                .find(|&&part| bounds(self.body[part].step) == (start, end));
            let part = match own {
                Some(&own) => own,
                None if (end - start) == 1 => self.place(place, Step::FromStart(start as u32), elem),
                None => {
                    let count = crate::types::value::Value::constant(i128::from(end - start));
                    let count = self.db.types.intern_value(count);
                    let ty = self.db.types.intern(TyKind::Array(elem, count));
                    let step = Step::Middle { front: start as u32, back: (len - end) as u32 };
                    self.place(place, step, ty)
                }
            };
            parts.push(self.path(part, PathKind::Value));
        }
        for part in wanted {
            if self.leaves.path_of.get(part.index()).copied().flatten().is_some() {
                continue;
            }
            let (start, end) = bounds(self.body[part].step);
            let first = cuts.iter().position(|&cut| cut == start).unwrap_or(0);
            let last = cuts.iter().position(|&cut| cut == end).unwrap_or(first);
            let range = match first < last {
                true => Range {
                    start: self.leaves.paths[parts[first]].range.start,
                    end: self.leaves.paths[parts[last - 1]].range.end,
                },
                false => Range { start: 0, end: 0 },
            };
            self.record(part, range, None);
        }
        parts
    }

    /// Whether a variant that is not a path of its own holds something that is
    /// dropped.
    fn rest_drops(&mut self, place: PlaceId, ty: TyId) -> bool {
        let wanted = self.wanted.get(&place).cloned().unwrap_or_default();
        let held = kinds::held_by_value(self.db, self.env, ty);
        let is_wanted = |index: usize| {
            wanted
                .iter()
                .any(|&part| self.body[part].step == Step::Payload(index as u32))
        };
        let rest: Vec<TyId> = held
            .into_iter()
            .enumerate()
            .filter(|&(index, _)| !is_wanted(index))
            .map(|(_, ty)| ty)
            .collect();
        rest.into_iter().any(|ty| self.needs_drop(ty))
    }

    /// The place of the whole of `local`, which is made when no statement names
    /// it, as for one that is only an index.
    pub fn local_place(&mut self, local: LocalId) -> PlaceId {
        *self.whole[local.index()].get_or_insert_with(|| {
            let ty = self.body[local].ty;
            self.body
                .places
                .push(Place { parent: None, step: Step::Local(local), ty });
            PlaceId::from_index(self.body.places.len() - 1)
        })
    }

    /// The part of `parent` at `step`, which is made when no statement names it.
    pub fn place(&mut self, parent: PlaceId, step: Step, ty: TyId) -> PlaceId {
        if let Some(&place) = self.places.get(&(parent, step)) {
            return place;
        }
        let place = self.body.add_place(parent, step, ty);
        self.places.insert((parent, step), place);
        place
    }
}

impl Leaves {
    /// The leaves of `place`, or of the smallest path that it is in, which is
    /// given too.
    pub fn around(&self, body: &Body, place: PlaceId) -> Option<(PlaceId, Range)> {
        let mut place = place;
        loop {
            if let Some(range) = self.ranges[place.index()] {
                return Some((place, range));
            }
            place = body[place].parent?;
        }
    }

    /// Calls `f` with each range of leaves that holds nothing once the value in
    /// `place` is moved out. A union that held one variant has nothing else, so
    /// it is all of the union, but for what else its payload holds.
    pub fn moved(&self, body: &Body, place: PlaceId, mut f: impl FnMut(Range)) {
        let Some((mut part, range)) = self.around(body, place) else { return };
        f(range);
        while let Some(parent) = body[part].parent {
            if let (Step::Payload(_), Some(own), Some(all)) =
                (body[part].step, self.exactly(part), self.exactly(parent))
            {
                f(Range { start: all.start, end: own.start });
                f(Range { start: own.end, end: all.end });
            }
            part = parent;
        }
    }

    /// The leaves of `place`, when it is a path.
    pub fn exactly(&self, place: PlaceId) -> Option<Range> {
        self.ranges[place.index()]
    }

    pub fn path(&self, place: PlaceId) -> Option<usize> {
        self.path_of[place.index()]
    }

    /// The leaf of the heap block of the `*own` in `place`, when it is split.
    pub fn block(&self, place: PlaceId) -> Option<usize> {
        let &last = self.paths[self.path(place)?].parts.last()?;
        (self.paths[last].kind == PathKind::Block).then_some(self.paths[last].range.start)
    }

    /// The whole of `local`, when it is followed.
    pub fn local(&self, local: LocalId) -> Option<&Path> {
        self.locals[local.index()].map(|path| &self.paths[path])
    }

    /// The path of each local that is followed, in the order they are declared.
    pub fn locals(&self) -> impl DoubleEndedIterator<Item = &usize> {
        self.locals.iter().flatten()
    }

    pub fn len(&self) -> usize {
        self.drops.len()
    }
}
