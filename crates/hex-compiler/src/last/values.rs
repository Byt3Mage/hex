//! Whether every place holds a value when it is used: it was given one on each way
//! there, and what it held was not moved out or dropped since.
//!
//! The state of a local is a `Tree`, which is split into the parts of the local
//! where some are there and some are not. It is found for the start of each block by
//! going round the blocks until none changes, where a part is there only if it is on
//! each way.
//!
//! What a reference or a raw pointer points at is no part of the local, and neither
//! is an element whose index is known only when the program runs. A value that is
//! dropped there leaves a hole, which nothing may use and which is filled again
//! before the function returns.
//!
//! It does not see whether a payload is read of the variant that the tag tells of.

use std::collections::BTreeSet;

use hex_syntax::{index::Idx, list::List, span::Span};

use super::Found;
use crate::{
    db::Db,
    mir::{
        AsmBind, Body, Exit, LocalId, Operand, Part, PlaceId, Step, Stmt, Tables, Value,
        instance::{Code, Glue, Instance},
    },
    types::ty::{TyId, TyKind},
};

/// What is left of a value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Tree {
    Here,
    Gone,
    /// Each part of it on its own: the fields of a struct, the payloads of a union and
    /// then its tag, or what a `*own` points at and then its block.
    Split(Box<[Tree]>),
    /// The elements of an array, in runs that are alike: where each ends, and what is
    /// left of the elements in it.
    Runs(Vec<(u32, Tree)>),
}

/// How a part is reached in a `Tree`.
#[derive(Clone, Copy, Debug)]
enum Way {
    /// One part of this many.
    Part { index: u32, count: u32 },
    /// Some elements of an array of this many.
    Run { start: u32, end: u32, count: u32 },
}

/// Where a place is.
#[derive(Clone, Debug)]
struct Spot {
    local: LocalId,
    ways: Vec<Way>,
    /// Whether that is the place itself. If not, it is behind a pointer that is there,
    /// or in an array that is.
    is_exact: bool,
    /// How many of `ways` lead to each union and each `*own` on the way, whose tag or
    /// block must be there for what is in it to be a place at all.
    through: Vec<usize>,
    /// It is a field of a raw union, which is the union itself seen in another way.
    is_raw: bool,
}

/// What each local holds at one point.
#[derive(Clone, PartialEq, Eq)]
struct State {
    /// The locals that are there whole, one bit each.
    whole: Vec<u64>,
    /// Those of which some part is there, by their number.
    split: Vec<(u32, Tree)>,
    holes: Vec<PlaceId>,
}

pub struct Values<'a> {
    db: &'a mut Db,
    body: &'a Body,
    tables: &'a Tables,
    /// By place. `None` for one in a static.
    spots: Vec<Option<Spot>>,
    /// Whether a place has an index or a range on its way, by place.
    has_index: Vec<bool>,
    /// Whether the body ends what its parameter points at, as the drop of a type does.
    is_drop: bool,
    /// Whether the start of each block is known, so that what is wrong is.
    is_final: bool,
    found: Vec<Found>,
}

/// What is wrong with the values in `instance`.
pub fn check(db: &mut Db, instance: &Instance) -> Vec<Found> {
    let (body, tables) = (instance.body(), &instance.tables);
    let mut values = Values {
        db,
        body,
        tables,
        spots: Vec::with_capacity(body.places.len()),
        has_index: Vec::with_capacity(body.places.len()),
        is_drop: matches!(instance.code, Code::Glue(Glue::Drop(_) | Glue::Destruct(_))),
        is_final: false,
        found: Vec::new(),
    };
    for (index, place) in body.places.iter().enumerate() {
        let spot = values.spot(PlaceId::from_index(index));
        values.spots.push(spot);
        let is_index = matches!(place.step, Step::Index(_) | Step::Range { .. });
        let has_index = is_index || place.parent.is_some_and(|parent| values.has_index[parent.index()]);
        values.has_index.push(has_index);
    }
    values.body();
    values.found
}

impl Spot {
    fn local(local: LocalId) -> Spot {
        Spot {
            local,
            ways: Vec::new(),
            is_exact: true,
            through: Vec::new(),
            is_raw: false,
        }
    }
}

impl Tree {
    /// Whether all of it is there.
    fn is_whole(&self) -> bool {
        match self {
            Tree::Here => true,
            Tree::Gone => false,
            Tree::Split(parts) => parts.iter().all(Tree::is_whole),
            Tree::Runs(runs) => runs.iter().all(|(_, tree)| tree.is_whole()),
        }
    }

    /// Whether the part at `ways` is there whole.
    fn has(&self, ways: &[Way]) -> bool {
        let Some((way, rest)) = ways.split_first() else { return self.is_whole() };
        match (self, *way) {
            (Tree::Here, _) => true,
            (Tree::Gone, _) => false,
            (Tree::Split(parts), Way::Part { index, .. }) => parts[index as usize].has(rest),
            (Tree::Runs(runs), Way::Run { start, end, .. }) => {
                let mut from = 0;
                runs.iter().all(|&(to, ref tree)| {
                    let is_in = (from < end) && (start < to);
                    from = to;
                    !is_in || tree.has(rest)
                })
            }
            _ => unreachable!("a type has one kind of parts"),
        }
    }

    /// Makes the part at `ways` be `is`.
    fn set(&mut self, ways: &[Way], is: Tree) {
        let Some((way, rest)) = ways.split_first() else {
            *self = is;
            return;
        };
        if matches!(self, Tree::Here | Tree::Gone) {
            if *self == is {
                return;
            }
            let own = std::mem::replace(self, Tree::Gone);
            *self = match *way {
                Way::Part { count, .. } => Tree::Split(vec![own; count as usize].into()),
                Way::Run { count, .. } => Tree::Runs(vec![(count, own)]),
            };
        }
        match (self, *way) {
            (Tree::Split(parts), Way::Part { index, .. }) => parts[index as usize].set(rest, is),
            (Tree::Runs(runs), Way::Run { start, end, .. }) => {
                each_run(runs, start, end, |tree| tree.set(rest, is.clone()));
            }
            _ => unreachable!("a type has one kind of parts"),
        }
    }

    /// Keeps only what is in `other` as well.
    fn meet(&mut self, other: &Tree) {
        match (&mut *self, other) {
            (Tree::Gone, _) | (_, Tree::Here) => {}
            (Tree::Here, _) | (_, Tree::Gone) => *self = other.clone(),
            (Tree::Split(own), Tree::Split(other)) => {
                own.iter_mut().zip(other).for_each(|(own, other)| own.meet(other))
            }
            (Tree::Runs(own), Tree::Runs(other)) => {
                let mut start = 0;
                for &(end, ref tree) in other {
                    each_run(own, start, end, |own| own.meet(tree));
                    start = end;
                }
            }
            _ => unreachable!("a type has one kind of parts"),
        }
    }
}

/// Cuts `runs` at `start` and at `end`, and changes each run between the two.
fn each_run(runs: &mut Vec<(u32, Tree)>, start: u32, end: u32, mut change: impl FnMut(&mut Tree)) {
    let mut cut: Vec<(u32, Tree)> = Vec::with_capacity(runs.len() + 2);
    let mut from = 0;
    for (to, tree) in runs.drain(..) {
        let before = (from, start.min(to));
        let within = (start.max(from), end.min(to));
        let after = (end.max(from), to);
        for (first, last) in [before, within, after] {
            if first < last {
                let mut tree = tree.clone();
                if (first, last) == within {
                    change(&mut tree);
                }
                cut.push((last, tree));
            }
        }
        from = to;
    }
    *runs = cut;
}

impl State {
    fn new(locals: usize) -> State {
        State {
            whole: vec![0; locals.div_ceil(64)],
            split: Vec::new(),
            holes: Vec::new(),
        }
    }

    fn is_whole(&self, local: usize) -> bool {
        (self.whole[local / 64] & (1 << (local % 64))) != 0
    }

    fn has(&self, spot: &Spot) -> bool {
        self.has_at(spot.local, &spot.ways)
    }

    fn has_at(&self, local: LocalId, ways: &[Way]) -> bool {
        let local = local.index();
        if self.is_whole(local) {
            return true;
        }
        let split = self.split.iter().find(|&&(own, _)| own as usize == local);
        split.is_some_and(|(_, tree)| tree.has(ways))
    }

    /// Whether each tag and each block on the way to `spot` is there.
    fn leads_to(&self, spot: &Spot) -> bool {
        self.is_whole(spot.local.index())
            || spot.through.iter().all(|&len| {
                let mut ways = spot.ways[..len].to_vec();
                let Way::Part { count, .. } = spot.ways[len] else {
                    unreachable!("only a union and a `*own` are gone through");
                };
                // The tag or the block comes last.
                ways.push(Way::Part { index: count - 1, count });
                self.has_at(spot.local, &ways)
            })
    }

    fn set(&mut self, spot: &Spot, is: Tree) {
        let local = spot.local.index();
        let (word, bit) = (local / 64, 1 << (local % 64));
        let at = self.split.iter().position(|&(own, _)| own as usize == local);
        let mut tree = match at {
            Some(at) => self.split.swap_remove(at).1,
            None if self.is_whole(local) => Tree::Here,
            None => Tree::Gone,
        };
        tree.set(&spot.ways, is);
        self.whole[word] &= !bit;
        if tree.is_whole() {
            self.whole[word] |= bit;
        } else if tree != Tree::Gone {
            self.split.push((local as u32, tree));
        }
    }

    /// Keeps only what is in `other` as well, and gives whether that is less.
    fn meet(&mut self, other: &State) -> bool {
        if self.split.is_empty() && other.split.is_empty() && self.holes.is_empty() && other.holes.is_empty() {
            let mut is_less = false;
            for (own, other) in self.whole.iter_mut().zip(&other.whole) {
                is_less |= (*own & !other) != 0;
                *own &= other;
            }
            return is_less;
        }
        let before = self.clone();
        let split: Vec<u32> = self.split.iter().chain(&other.split).map(|&(local, _)| local).collect();
        for local in split {
            let tree = |state: &State| match state.split.iter().find(|&&(own, _)| own == local) {
                Some((_, tree)) => tree.clone(),
                None if state.is_whole(local as usize) => Tree::Here,
                None => Tree::Gone,
            };
            let mut own = tree(self);
            own.meet(&tree(other));
            self.set(&Spot::local(LocalId::from_index(local as usize)), own);
        }
        for (own, other) in self.whole.iter_mut().zip(&other.whole) {
            *own &= other;
        }
        for &hole in &other.holes {
            if !self.holes.contains(&hole) {
                self.holes.push(hole);
            }
        }
        self.split.sort_unstable_by_key(|&(local, _)| local);
        self.holes.sort_unstable();
        *self != before
    }
}

impl Values<'_> {
    fn ty(&self, place: PlaceId) -> TyId {
        self.tables[self.body[place].ty]
    }

    /// Where `place` is, from where its parent is.
    fn spot(&mut self, place: PlaceId) -> Option<Spot> {
        let here = self.body[place];
        let Some(parent) = here.parent else {
            return match here.step {
                Step::Local(local) => Some(Spot::local(local)),
                _ => None,
            };
        };
        let mut spot = self.spots[parent.index()].clone()?;
        if !spot.is_exact {
            return Some(spot);
        }
        let ty = self.ty(parent);
        let kind = self.db.types.kind(ty);
        spot.is_raw = false;
        let way = match (here.step, kind) {
            (Step::Field(_), TyKind::Named { def, .. }) if self.db.fields(def).raw => {
                spot.is_raw = true;
                return Some(spot);
            }
            (Step::Field(index), _) => {
                let count = self.db.held(ty).len() as u32;
                Some(Way::Part { index, count })
            }
            (Step::Payload(index), _) => {
                let count = (self.db.held(ty).len() as u32) + 1;
                spot.through.push(spot.ways.len());
                Some(Way::Part { index, count })
            }
            (Step::Deref, TyKind::Own(_)) => {
                spot.through.push(spot.ways.len());
                Some(Way::Part { index: 0, count: 2 })
            }
            (Step::FromStart(_) | Step::FromEnd { .. } | Step::Middle { .. }, TyKind::Array(..)) => {
                let count = self.db.types.array_len(ty);
                count.map(|count| match here.step {
                    Step::FromStart(index) => Way::Run { start: index, end: index + 1, count },
                    Step::FromEnd { back, .. } => Way::Run { start: count - back, end: count - back + 1, count },
                    Step::Middle { front, back } => Way::Run { start: front, end: count - back, count },
                    _ => unreachable!("these three are at fixed places"),
                })
            }
            _ => None,
        };
        match way {
            Some(way) => spot.ways.push(way),
            None => spot.is_exact = false,
        }
        Some(spot)
    }

    // ---------------------------------------------------------------------
    // The blocks

    fn body(&mut self) {
        let mut starts: Vec<Option<State>> = vec![None; self.body.blocks.len()];
        let mut first = State::new(self.body.locals.len());
        for local in self.body.param_ids() {
            first.whole[local.index() / 64] |= 1 << (local.index() % 64);
        }
        starts[0] = Some(first);
        let mut waiting = BTreeSet::from([0]);
        while let Some(index) = waiting.pop_first() {
            let mut state = starts[index].clone().expect("a block that waits has a start");
            self.block(index, &mut state);
            for to in self.body.blocks[index].exit.targets(&self.body.lists) {
                let is_less = match &mut starts[to.index()] {
                    Some(own) => own.meet(&state),
                    own => {
                        *own = Some(state.clone());
                        true
                    }
                };
                if is_less {
                    waiting.insert(to.index());
                }
            }
        }
        self.is_final = true;
        for (index, start) in starts.into_iter().enumerate() {
            if let Some(mut state) = start {
                self.block(index, &mut state);
            }
        }
    }

    fn block(&mut self, index: usize, state: &mut State) {
        let block = self.body.blocks[index];
        for at in block.stmts.range() {
            self.stmt(state, self.body.stmts[at], self.body.spans[at]);
        }
        match block.exit {
            Exit::Switch { on, .. } => self.operand(state, on, block.span),
            Exit::Return => {
                let result = Spot::local(LocalId::RESULT);
                if !state.has(&result) {
                    self.say(block.span, "the function returns no value");
                }
                if !self.is_drop && !state.holes.is_empty() {
                    self.say(block.span, "what was dropped behind a pointer has no new value");
                }
            }
            Exit::Goto(_) | Exit::Trap(_) | Exit::Unreachable => {}
        }
    }

    fn stmt(&mut self, state: &mut State, stmt: Stmt, span: Span) {
        match stmt {
            Stmt::Set { to, value } => {
                self.value(state, value, span);
                self.write(state, to, span);
            }
            Stmt::Call { to, args, .. } => {
                for &arg in &self.body[args] {
                    self.operand(state, arg, span);
                }
                self.write(state, to, span);
            }
            Stmt::Drop(parts) => {
                for &part in &self.body[parts] {
                    self.drop(state, part, span);
                }
            }
            Stmt::Bounds(place) => {
                let parent = self.body[place].parent.expect("an index is of a place");
                self.read(state, parent, span);
                self.indexes(state, place, span);
            }
            Stmt::End(local) => {
                state.set(&Spot::local(local), Tree::Gone);
            }
            Stmt::Use(place) => self.read(state, place, span),
            Stmt::Asm(asm) => {
                for &(_, bind) in &self.body[asm].binds {
                    match bind {
                        AsmBind::In(value) => self.operand(state, value, span),
                        AsmBind::Out { place, reads } if reads => self.read(state, place, span),
                        AsmBind::Out { .. } => {}
                    }
                }
                for &(_, bind) in &self.body[asm].binds {
                    if let AsmBind::Out { place, .. } = bind {
                        self.write(state, place, span);
                    }
                }
            }
        }
    }

    fn value(&mut self, state: &mut State, value: Value, span: Span) {
        match value {
            Value::Use(a) | Value::Unary(_, a) | Value::Convert(_, a) => self.operand(state, a, span),
            Value::Variant { payload: a, .. } | Value::Repeat { value: a, .. } => self.operand(state, a, span),
            Value::Binary(_, a, b) => {
                self.operand(state, a, span);
                self.operand(state, b, span);
            }
            Value::Build(parts) => {
                for &part in &self.body[parts] {
                    self.operand(state, part, span);
                }
            }
            Value::Borrow { place, only, .. } if only == List::EMPTY => self.read(state, place, span),
            Value::Borrow { only, .. } => {
                for &part in &self.body[only] {
                    self.read(state, part, span);
                }
            }
            // It may be of a place that is given a value through it, but the way there is
            // one that can be gone.
            Value::Address { place, .. } => self.reach(state, place, span),
            Value::Tag(place) | Value::Len(place) | Value::TypeOf(place) => self.read(state, place, span),
        }
    }

    // ---------------------------------------------------------------------
    // Places

    fn operand(&mut self, state: &mut State, operand: Operand, span: Span) {
        let place = match operand {
            Operand::Const(_) => return,
            Operand::Copy(place) => return self.read(state, place, span),
            Operand::Move(place) => place,
        };
        self.read(state, place, span);
        match &self.spots[place.index()] {
            Some(spot) if spot.is_exact => state.set(spot, Tree::Gone),
            _ if self.is_drop => state.holes.push(place),
            _ => self.say(span, "a value is moved out of where it cannot be"),
        }
    }

    /// `place` is used whole.
    fn read(&mut self, state: &State, place: PlaceId, span: Span) {
        self.reach(state, place, span);
        let is_there = self.spots[place.index()]
            .as_ref()
            .is_none_or(|spot| !spot.is_exact || state.has(spot));
        let is_hole = state.holes.iter().any(|&hole| self.overlap(hole, place));
        if !is_there || is_hole {
            self.say(span, "a place is used that holds no value");
        }
    }

    /// What leads to `place` is there: each pointer, tag, and index on the way.
    fn reach(&mut self, state: &State, place: PlaceId, span: Span) {
        if let Some(spot) = &self.spots[place.index()]
            && !((spot.is_exact || state.has(spot)) && state.leads_to(spot))
        {
            self.say(span, "a place is reached through one that holds no value");
        }
        self.indexes(state, place, span);
    }

    /// Each index on the way to `place` has a value.
    fn indexes(&mut self, state: &State, place: PlaceId, span: Span) {
        if !self.has_index[place.index()] {
            return;
        }
        let mut next = Some(place);
        while let Some(place) = next {
            let here = self.body[place];
            let locals = match here.step {
                Step::Index(index) => [Some(index), None],
                Step::Range { start, end } => [Some(start), Some(end)],
                _ => [None, None],
            };
            for local in locals.into_iter().flatten() {
                if !state.has(&Spot::local(local)) {
                    self.say(span, "an index has no value");
                }
            }
            next = here.parent;
        }
    }

    fn write(&mut self, state: &mut State, place: PlaceId, span: Span) {
        self.reach(state, place, span);
        if let Step::Local(index) = self.body[place].step {
            self.move_on(state, index, span);
        }
        match &self.spots[place.index()] {
            Some(spot) if spot.is_exact => {
                let is_lost = spot.is_raw && !state.has(spot);
                state.set(spot, Tree::Here);
                if is_lost {
                    self.say(span, "a field of a raw union is written that holds no value");
                }
            }
            _ => {
                let holes = std::mem::take(&mut state.holes);
                let is_left = |hole: &PlaceId| !self.is_part_of(*hole, place);
                state.holes = holes.into_iter().filter(is_left).collect();
            }
        }
    }

    /// The local `index` gets another value, so an element at it is another one. The drop of
    /// an array goes through its elements in this way. Nothing else may lose track of an
    /// element that is gone.
    fn move_on(&mut self, state: &mut State, index: LocalId, span: Span) {
        let holes = state.holes.len();
        let mut left = std::mem::take(&mut state.holes);
        left.retain(|&hole| !self.is_at(hole, index));
        state.holes = left;
        if !self.is_drop && (state.holes.len() != holes) {
            self.say(span, "an element that was dropped has no new value");
        }
    }

    /// Whether the way to `place` has an index or a range that is in the local `index`.
    fn is_at(&self, place: PlaceId, index: LocalId) -> bool {
        let mut next = Some(place);
        while let Some(place) = next {
            let here = self.body[place];
            let is_own = match here.step {
                Step::Index(own) => own == index,
                Step::Range { start, end } => (start == index) || (end == index),
                _ => false,
            };
            if is_own {
                return true;
            }
            next = here.parent;
        }
        false
    }

    fn drop(&mut self, state: &mut State, part: Part, span: Span) {
        let (Part::Value(place) | Part::Block(place)) = part;
        self.reach(state, place, span);
        let Some(spot) = self.spots[place.index()].as_ref().filter(|spot| spot.is_exact) else {
            let is_hole = state.holes.iter().any(|&hole| match part {
                Part::Value(_) => self.overlap(hole, place),
                Part::Block(_) => self.is_part_of(place, hole),
            });
            if is_hole {
                self.say(span, "a value is dropped twice");
            }
            state.holes.push(place);
            return;
        };
        let is_there = match part {
            Part::Value(_) => state.has(spot),
            Part::Block(_) => {
                let mut ways = spot.ways.clone();
                ways.push(Way::Part { index: 1, count: 2 });
                state.has_at(spot.local, &ways)
            }
        };
        state.set(spot, Tree::Gone);
        if !is_there {
            self.say(span, "a value is dropped that is not there");
        }
    }

    /// Whether one of the two is in the other.
    fn overlap(&self, a: PlaceId, b: PlaceId) -> bool {
        self.is_part_of(a, b) || self.is_part_of(b, a)
    }

    fn is_part_of(&self, part: PlaceId, whole: PlaceId) -> bool {
        let mut next = Some(part);
        while let Some(place) = next {
            if place == whole {
                return true;
            }
            next = self.body[place].parent;
        }
        false
    }

    fn say(&mut self, span: Span, what: &str) {
        if self.is_final {
            self.found.push(Found { span: Some(span), what: what.to_string() });
        }
    }
}
