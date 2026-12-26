//! Which places hold a value at each point (spec 10.2.3), and what follows from
//! it: a place is read only while it holds one, a value moved out is gone, and
//! each drop drops exactly what is left (spec 10.4).
//!
//! `leaves` splits each local into the parts that are moved or assigned on their
//! own. For each leaf, four things are known at each point:
//!
//! - `INIT`: on some way here, it holds a value;
//! - `UNINIT`: on some way here, it holds none;
//! - `LIVE`: on some way here, it holds something whose drop runs code. A `?T`
//!   that was found to be `.none` holds a value, and nothing to drop.
//! - `GIVEN`: on some way here, it was assigned since it was declared, whether or
//!   not that value was moved out.
//!
//! Another way to a point only makes more of them true, so going round the blocks
//! until none changes ends (`flow`). A last walk through each block then reports
//! what is wrong, and narrows each drop (`Reporter`).
//!
//! Where ways join, a leaf with `UNINIT` holds nothing, whatever else is known of
//! it: a way that still has something in it drops that just before (spec
//! 10.4.11). The last walk finds these drops too. So nothing at run time says
//! what is left.
//!
//! A local that is never moved and that is declared with a value always holds
//! one, so most locals are not followed at all.

mod leaves;
#[cfg(test)]
mod tests;

use std::borrow::Cow;

use hex_syntax::{fx::HashMap, index::Idx, list::List, span::Span};

use self::leaves::{Leaves, Path, PathKind, Range, Splitter};
use super::{
    AsmBind, AsmId, Block, BlockId, Body, Exit, LocalId, Lowered, MirErrorKind, Operand, Owner, Part, PlaceId, Step,
    Stmt, Value,
    names::{self, root},
};
use crate::{
    bodies::tree::Body as Tree,
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    source::FileId,
    types::{
        kinds,
        ty::{Field, TyId, TyKind},
    },
};

/// Checks each body of `def`, and makes its drops exact.
pub fn check(db: &mut Db, def: DefId, lowered: &mut Lowered) {
    let tree = db.body(def);
    let file = db.def(def).file;
    let Lowered { body, closures, computed, diagnostics } = lowered;
    for body in body.iter_mut().chain(closures).chain(computed) {
        body_moves(db, &tree, def, file, body, diagnostics);
    }
}

fn body_moves(db: &mut Db, tree: &Tree, def: DefId, file: FileId, body: &mut Body, errors: &mut Vec<Diagnostic>) {
    let Some(followed) = Followed::new(db, def, body) else { return };
    let starts = flow(body, &followed);
    let mut reporter = Reporter {
        db,
        tree,
        file,
        body,
        followed: &followed,
        errors,
        reported: Vec::new(),
        before: Vec::new(),
        drops: Vec::new(),
        ways: Vec::new(),
        unread: Vec::new(),
    };
    reporter.walk(&starts);
    let Reporter { drops, ways, unread, .. } = reporter;
    for (stmt, parts) in drops {
        let parts = body.lists.parts.alloc(&parts);
        body.stmts[stmt] = Stmt::Drop(parts);
    }
    for (asm, bind) in unread {
        if let AsmBind::Out { reads, .. } = &mut body.asms[asm.index()].binds[bind].1 {
            *reads = false;
        }
    }
    let mut added = HashMap::default();
    for (from, way, parts) in ways {
        let parts = body.lists.parts.alloc(&parts);
        added.insert(end_of_way(body, from, way), parts);
    }
    body.rewrite(&added, |stmt| matches!(stmt, Stmt::Drop(parts) if parts.is_empty()));
}

/// The block that ends by going the way with the index `way` out of `from`, and
/// no other: `from`, or a new one on that way.
fn end_of_way(body: &mut Body, from: BlockId, way: usize) -> BlockId {
    let new = BlockId::from_index(body.blocks.len());
    let Block { exit, span, .. } = &mut body.blocks[from.index()];
    let to = match exit {
        Exit::Switch { cases, otherwise, .. } => match body.lists.cases.get_mut(*cases).get_mut(way) {
            Some((_, to)) => to,
            None => otherwise,
        },
        _ => return from,
    };
    let to = std::mem::replace(to, new);
    let span = *span;
    body.blocks
        .push(Block { stmts: List::EMPTY, exit: Exit::Goto(to), span });
    new
}

// -------------------------------------------------------------------------
// What a statement does

/// One thing that a statement does to a place, in the order it does them.
#[derive(Clone, Copy, Debug)]
enum Effect {
    /// Reads or borrows it, or goes through it.
    Use(PlaceId),
    Move(PlaceId),
    /// Reads a number that is an index on the way to a place.
    Index(LocalId),
    /// Gives it a value.
    Write(PlaceId),
    /// Writes the register with this index of an assembly block, after reading
    /// it when the place holds a value.
    Out(AsmId, usize, PlaceId),
    /// Drops what is left in it.
    Drop(PlaceId),
    End(LocalId),
}

/// Calls `f` with each effect of `stmt`, in order.
fn effects(body: &Body, stmt: Stmt, f: &mut dyn FnMut(Effect)) {
    let f = &mut |effect| {
        if let Effect::Use(place) | Effect::Move(place) | Effect::Write(place) | Effect::Out(_, _, place) = effect {
            indexes(body, place, f);
        }
        f(effect);
    };
    let operand = |operand: Operand, f: &mut dyn FnMut(Effect)| match operand {
        Operand::Copy(place) => f(Effect::Use(place)),
        Operand::Move(place) => f(Effect::Move(place)),
        Operand::Const(_) => {}
    };
    match stmt {
        Stmt::Set { to, value } => {
            match value {
                Value::Use(a) | Value::Unary(_, a) | Value::Convert(_, a) => operand(a, f),
                Value::Variant { payload: a, .. } | Value::Repeat { value: a, .. } => operand(a, f),
                Value::Binary(_, a, b) => {
                    operand(a, f);
                    operand(b, f);
                }
                Value::Build(parts) => body[parts].iter().for_each(|&part| operand(part, f)),
                Value::Borrow { place, only, .. } => match only.is_empty() {
                    true => f(Effect::Use(place)),
                    false => body[only].iter().for_each(|&place| f(Effect::Use(place))),
                },
                Value::Tag(place) | Value::Len(place) | Value::TypeOf(place) => f(Effect::Use(place)),
                // It reads only the pointers on the way.
                Value::Address { place, .. } => {
                    let mut part = Some(place);
                    while let Some(here) = part {
                        part = body[here].parent;
                        if let (Step::Deref, Some(pointer)) = (body[here].step, part) {
                            f(Effect::Use(pointer));
                            break;
                        }
                    }
                }
            }
            f(Effect::Write(to));
        }
        Stmt::Call { to, args, .. } => {
            body[args].iter().for_each(|&arg| operand(arg, f));
            f(Effect::Write(to));
        }
        Stmt::Drop(parts) => {
            for &part in &body[parts] {
                if let Part::Value(place) = part {
                    f(Effect::Drop(place));
                }
            }
        }
        Stmt::Bounds(place) => {
            if let Some(parent) = body[place].parent {
                f(Effect::Use(parent));
            }
        }
        Stmt::End(local) => f(Effect::End(local)),
        Stmt::Use(place) => f(Effect::Use(place)),
        Stmt::Asm(asm) => {
            for &(_, bind) in &body[asm].binds {
                if let AsmBind::In(value) = bind {
                    operand(value, f);
                }
            }
            for (index, &(_, bind)) in body[asm].binds.iter().enumerate() {
                if let AsmBind::Out { place, .. } = bind {
                    f(Effect::Out(asm, index, place));
                }
            }
        }
    }
}

/// Calls `f` for each index on the way to `place`.
fn indexes(body: &Body, place: PlaceId, f: &mut dyn FnMut(Effect)) {
    let mut here = body[place];
    while let Some(parent) = here.parent {
        match here.step {
            Step::Index(index) => f(Effect::Index(index)),
            Step::Range { start, end } => [start, end].into_iter().for_each(|index| f(Effect::Index(index))),
            _ => {}
        }
        here = body[parent];
    }
}

// -------------------------------------------------------------------------
// What is followed

struct Followed {
    leaves: Leaves,
    /// For each block that ends by a test of a tag, what it tells.
    tests: HashMap<BlockId, Test>,
    /// The leaves that each parameter with a field list does not list.
    unlisted: Vec<usize>,
}

/// A test of the tag of the union in some leaves.
struct Test {
    range: Range,
    /// Whether nothing in the union is dropped when it goes to each case, in
    /// order, and at last when it goes to `otherwise`.
    idle: Vec<bool>,
}

impl Test {
    /// What is known after going the way with the index `way`, when `state` is
    /// known before.
    fn on_way<'a>(&self, state: &'a State, way: usize) -> Cow<'a, State> {
        let mut state = Cow::Borrowed(state);
        if self.idle.get(way) == Some(&true) {
            state.to_mut().idle(self.range);
        }
        state
    }
}

impl Followed {
    /// `None` when nothing in `body` has to be followed.
    fn new(db: &mut Db, def: DefId, body: &mut Body) -> Option<Followed> {
        let used = match body.owner {
            Owner::Def(def) if db.def(def).kind == DefKind::Fn => db.signature(def).used.clone(),
            _ => Vec::new(),
        };
        let mut listed = vec![false; body.locals.len()];
        for (param, used) in body.param_ids().zip(&used) {
            listed[param.index()] = !used.is_empty();
        }
        let mut splitter = Splitter::new(db, Some(db.env_of(def)), body, listed);
        let is_followed = splitter.followed();
        if !is_followed.contains(&true) {
            return None;
        }
        // Each place that is moved, dropped, or tested, or written (`true`).
        let mut wanted: Vec<(PlaceId, bool)> = Vec::new();
        for &stmt in &splitter.body.stmts {
            effects(splitter.body, stmt, &mut |effect| match effect {
                Effect::Move(place) | Effect::Drop(place) => wanted.push((place, false)),
                Effect::Write(place) | Effect::Out(_, _, place) => wanted.push((place, true)),
                Effect::Use(_) | Effect::Index(_) | Effect::End(_) => {}
            });
        }
        let tested = tags_tested(splitter.body);
        wanted.extend(tested.iter().map(|&(_, place)| (place, false)));
        let mut fields = Vec::new();
        for (param, used) in splitter.body.param_ids().zip(used) {
            for path in splitter.db.types.list(used).to_vec() {
                fields.extend(splitter.field_behind(param, path));
            }
        }
        wanted.extend(fields.iter().map(|&place| (place, false)));
        for (place, is_write) in wanted {
            if root(splitter.body, place).is_some_and(|local| is_followed[local.index()]) {
                splitter.want(place, is_write);
            }
        }
        for (index, _) in is_followed.iter().enumerate().filter(|&(_, is_followed)| *is_followed) {
            splitter.add(LocalId::from_index(index));
        }
        let mut tests = HashMap::default();
        for (block, place) in tested {
            if let Some(range) = splitter.leaves.exactly(place) {
                let idle = splitter.idle(block, place);
                tests.insert(block, Test { range, idle });
            }
        }
        let listed = std::mem::take(&mut splitter.listed);
        let leaves = splitter.finish();
        let mut unlisted = Vec::new();
        for param in body.param_ids().filter(|param| listed[param.index()]) {
            let Some(path) = leaves.local(param) else { continue };
            unlisted.extend(path.range.iter().filter(|&leaf| {
                let mut listed = fields.iter().filter_map(|&place| leaves.exactly(place));
                !listed.any(|range| range.has(leaf))
            }));
        }
        Some(Followed { leaves, tests, unlisted })
    }
}

/// The blocks that end by a test of a tag that they just read, with the place of
/// the union.
fn tags_tested(body: &Body) -> Vec<(BlockId, PlaceId)> {
    let mut found = Vec::new();
    for id in body.block_ids() {
        let block = body[id];
        if let Exit::Switch { on: Operand::Copy(tag), .. } = block.exit
            && let Some(&Stmt::Set { to, value: Value::Tag(union) }) = body[block.stmts].last()
            && (to == tag)
        {
            found.push((id, union));
        }
    }
    found
}

impl Splitter<'_> {
    /// Whether each local is followed: one that is moved, or declared with no
    /// value, or whose field list leaves out some fields. A temporary is moved
    /// once, so it only matters what is left of it.
    fn followed(&mut self) -> Vec<bool> {
        let mut is_moved = vec![false; self.body.locals.len()];
        for &stmt in &self.body.stmts {
            effects(self.body, stmt, &mut |effect| {
                if let Effect::Move(place) = effect
                    && let Some(local) = root(self.body, place)
                {
                    is_moved[local.index()] = true;
                }
            });
        }
        let params = self.body.params;
        let mut is_followed = Vec::with_capacity(is_moved.len());
        for (index, is_moved) in is_moved.into_iter().enumerate() {
            let local = self.body.locals[index];
            let is_temp = local.name.is_none() && !(1..=params).contains(&index);
            is_followed.push(match is_temp {
                true => is_moved && self.needs_drop(self.body.tables[local.ty]),
                false => is_moved || local.late || self.listed[index],
            });
        }
        is_followed
    }

    /// The field at `path` behind the reference in `param`.
    fn field_behind(&mut self, param: LocalId, path: List<Field>) -> Option<PlaceId> {
        let place = self.local_place(param);
        let ty = self.body.tables[self.body[param].ty];
        let TyKind::Ref { to, .. } = self.db.types.kind(ty) else { return None };
        let mut ty: TyId = to;
        let mut place = self.place(place, Step::Deref, ty);
        for name in self.db.types.list(path).to_vec() {
            let (index, field) = kinds::field_of(self.db, self.env, ty, name)?;
            ty = field;
            place = self.place(place, Step::Field(index), ty);
        }
        Some(place)
    }

    /// For each way that the test at the end of `block` goes, whether what the
    /// union in `place` then holds needs no drop.
    fn idle(&mut self, block: BlockId, place: PlaceId) -> Vec<bool> {
        let Exit::Switch { cases, .. } = self.body[block].exit else { return Vec::new() };
        let cases: Vec<i128> = self.body[cases].iter().map(|&(value, _)| value).collect();
        let ty = self.body.tables[self.body[place].ty];
        let held = kinds::held_by_value(self.db, self.env, ty);
        let tags: Vec<i128> = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => self.db.fields(def).tags.clone(),
            _ => (0..held.len()).map(|index| index as i128).collect(),
        };
        // The `drop` of the union itself runs whatever it holds.
        let has_drop = self.has_drop(ty);
        let mut idle = vec![!has_drop; cases.len() + 1];
        for (tag, ty) in tags.into_iter().zip(held) {
            let way = cases.iter().position(|&case| case == tag).unwrap_or(cases.len());
            if self.needs_drop(ty) {
                idle[way] = false;
            }
        }
        idle
    }
}

// -------------------------------------------------------------------------
// The flow of what is known

const INIT: usize = 0;
const UNINIT: usize = 1;
const LIVE: usize = 2;
const GIVEN: usize = 3;

/// What is known at one point: a bit for each leaf, for each of the four.
#[derive(Clone, PartialEq, Eq)]
struct State {
    words: Vec<u64>,
    /// How many words each of the four has.
    width: usize,
}

impl State {
    fn new(leaves: usize) -> State {
        let width = leaves.div_ceil(64);
        State { words: vec![0; width * 4], width }
    }

    fn set(&mut self, what: usize, leaf: usize, value: bool) {
        let word = &mut self.words[(what * self.width) + (leaf / 64)];
        let bit = 1u64 << (leaf % 64);
        match value {
            true => *word |= bit,
            false => *word &= !bit,
        }
    }

    fn has(&self, what: usize, leaf: usize) -> bool {
        (self.words[(what * self.width) + (leaf / 64)] & (1u64 << (leaf % 64))) != 0
    }

    fn any(&self, what: usize, range: Range) -> bool {
        range.iter().any(|leaf| self.has(what, leaf))
    }

    fn all(&self, what: usize, range: Range) -> bool {
        range.iter().all(|leaf| self.has(what, leaf))
    }

    /// Adds what is known on another way here, and gives whether it is new.
    /// Where the two leave different parts of one of `units`, none of it is left.
    fn join(&mut self, other: &State, units: &[Range]) -> bool {
        let mut changed = false;
        for &unit in units {
            if unit
                .iter()
                .any(|leaf| self.has(UNINIT, leaf) != other.has(UNINIT, leaf))
            {
                changed |= !self.all(UNINIT, unit);
                unit.iter().for_each(|leaf| self.set(UNINIT, leaf, true));
            }
        }
        for (own, new) in self.words.iter_mut().zip(&other.words) {
            changed |= (*own | new) != *own;
            *own |= new;
        }
        changed
    }

    /// Whether a leaf that holds something here holds nothing in `next`.
    fn loses(&self, next: &State) -> bool {
        let words = (UNINIT * self.width)..((UNINIT + 1) * self.width);
        let mut words = self.words[words.clone()].iter().zip(&next.words[words]);
        words.any(|(here, next)| (!here & next) != 0)
    }

    fn fill(&mut self, range: Range, drops: &[bool]) {
        for leaf in range.iter() {
            self.set(INIT, leaf, true);
            self.set(UNINIT, leaf, false);
            self.set(LIVE, leaf, drops[leaf]);
            self.set(GIVEN, leaf, true);
        }
    }

    fn empty(&mut self, range: Range) {
        for leaf in range.iter() {
            self.set(INIT, leaf, false);
            self.set(UNINIT, leaf, true);
            self.set(LIVE, leaf, false);
        }
    }

    /// What it holds needs no drop.
    fn idle(&mut self, range: Range) {
        for leaf in range.iter() {
            self.set(LIVE, leaf, false);
        }
    }

    fn apply(&mut self, body: &Body, followed: &Followed, effect: Effect) {
        let leaves = &followed.leaves;
        match effect {
            Effect::Use(_) | Effect::Index(_) => {}
            Effect::Move(place) => leaves.moved(body, place, |range| self.empty(range)),
            Effect::Write(place) | Effect::Out(_, _, place) => {
                if let Some(range) = leaves.exactly(place) {
                    self.fill(range, &leaves.drops);
                }
            }
            Effect::Drop(place) => {
                if let Some(range) = leaves.exactly(place) {
                    self.empty(range);
                }
            }
            Effect::End(local) => {
                if let Some(path) = leaves.local(local) {
                    self.empty(path.range);
                    path.range.iter().for_each(|leaf| self.set(GIVEN, leaf, false));
                }
            }
        }
    }
}

/// What is known at the start of each block. `None` for one that no way leads
/// to, as after a test that only goes elsewhere.
fn flow(body: &Body, followed: &Followed) -> Vec<Option<State>> {
    let leaves = &followed.leaves;
    let mut first = State::new(leaves.len());
    for leaf in 0..leaves.len() {
        first.set(UNINIT, leaf, true);
    }
    for param in body.param_ids() {
        if let Some(path) = leaves.local(param) {
            first.fill(path.range, &leaves.drops);
        }
    }
    for &leaf in &followed.unlisted {
        first.empty(Range { start: leaf, end: leaf + 1 });
    }
    let mut starts: Vec<Option<State>> = vec![None; body.blocks.len()];
    starts[0] = Some(first);
    let mut is_waiting = vec![false; body.blocks.len()];
    is_waiting[0] = true;
    // A block comes after all that lead to it, but for the start of a loop.
    while is_waiting.contains(&true) {
        for index in 0..body.blocks.len() {
            if !std::mem::take(&mut is_waiting[index]) {
                continue;
            }
            let Some(mut state) = starts[index].clone() else { continue };
            let id = BlockId::from_index(index);
            for &stmt in &body[body[id].stmts] {
                effects(body, stmt, &mut |effect| state.apply(body, followed, effect));
            }
            let test = followed.tests.get(&id);
            for (way, to) in body[id].exit.targets(&body.lists).enumerate() {
                let to = to.index();
                let state = &*test.map_or(Cow::Borrowed(&state), |test| test.on_way(&state, way));
                match &mut starts[to] {
                    Some(own) => is_waiting[to] |= own.join(state, &leaves.units),
                    none => {
                        *none = Some(state.clone());
                        is_waiting[to] = true;
                    }
                }
            }
        }
    }
    starts
}

// -------------------------------------------------------------------------
// Reports

/// Where a value was moved out: the statement, and the place.
#[derive(Clone, Copy)]
struct Site {
    stmt: usize,
    place: PlaceId,
}

struct Reporter<'a> {
    db: &'a mut Db,
    tree: &'a Tree,
    file: FileId,
    body: &'a Body,
    followed: &'a Followed,
    errors: &'a mut Vec<Diagnostic>,
    /// The leaves that an error was reported about.
    reported: Vec<usize>,
    /// The blocks that lead to each block, once an error asks for them.
    before: Vec<Vec<usize>>,
    /// What each drop drops, by the index of its statement, when that is not
    /// all that it says.
    drops: Vec<(usize, Vec<Part>)>,
    /// What is dropped at the end of a block on one of its ways out, by the index
    /// of that way, since it is gone on another way to the same block.
    ways: Vec<(BlockId, usize, Vec<Part>)>,
    /// The registers of assembly blocks whose places hold no value before.
    unread: Vec<(AsmId, usize)>,
}

impl Reporter<'_> {
    fn walk(&mut self, starts: &[Option<State>]) {
        let body = self.body;
        for (id, start) in body.block_ids().zip(starts) {
            let Some(mut state) = start.clone() else { continue };
            for index in body[id].stmts.range() {
                effects(body, body.stmts[index], &mut |effect| {
                    self.check(&mut state, (id, index), effect);
                    state.apply(body, self.followed, effect);
                });
            }
            let end = (id, body[id].stmts.range().end);
            if let Exit::Switch {
                on: Operand::Copy(place) | Operand::Move(place), ..
            } = body[id].exit
            {
                indexes(body, place, &mut |effect| self.check(&mut state, end, effect));
                self.check(&mut state, end, Effect::Use(place));
            }
            let test = self.followed.tests.get(&id);
            for (way, to) in body[id].exit.targets(&body.lists).enumerate() {
                let Some(next) = &starts[to.index()] else { continue };
                if !state.loses(next) {
                    continue;
                }
                let state = test.map_or(Cow::Borrowed(&state), |test| test.on_way(&state, way));
                let mut parts = Vec::new();
                // The last declared is dropped first.
                for &path in self.followed.leaves.locals().rev() {
                    self.left(&state, Some(next), path, &mut parts);
                }
                if !parts.is_empty() {
                    self.ways.push((id, way, parts));
                }
            }
        }
    }

    /// Where the statement `at` is from, or the exit of the block after its last.
    fn span(&self, at: (BlockId, usize)) -> Span {
        let block = self.body[at.0];
        match at.1 < block.stmts.range().end {
            true => self.body.spans[at.1],
            false => block.span,
        }
    }

    fn error(&mut self, span: Span, kind: MirErrorKind) {
        self.errors.push(Diagnostic::mir(self.file, span, kind));
    }

    fn check(&mut self, state: &mut State, at: (BlockId, usize), effect: Effect) {
        let leaves = &self.followed.leaves;
        if let Effect::Write(place) | Effect::Drop(place) = effect
            && let Some(leaf) = self.unlisted_in(place)
        {
            if !self.reported.contains(&leaf) {
                self.reported.push(leaf);
                let kind = self.outside_list(leaf, place);
                self.error(self.span(at), kind);
            }
            return;
        }
        if let Effect::Write(place) | Effect::Drop(place) | Effect::Out(_, _, place) = effect {
            self.reached(state, at, place);
        }
        match effect {
            Effect::Use(place) | Effect::Move(place) => self.used(state, at, place),
            Effect::Index(local) => {
                if let Some(path) = leaves.local(local) {
                    self.used(state, at, path.place);
                }
            }
            Effect::Write(place) => match leaves.exactly(place) {
                Some(range) => self.assigned(state, at, place, range),
                None => self.used(state, at, place),
            },
            Effect::Out(asm, index, place) => match leaves.exactly(place) {
                Some(range) if state.all(UNINIT, range) => {
                    self.unread.push((asm, index));
                    self.assigned(state, at, place, range);
                }
                Some(range) => {
                    self.used(state, at, place);
                    self.assigned(state, at, place, range);
                }
                None => self.used(state, at, place),
            },
            Effect::Drop(place) => match leaves.path(place) {
                Some(path) => {
                    if self.is_replaced(at.1, place) {
                        self.assigned(state, at, place, leaves.paths[path].range);
                    }
                    let mut parts = Vec::new();
                    self.left(state, None, path, &mut parts);
                    if !matches!(parts[..], [Part::Value(own)] if own == place) {
                        self.drops.push((at.1, parts));
                    }
                }
                None => self.used(state, at, place),
            },
            Effect::End(_) => {}
        }
    }

    /// `place` is given a value. One that is not `mut` gets a single one.
    fn assigned(&mut self, state: &State, at: (BlockId, usize), place: PlaceId, range: Range) {
        let Some(local) = root(self.body, place) else { return };
        let data = self.body[local];
        if data.late && !data.mutable && state.any(GIVEN, range) {
            let name = self.name(place);
            self.error(self.body.spans[at.1], MirErrorKind::AssignedTwice { name });
        }
    }

    /// `place` is read, borrowed, or gone through, so it must hold a value.
    fn used(&mut self, state: &mut State, at: (BlockId, usize), place: PlaceId) {
        let Some((path, range)) = self.followed.leaves.around(self.body, place) else { return };
        if let Some(leaf) = range.iter().find(|&leaf| state.has(UNINIT, leaf)) {
            self.no_value(state, at, path, leaf);
        }
    }

    /// `place` is written, which goes through each `*own` on the way to it.
    fn reached(&mut self, state: &mut State, at: (BlockId, usize), place: PlaceId) {
        let mut here = place;
        while let Some(parent) = self.body[here].parent {
            if self.body[here].step == Step::Deref
                && let Some(block) = self.followed.leaves.block(parent)
                && state.has(UNINIT, block)
            {
                self.no_value(state, at, parent, block);
            }
            here = parent;
        }
    }

    /// Reports that `path` is used while its `leaf` may hold no value.
    fn no_value(&mut self, state: &mut State, at: (BlockId, usize), path: PlaceId, leaf: usize) {
        let Some(range) = self.followed.leaves.exactly(path) else { return };
        let is_sure = !state.has(INIT, leaf);
        // Reported once, it counts as there from here on.
        for leaf in range.iter() {
            state.set(INIT, leaf, true);
            state.set(UNINIT, leaf, false);
        }
        if self.reported.contains(&leaf) {
            return;
        }
        self.reported.push(leaf);
        let span = self.span(at);
        let kind = match self.moved_at(at, leaf) {
            Some(site) if site.stmt == at.1 && !self.is_earlier_in(site, path) => {
                MirErrorKind::MovedInLoop { name: self.name(self.moved(site.place)) }
            }
            Some(site) => {
                let line = self.line(self.body.spans[site.stmt]);
                let moved = self.moved(site.place);
                let name = self.name(moved);
                match (self.is_part_of(moved, path) && (moved != path), is_sure) {
                    (true, _) => MirErrorKind::PartMoved { whole: self.name(path), part: name, line },
                    (false, true) => MirErrorKind::Moved { name, line },
                    (false, false) => MirErrorKind::MaybeMoved { name, line },
                }
            }
            None if self.followed.unlisted.contains(&leaf) => self.outside_list(leaf, path),
            None if is_sure => MirErrorKind::NoValue { name: self.name(self.moved(self.leaf_place(leaf))) },
            None => MirErrorKind::MaybeNoValue { name: self.name(self.moved(self.leaf_place(leaf))) },
        };
        self.error(span, kind);
    }

    /// Whether the statement of `site` moves before it uses `place`, as
    /// `f(a, a)` does.
    fn is_earlier_in(&self, site: Site, place: PlaceId) -> bool {
        let mut moves = 0;
        effects(self.body, self.body.stmts[site.stmt], &mut |effect| match effect {
            Effect::Move(own) if own == site.place => moves += 1,
            Effect::Use(own) | Effect::Move(own) if own == place => moves += 1,
            _ => {}
        });
        moves > 1
    }

    /// Whether `part` is `whole`, or is in it.
    fn is_part_of(&self, part: PlaceId, whole: PlaceId) -> bool {
        let mut here = Some(part);
        while here.is_some_and(|here| here != whole) {
            here = here.and_then(|here| self.body[here].parent);
        }
        here.is_some()
    }

    /// The first leaf of `place` that a field list leaves out.
    fn unlisted_in(&self, place: PlaceId) -> Option<usize> {
        self.followed
            .leaves
            .exactly(place)?
            .iter()
            .find(|&leaf| self.followed.unlisted.contains(&leaf))
    }

    /// `place` is used, and has `leaf`, which the field list of its parameter
    /// leaves out.
    fn outside_list(&self, leaf: usize, place: PlaceId) -> MirErrorKind {
        let whole = |param: &LocalId| {
            let path = self.followed.leaves.local(*param)?;
            path.range.has(leaf).then_some(path.place)
        };
        let whole = self.body.param_ids().find_map(|param| whole(&param));
        let param = whole.map_or(String::new(), |whole| self.name(whole));
        // Behind the reference, it is the struct.
        match self.body[place].parent.is_none_or(|parent| Some(parent) == whole) {
            true => MirErrorKind::UsedWhole { param },
            false => MirErrorKind::Unlisted { param, name: self.name(place) },
        }
    }

    /// The largest place that has no value because `leaf` has none: the local,
    /// unless other parts of it have one.
    fn leaf_place(&self, leaf: usize) -> PlaceId {
        let holds = |path: &&Path| (path.kind == PathKind::Value) && path.range.has(leaf);
        let paths = self.followed.leaves.paths.iter().filter(holds);
        let smallest = paths.min_by_key(|path| path.range.end - path.range.start);
        smallest.map_or(PlaceId::from_index(0), |path| path.place)
    }

    /// Adds what is left of `path` to `out`, in the order that it is dropped (spec
    /// 10.4.9): all of it, or what is no longer there in `next`.
    fn left(&self, state: &State, next: Option<&State>, path: usize, out: &mut Vec<Part>) {
        let path = &self.followed.leaves.paths[path];
        let is_whole = !state.any(UNINIT, path.range);
        if is_whole && next.is_none_or(|next| next.all(UNINIT, path.range)) {
            if state.any(LIVE, path.range) || self.has_drop_in(path) {
                out.push(match path.kind {
                    PathKind::Block => Part::Block(path.place),
                    _ => Part::Value(path.place),
                });
            }
            return;
        }
        for &part in &path.parts {
            self.left(state, next, part, out);
        }
    }

    /// Whether the type of `path`, or of a part of it that is split too, has a
    /// `drop`. A leaf says so itself.
    fn has_drop_in(&self, path: &Path) -> bool {
        let paths = &self.followed.leaves.paths;
        path.has_drop || path.parts.iter().any(|&part| self.has_drop_in(&paths[part]))
    }

    /// Whether the drop `stmt` of `place` makes way for a new value.
    fn is_replaced(&self, stmt: usize, place: PlaceId) -> bool {
        match self.body.stmts.get(stmt + 1) {
            Some(&(Stmt::Set { to, .. } | Stmt::Call { to, .. })) => self.is_part_of(place, to),
            _ => false,
        }
    }

    /// The name of what is gone once the value in `place` is moved out: a union,
    /// when it is the payload (spec 10.17.4).
    fn moved(&self, place: PlaceId) -> PlaceId {
        let mut whole = place;
        let mut here = place;
        while let Some(parent) = self.body[here].parent {
            if matches!(self.body[here].step, Step::Payload(_)) {
                whole = parent;
            }
            here = parent;
        }
        whole
    }

    fn name(&self, place: PlaceId) -> String {
        names::name(self.db, self.tree, self.body, place).unwrap_or_else(|| "this value".to_string())
    }

    fn line(&self, span: Span) -> u32 {
        self.db.sources.get(self.file).line(span.start)
    }

    /// A move of `leaf` on some way to the statement `at`, the nearest one.
    fn moved_at(&mut self, at: (BlockId, usize), leaf: usize) -> Option<Site> {
        let body = self.body;
        if self.before.is_empty() {
            self.before = vec![Vec::new(); body.blocks.len()];
            for id in body.block_ids() {
                for to in body[id].exit.targets(&body.lists) {
                    self.before[to.index()].push(id.index());
                }
            }
        }
        let (block, index) = at;
        // At the exit of a block, every statement comes before.
        let end = (index + 1).min(body[block].stmts.range().end);
        let mut left = std::collections::VecDeque::from([(block.index(), body[block].stmts.range().start, end)]);
        let mut is_seen = vec![false; body.blocks.len()];
        let mut is_first = true;
        while let Some((block, start, end)) = left.pop_front() {
            let mut is_given = false;
            for stmt in (start..end).rev() {
                let is_own = is_first && (stmt == index);
                let mut site = None;
                effects(body, body.stmts[stmt], &mut |effect| match effect {
                    Effect::Move(place) => {
                        self.followed.leaves.moved(body, place, |range| {
                            if range.has(leaf) {
                                site = Some(Site { stmt, place });
                            }
                        });
                    }
                    // What the statement itself writes comes after what it asks
                    // about.
                    Effect::Write(place) if !is_own => {
                        let given = self.followed.leaves.exactly(place);
                        if given.is_some_and(|range| range.has(leaf)) {
                            site = None;
                            is_given = true;
                        }
                    }
                    _ => {}
                });
                if let Some(site) = site.filter(|site| !is_own || self.is_earlier_in(*site, site.place)) {
                    return Some(site);
                }
                if is_given {
                    break;
                }
            }
            is_first = false;
            if is_given {
                continue;
            }
            for &from in &self.before[block] {
                if !std::mem::replace(&mut is_seen[from], true) {
                    let range = body.blocks[from].stmts.range();
                    left.push_back((from, range.start, range.end));
                }
            }
        }
        None
    }
}
