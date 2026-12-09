//! Move checking: a value that was moved, or never assigned, is not used.
//!
//! The checker tracks *move paths*: a local followed by field, union
//! payload and optional-value steps, such as `s`, `s.v` or `u.payload(1)`.
//! These are the parts of a value held by value. A path stops at a
//! dereference or an index; moving out through either is an error, with
//! one exception below.
//!
//! The analysis runs forward over the blocks and keeps, at each point, the
//! paths that may hold no value: moved on some path here, or not assigned
//! yet. Where paths of control meet, a path that is gone on either side is
//! gone. Then, at each statement:
//!
//! - a read of a place is an error when a gone path overlaps it: when one
//!   is a prefix of the other. `s.v.len` after moving `s.v`, and `s` after
//!   moving `s.v`, both fail;
//! - a move of a place marks its path gone;
//! - an assignment to a path gives it a value again, along with every path
//!   inside it. Assigning to a part of a value that is gone as a whole is
//!   an error.
//!
//! A `let` declared without a value is assigned exactly once. The state
//! also keeps such locals that may already hold a value, joined the same
//! way, and assigning one of them again is an error.
//!
//! A `var` declared without a value may be given one a field at a time,
//! as `var p: Point; p.x = 1; p.y = 2;` does, and a `comptime for` over
//! `@field` in an instance. Such a local starts with its fields
//! unassigned rather than its whole value: every struct a field
//! assignment reaches into is split into its fields (`split_paths`), and
//! the fields at the ends of the splits start gone. Each assignment fills
//! its field, and a read of the whole, or of a struct inside it, needs
//! every field below it filled, by the overlap rule above. A union is
//! never split: a variant is assigned whole.
//!
//! Every path the body can lose is known before the walk: each local's
//! whole value, each path a move takes, and each field a split makes.
//! They are numbered in a table, grouped by local, so a state is three bit
//! sets: the paths that may be gone, those of them gone by a move rather
//! than never assigned, and the assign-once locals that may hold a value.
//! Joining states is a union. Blocks are visited in reverse postorder
//! until no entry state grows, then walked once more to report.
//!
//! When more than one gone path overlaps a use, the first in the table is
//! reported: a local's whole value comes before its parts, parts come in
//! the order the body first moves them, and split fields come last.
//!
//! The exception: moving an element out of a temporary array by index is
//! allowed and not tracked. Only lowering makes such temporaries, to take
//! an array whole and hand out its elements once each (`for` over an
//! array, and `++`), so every element is moved exactly once.
//!
//! Every body is checked before it runs or is compiled: `Db::checked_body`
//! is the only way the comptime machine and code generation get one, so
//! no code that breaks these rules ever runs, at compile time or after.
//! Lowering decides copy or move by each body's own types. A generic
//! function or constant is checked once on its own (`check_generic`),
//! lowered with its own parameters as the arguments, so its `T` is
//! move-only unless bounded by `Copy`, and an error in it is found even
//! when no instance needs it. An instance, where `T` may be `int`, copies
//! what its generic body moves, so it has no error of its own outside its
//! `comptime` regions; their code exists only per instance and is checked
//! only there.

use super::{
    body::{BlockId, Body, Local, LocalKind},
    errors::MirErrorKind,
    lower,
    operand::Operand,
    place::{Base, Place, Proj},
    stmt::{Callee, Rvalue, Stmt, Terminator},
    types,
};
use crate::{
    bits::Bits,
    db::Db,
    diagnostics::Diagnostic,
    fx::HashMap,
    resolve::{self, DefId},
    sema::ty::ClosureId,
    syntax::span::Span,
};

/// Every path the body can lose, numbered: by local, a local's whole value
/// first when it is tracked, then the paths moves take, in the order they
/// first appear, then the fields splits make (`split_paths`).
struct Paths<'a> {
    /// Each path's local and steps.
    paths: Vec<(Local, &'a [Proj])>,
    /// The paths of each local: a range of `paths`.
    of_local: Vec<std::ops::Range<usize>>,
    /// The number of each path.
    ids: HashMap<(Local, &'a [Proj]), usize>,
    /// The paths that start without a value: each local's whole value, or,
    /// for a local split into fields, the fields at the ends of its splits.
    unassigned: Vec<usize>,
}

impl<'a> Paths<'a> {
    /// The table for `body`: the whole value of every local past the
    /// arguments, every path a move in the body takes, and the fields of
    /// `splits`.
    fn of(body: &'a Body, splits: &'a [(Local, Vec<Proj>)]) -> Paths<'a> {
        let mut found: Vec<Vec<&'a [Proj]>> = vec![Vec::new(); body.locals.len()];
        for list in found.iter_mut().skip(body.arg_count + 1) {
            list.push(&[]);
        }
        let mut add = |place: &Place| {
            let Base::Local(local) = place.base else { return };
            let projs = body.projs(*place);
            if projs.iter().any(|p| matches!(p, Proj::Deref | Proj::Index(_))) {
                return;
            }
            let list = &mut found[local.index()];
            if !list.contains(&projs) {
                list.push(projs);
            }
        };
        for block in &body.blocks {
            for stmt in &block.stmts {
                each_move(stmt, &mut add);
            }
        }
        for (local, projs) in splits {
            let list = &mut found[local.index()];
            if !list.contains(&projs.as_slice()) {
                list.push(projs);
            }
        }
        let mut paths = Vec::new();
        let mut of_local = Vec::with_capacity(found.len());
        let mut ids = HashMap::default();
        for (index, list) in found.into_iter().enumerate() {
            let start = paths.len();
            for projs in list {
                ids.insert((Local::new(index), projs), paths.len());
                paths.push((Local::new(index), projs));
            }
            of_local.push(start..paths.len());
        }
        // A split field that is split again holds no value of its own: the
        // fields it is split into do. The others start unassigned; a local
        // with no splits starts with its whole value unassigned, the first
        // path of its range.
        let split = |local: Local, projs: &[Proj]| {
            splits
                .iter()
                .any(|(other, steps)| (*other == local) && (steps.len() > projs.len()) && steps.starts_with(projs))
        };
        let mut unassigned = Vec::new();
        for (index, range) in of_local.iter().enumerate().skip(body.arg_count + 1) {
            let local = Local::new(index);
            match splits.iter().any(|(other, _)| *other == local) {
                false => unassigned.push(range.start),
                true => unassigned.extend(
                    splits
                        .iter()
                        .filter(|(other, steps)| (*other == local) && !split(local, steps))
                        .map(|(_, steps)| ids[&(local, steps.as_slice())]),
                ),
            }
        }
        Paths { paths, of_local, ids, unassigned }
    }
}

/// The fields each local is split into because the body assigns fields of
/// it one at a time: for every struct a field assignment to a local past
/// the arguments reaches into, each of that struct's fields, as `p.x` and
/// `p.y` for `p.x = 1`. A split stops at a union, an optional, or a type
/// whose fields are not known, such as a parameter's in a generic body,
/// where the assignment needs the whole value as before. A `let` with no
/// value is never split: it is assigned once, whole.
fn split_paths(db: &mut Db, body: &Body) -> Vec<(Local, Vec<Proj>)> {
    let mut splits: Vec<(Local, Vec<Proj>)> = Vec::new();
    for block in &body.blocks {
        for stmt in &block.stmts {
            let Stmt::Assign(place, _) = stmt else { continue };
            let Base::Local(local) = place.base else { continue };
            let projs = body.projs(*place);
            let assigned_field = !projs.is_empty() && projs.iter().all(|p| matches!(p, Proj::Field(_)));
            if (local.index() <= body.arg_count) || body.local(local).once || !assigned_field {
                continue;
            }
            let mut ty = body.local(local).ty;
            for (depth, proj) in projs.iter().enumerate() {
                let Proj::Field(index) = *proj else { break };
                let Some((fields, false)) = types::fields(db, ty) else { break };
                let Some(&inner) = fields.get(index as usize) else { break };
                for field in 0..fields.len() {
                    let mut steps = projs[..depth].to_vec();
                    steps.push(Proj::Field(field as u32));
                    if !splits
                        .iter()
                        .any(|(other, existing)| (*other == local) && (*existing == steps))
                    {
                        splits.push((local, steps));
                    }
                }
                ty = inner;
            }
        }
    }
    splits
}

/// Calls `each` on every place `stmt` moves out of.
fn each_move(stmt: &Stmt, each: &mut impl FnMut(&Place)) {
    let mut operand = |o: &Operand| {
        if let Operand::Move(place) = o {
            each(place);
        }
    };
    let Stmt::Assign(_, value) = stmt else {
        if let Stmt::Check { cond, .. } = stmt {
            operand(cond);
        }
        return;
    };
    match value {
        Rvalue::Use(o)
        | Rvalue::Unary(_, o)
        | Rvalue::Cast(_, o, _)
        | Rvalue::Coerce(_, o, _)
        | Rvalue::Repeat(o, _)
        | Rvalue::Variant { payload: o, .. } => operand(o),
        Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
            operand(a);
            operand(b);
        }
        Rvalue::Aggregate(_, operands) | Rvalue::Intrinsic(_, operands) | Rvalue::Abstract(operands) => {
            operands.iter().for_each(operand)
        }
        Rvalue::Call(callee, operands) => {
            if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                operand(o);
            }
            operands.iter().for_each(operand);
        }
        Rvalue::SubSlice { start, end, .. } => {
            operand(start);
            operand(end);
        }
        Rvalue::Ref { .. } | Rvalue::IsPresent(_) | Rvalue::VariantIndex(_) | Rvalue::Len(_) | Rvalue::Null(_) => {}
    }
}

/// The paths that may hold no value at one point of the body, and the
/// assign-once locals that may already have been assigned.
#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    /// Paths that may be gone.
    gone: Bits,
    /// The gone paths that a move took on some way here; the others were
    /// never assigned.
    moved: Bits,
    /// Assign-once locals that may hold a value.
    assigned: Bits,
}

impl State {
    /// Adds what `other` has, returning whether anything changed.
    fn merge(&mut self, other: &State) -> bool {
        let gone = self.gone.union(&other.gone);
        let moved = self.moved.union(&other.moved);
        let assigned = self.assigned.union(&other.assigned);
        gone || moved || assigned
    }
}

/// The move errors of the generic function or constant `def` and of its
/// closures, found by lowering them with their own generic parameters as
/// the arguments (`Lowering::GenericBody`). A `T` moves there as in every
/// instance, so these are errors every instance has, found even when no
/// instance is ever made. A `comptime if` or `comptime for` over the
/// parameters is code that exists only per instance: it is lowered as a
/// region that may read, move or assign each local it names
/// (`Lowerer::region_into`), so the code around it is checked and nothing
/// it might do is reported; each instance is checked before it runs
/// (`Db::checked_body`).
pub fn check_generic(db: &mut Db, def: DefId) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // A constant whose type has an error of its own has no body; the error
    // is reported where it is.
    if let Some(body) = lower::generic_body(db, def) {
        out.extend(check(db, &body));
    }
    let closures = db.typed_body(def).closures.len();
    for index in 0..closures {
        if let Some(body) = lower::generic_closure(db, ClosureId { owner: def, index: index as u32 }) {
            out.extend(check(db, &body));
        }
    }
    out
}

/// The move errors in `body`, as diagnostics in the file of the source it
/// was lowered from.
pub fn check(db: &mut Db, body: &Body) -> Vec<Diagnostic> {
    // Glue is written by the compiler, takes only references, and moves
    // nothing.
    let Some(owner) = body.source.owner(db) else { return Vec::new() };
    let splits = split_paths(db, body);
    let paths = Paths::of(body, &splits);
    let order = body.reverse_postorder();

    let mut start = State {
        gone: Bits::new(paths.paths.len()),
        moved: Bits::new(paths.paths.len()),
        assigned: Bits::new(body.locals.len()),
    };
    // Every local past the arguments starts unassigned, whole or field by
    // field.
    for &id in &paths.unassigned {
        start.gone.set(id);
    }
    // Each block's entry state, once a path reaches it, and whether it grew
    // since the block was last walked.
    let mut entry: Vec<Option<(State, bool)>> = vec![None; body.blocks.len()];
    entry[BlockId::ENTRY.index()] = Some((start, true));
    // The place of each block in `order`; the earliest block whose entry
    // state grew is walked next.
    let mut position = vec![0; body.blocks.len()];
    for (at, &block) in order.iter().enumerate() {
        position[block.index()] = at;
    }
    let mut next = 0;
    while next < order.len() {
        let block = order[next];
        let state = match &mut entry[block.index()] {
            Some((state, grew @ true)) => {
                *grew = false;
                state.clone()
            }
            _ => {
                next += 1;
                continue;
            }
        };
        let mut walk = Walk { body, paths: &paths, state, errors: None };
        walk.block(block);
        let mut earliest = next + 1;
        for target in body.blocks[block.index()].terminator().successors() {
            let grew = match &mut entry[target.index()] {
                Some((existing, pending)) => {
                    let grew = existing.merge(&walk.state);
                    *pending |= grew;
                    grew
                }
                slot @ None => {
                    *slot = Some((walk.state.clone(), true));
                    true
                }
            };
            if grew {
                earliest = earliest.min(position[target.index()]);
            }
        }
        next = earliest;
    }

    let mut errors = Vec::new();
    for &block in &order {
        let Some((state, _)) = entry[block.index()].clone() else { continue };
        let mut walk = Walk {
            body,
            paths: &paths,
            state,
            errors: Some(&mut errors),
        };
        walk.block(block);
    }
    errors.dedup();
    if errors.is_empty() {
        return Vec::new();
    }
    // Names are looked up only for the errors there are.
    let file = db.def(owner).file;
    let resolution = db.resolve_def(owner);
    errors
        .into_iter()
        .map(|(span, local, kind)| {
            let name = name_of(db, &resolution.locals, body, local);
            Diagnostic::mir(file, span, kind.message(name))
        })
        .collect()
}

/// How an error names `local`: its name in the source, or "a temporary
/// value" for one lowering made.
fn name_of(db: &Db, locals: &[resolve::Local], body: &Body, local: Local) -> String {
    match body.local(local).kind {
        LocalKind::User(id) | LocalKind::Arg(Some(id)) => db.name(locals[id.index()].name.name).to_string(),
        _ => "a temporary value".to_string(),
    }
}

/// An error before the name of its local is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Error {
    UseAfterMove,
    UseBeforeAssign,
    AssignToMovedPart,
    AssignedTwice,
    MoveOutOfConst,
    MoveOutOfReference,
    MoveOutOfElement,
}

impl Error {
    /// The error, for the local named `name`.
    fn message(self, name: String) -> MirErrorKind {
        match self {
            Error::UseAfterMove => MirErrorKind::UseAfterMove { name },
            Error::UseBeforeAssign => MirErrorKind::UseBeforeAssign { name },
            Error::AssignToMovedPart => MirErrorKind::AssignToMovedPart { name },
            Error::AssignedTwice => MirErrorKind::AssignedTwice { name },
            Error::MoveOutOfConst => MirErrorKind::MoveOutOfConst,
            Error::MoveOutOfReference => MirErrorKind::MoveOutOfReference,
            Error::MoveOutOfElement => MirErrorKind::MoveOutOfElement,
        }
    }
}

/// One pass over a block, updating the state and, in the reporting pass,
/// collecting errors with the local each names.
struct Walk<'a> {
    body: &'a Body,
    paths: &'a Paths<'a>,
    state: State,
    errors: Option<&'a mut Vec<(Span, Local, Error)>>,
}

impl Walk<'_> {
    fn block(&mut self, block: BlockId) {
        let data = self.body.block(block);
        for (stmt, &span) in data.stmts.iter().zip(&data.spans) {
            match stmt {
                Stmt::Assign(place, value) => {
                    self.rvalue(value, span);
                    self.assign(place, span);
                }
                Stmt::Check { cond, .. } => self.operand(cond, span),
            }
        }
        match data.terminator() {
            Terminator::If { cond: value, .. } | Terminator::Switch { value, .. } => {
                let span = data.term_span;
                self.operand(value, span);
            }
            Terminator::Goto(_) | Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => {}
        }
    }

    fn report(&mut self, span: Span, local: Local, error: Error) {
        if let Some(errors) = &mut self.errors {
            errors.push((span, local, error));
        }
    }

    fn rvalue(&mut self, value: &Rvalue, span: Span) {
        match value {
            Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Coerce(_, o, _) => {
                self.operand(o, span)
            }
            Rvalue::Repeat(o, _) | Rvalue::Variant { payload: o, .. } => self.operand(o, span),
            Rvalue::Binary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                self.operand(a, span);
                self.operand(b, span);
            }
            Rvalue::Aggregate(_, operands) | Rvalue::Intrinsic(_, operands) | Rvalue::Abstract(operands) => {
                operands.iter().for_each(|o| self.operand(o, span))
            }
            Rvalue::Call(callee, operands) => {
                if let Callee::Value(o) | Callee::Dynamic { object: o, .. } = callee {
                    self.operand(o, span);
                }
                operands.iter().for_each(|o| self.operand(o, span));
            }
            Rvalue::SubSlice { place, start, end, .. } => {
                self.operand(start, span);
                self.operand(end, span);
                self.read(place, span);
            }
            Rvalue::Ref { place, .. } | Rvalue::IsPresent(place) | Rvalue::VariantIndex(place) | Rvalue::Len(place) => {
                self.read(place, span)
            }
            Rvalue::Null(_) => {}
        }
    }

    fn operand(&mut self, operand: &Operand, span: Span) {
        match operand {
            Operand::Copy(place) => self.read(place, span),
            Operand::Move(place) => {
                self.read(place, span);
                self.take(place, span);
            }
            Operand::Const(_) => {}
        }
    }

    /// The part of a place held by value: its local and the steps before
    /// the first dereference or index, if it starts at a local.
    fn held(base: Base, projs: &[Proj]) -> Option<(Local, &[Proj])> {
        let Base::Local(local) = base else { return None };
        let end = projs
            .iter()
            .position(|p| matches!(p, Proj::Deref | Proj::Index(_)))
            .unwrap_or(projs.len());
        Some((local, &projs[..end]))
    }

    /// The first gone path of `local` that `test` accepts, by its steps.
    fn first_gone(&self, local: Local, test: impl Fn(&[Proj]) -> bool) -> Option<usize> {
        self.paths.of_local[local.index()]
            .clone()
            .find(|&id| self.state.gone.has(id) && test(self.paths.paths[id].1))
    }

    /// Reading `place` needs every part it reaches to hold a value.
    fn read(&mut self, place: &Place, span: Span) {
        let body = self.body;
        self.read_path(place.base, body.projs(*place), span);
    }

    /// Reading the place at `base` followed by `projs`.
    fn read_path(&mut self, base: Base, projs: &[Proj], span: Span) {
        self.read_indices(projs, span);
        let Some((local, path)) = Self::held(base, projs) else { return };
        if let Some(id) = self.first_gone(local, |steps| steps.starts_with(path) || path.starts_with(steps)) {
            let error = match self.state.moved.has(id) {
                true => Error::UseAfterMove,
                false => Error::UseBeforeAssign,
            };
            self.report(span, local, error);
        }
    }

    /// Reading the locals that index steps of `projs`.
    fn read_indices(&mut self, projs: &[Proj], span: Span) {
        for proj in projs {
            if let Proj::Index(index) = proj {
                self.read(&Place::local(*index), span);
            }
        }
    }

    /// Moving out of `place` leaves its path without a value, unless a
    /// path holding it is gone already.
    fn take(&mut self, place: &Place, span: Span) {
        let local = match place.base {
            Base::Local(local) => local,
            Base::Const(_) => return self.report(span, Local::RETURN, Error::MoveOutOfConst),
            // Lowering reads a constant by its type in the instance, so
            // whether this read moves is known only there, where the
            // instance's own check reports it.
            Base::AbstractConst(_) => return,
        };
        let projs = self.body.projs(*place);
        match projs.iter().find(|p| matches!(p, Proj::Deref | Proj::Index(_))) {
            Some(Proj::Deref) => self.report(span, local, Error::MoveOutOfReference),
            Some(_) if self.body.local(local).kind == LocalKind::Temp => {}
            Some(_) => self.report(span, local, Error::MoveOutOfElement),
            None => {
                if self.first_gone(local, |steps| projs.starts_with(steps)).is_none() {
                    let id = self.paths.ids[&(local, projs)];
                    self.state.gone.set(id);
                    self.state.moved.set(id);
                }
            }
        }
    }

    /// Assigning to `place` gives its path, and every path inside it, a
    /// value. Writing through a reference or into an element only needs the
    /// reference or the container.
    fn assign(&mut self, place: &Place, span: Span) {
        let body = self.body;
        let projs = body.projs(*place);
        let Some((local, path)) = Self::held(place.base, projs) else { return };
        if path.len() < projs.len() {
            self.read_path(place.base, path, span);
            self.read_indices(projs, span);
            return;
        }
        if let Some(id) = self.first_gone(local, |steps| (steps.len() < path.len()) && path.starts_with(steps)) {
            let error = match self.state.moved.has(id) {
                true => Error::AssignToMovedPart,
                false => Error::UseBeforeAssign,
            };
            return self.report(span, local, error);
        }
        if path.is_empty() && body.local(local).once {
            match self.state.assigned.has(local.index()) {
                true => self.report(span, local, Error::AssignedTwice),
                false => self.state.assigned.set(local.index()),
            }
        }
        for id in self.paths.of_local[local.index()].clone() {
            if self.paths.paths[id].1.starts_with(path) {
                self.state.gone.clear(id);
                self.state.moved.clear(id);
            }
        }
    }
}
