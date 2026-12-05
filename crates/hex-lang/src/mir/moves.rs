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
//! The exception: moving an element out of a temporary array by index is
//! allowed and not tracked. Only lowering makes such temporaries, to take
//! an array whole and hand out its elements once each (`for` over an
//! array, and `++`), so every element is moved exactly once.
//!
//! Errors are found per instance. Lowering decides copy or move by a value's
//! declared type, so a generic body moves its `T` in every instance, and an
//! error in it is reported once, at the body's own source.

use super::{
    body::{BlockId, Body, Local, LocalKind},
    errors::MirErrorKind,
    instance::Item,
    operand::Operand,
    place::{Base, Place, Proj},
    stmt::{Callee, Rvalue, Stmt, Terminator},
};
use crate::{db::Db, diagnostics::Diagnostic, syntax::span::Span};

/// Why a path holds no value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Gone {
    Unassigned,
    Moved,
}

/// The paths that may hold no value at one point of the body.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    gone: Vec<(Local, Box<[Proj]>, Gone)>,
}

impl State {
    /// Adds the paths `other` has gone, keeping `Moved` over `Unassigned`
    /// for messages. Returns whether anything changed.
    fn merge(&mut self, other: &State) -> bool {
        let mut changed = false;
        for entry in &other.gone {
            match self.gone.iter_mut().find(|e| (e.0 == entry.0) && (e.1 == entry.1)) {
                Some(existing) if (existing.2 == Gone::Unassigned) && (entry.2 == Gone::Moved) => {
                    existing.2 = Gone::Moved;
                    changed = true;
                }
                Some(_) => {}
                None => {
                    self.gone.push(entry.clone());
                    changed = true;
                }
            }
        }
        changed
    }
}

/// The move errors in `body`, as diagnostics in the file of the source it
/// was lowered from.
pub fn check(db: &mut Db, body: &Body) -> Vec<Diagnostic> {
    let instance = db.instances.get(body.instance);
    let owner = match instance.item {
        Item::Def(def) => def,
        Item::Closure(closure) => closure.owner,
        // Glue moves nothing, and a comptime expression is checked by
        // running it.
        Item::Glue(..) | Item::Comptime(_) => return Vec::new(),
    };
    let file = db.def(owner).file;
    let resolution = db.resolve_def(owner);
    let names: Vec<String> = body
        .locals
        .iter()
        .map(|decl| match decl.kind {
            LocalKind::User(id) | LocalKind::Arg(Some(id)) => {
                db.name(resolution.locals[id.index()].name.name).to_string()
            }
            _ => "a temporary value".to_string(),
        })
        .collect();

    let mut entry: Vec<Option<State>> = vec![None; body.blocks.len()];
    let unassigned =
        ((body.arg_count + 1)..body.locals.len()).map(|index| (Local::new(index), Box::from([]), Gone::Unassigned));
    entry[BlockId::ENTRY.index()] = Some(State { gone: unassigned.collect() });
    // Find the state at the start of every block, then report once.
    let mut changed = true;
    while changed {
        changed = false;
        for index in 0..body.blocks.len() {
            let Some(state) = entry[index].clone() else { continue };
            let mut walk = Walk { body, names: &names, state, errors: None };
            walk.block(BlockId::new(index));
            for target in body.blocks[index].terminator().successors() {
                match &mut entry[target.index()] {
                    Some(existing) => changed |= existing.merge(&walk.state),
                    slot @ None => {
                        *slot = Some(walk.state.clone());
                        changed = true;
                    }
                }
            }
        }
    }
    let mut errors = Vec::new();
    for (index, state) in entry.into_iter().enumerate() {
        let Some(state) = state else { continue };
        let mut walk = Walk {
            body,
            names: &names,
            state,
            errors: Some(&mut errors),
        };
        walk.block(BlockId::new(index));
    }
    errors.dedup();
    errors
        .into_iter()
        .map(|(span, kind)| Diagnostic::mir(file, span, kind))
        .collect()
}

/// One pass over a block, updating the state and, in the reporting pass,
/// collecting errors.
struct Walk<'a> {
    body: &'a Body,
    names: &'a [String],
    state: State,
    errors: Option<&'a mut Vec<(Span, MirErrorKind)>>,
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

    fn report(&mut self, span: Span, kind: MirErrorKind) {
        if let Some(errors) = &mut self.errors {
            errors.push((span, kind));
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
            Rvalue::Aggregate(_, operands) | Rvalue::Intrinsic(_, operands) => {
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

    /// Reading `place` needs every part it reaches to hold a value.
    fn read(&mut self, place: &Place, span: Span) {
        let body = self.body;
        self.read_path(place.base, body.projs(*place), span);
    }

    /// Reading the place at `base` followed by `projs`.
    fn read_path(&mut self, base: Base, projs: &[Proj], span: Span) {
        self.read_indices(projs, span);
        let Some((local, path)) = Self::held(base, projs) else { return };
        let overlap = self
            .state
            .gone
            .iter()
            .find(|(gone, steps, _)| (*gone == local) && (steps.starts_with(path) || path.starts_with(steps)));
        if let Some(&(_, _, why)) = overlap {
            let name = self.names[local.index()].clone();
            let kind = match why {
                Gone::Moved => MirErrorKind::UseAfterMove { name },
                Gone::Unassigned => MirErrorKind::UseBeforeAssign { name },
            };
            self.report(span, kind);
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

    /// Moving out of `place` leaves its path without a value.
    fn take(&mut self, place: &Place, span: Span) {
        let local = match place.base {
            Base::Local(local) => local,
            Base::Const(_) => return self.report(span, MirErrorKind::MoveOutOfConst),
        };
        let projs = self.body.projs(*place);
        match projs.iter().find(|p| matches!(p, Proj::Deref | Proj::Index(_))) {
            Some(Proj::Deref) => self.report(span, MirErrorKind::MoveOutOfReference),
            Some(_) if self.body.local(local).kind == LocalKind::Temp => {}
            Some(_) => self.report(span, MirErrorKind::MoveOutOfElement),
            None => {
                let path: Box<[Proj]> = projs.into();
                if !self
                    .state
                    .gone
                    .iter()
                    .any(|(gone, steps, _)| (*gone == local) && steps.starts_with(&path))
                {
                    self.state.gone.push((local, path, Gone::Moved));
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
        let whole_gone = self
            .state
            .gone
            .iter()
            .find(|(gone, steps, _)| (*gone == local) && (steps.len() < path.len()) && path.starts_with(steps));
        if let Some(&(_, _, why)) = whole_gone {
            let name = self.names[local.index()].clone();
            let kind = match why {
                Gone::Moved => MirErrorKind::AssignToMovedPart { name },
                Gone::Unassigned => MirErrorKind::UseBeforeAssign { name },
            };
            return self.report(span, kind);
        }
        self.state
            .gone
            .retain(|(gone, steps, _)| !((*gone == local) && steps.starts_with(path)));
    }
}
