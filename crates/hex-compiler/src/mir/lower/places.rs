//! Expressions as places (spec 10.2.1).
//!
//! An assignment and a call evaluate what is inside a place early and find the
//! place late (spec 9.1.2, 9.1.5). `prepare` does the first: it evaluates the
//! indices and the pointers on the way, and keeps them in `early`. `place` then
//! finds the place: it checks the indices, tests what `x!` needs, and calls
//! `deref` and `index`.

use hex_syntax::list::List;

use super::{Early, Leaving, Lowering, Named};
use crate::{
    bodies::tree::{Capture, CaptureMode, Coercion, Kind, Node, Step as Path},
    mir::{BinOp, ConstKind, LocalId, Mode, Operand, PlaceId, Step, Stmt, Value},
    resolve::LocalId as Name,
    types::{
        kinds,
        ty::{TyId, TyKind},
    },
};

impl Lowering<'_, '_> {
    /// The place that `node` names, or for a value, a temporary that holds it
    /// until the statement ends.
    pub fn place(&mut self, node: Node) -> PlaceId {
        self.place_in(node, false)
    }

    /// `place`, whose temporary stays as long as what the statement declares
    /// when it is `kept`.
    pub fn place_in(&mut self, node: Node, kept: bool) -> PlaceId {
        if !self.b.is_open() {
            return self.b.local_place(LocalId::RESULT);
        }
        if let Some(&place) = self.shared.get(&node) {
            return place;
        }
        match self.early.remove(&node) {
            Some(Early::Place(place)) => return place,
            Some(Early::Operand(operand)) => {
                let ty = self.tree[node].ty;
                return self.hold(Value::Use(operand), ty);
            }
            None => {}
        }
        let at = std::mem::replace(&mut self.at, self.tree[node].span);
        let place = hex_syntax::stack::deep(|| self.place_kind(node, kept));
        self.at = at;
        place
    }

    fn place_kind(&mut self, node: Node, kept: bool) -> PlaceId {
        let tree = self.tree;
        let ty = tree[node].ty;
        if self.closure.is_some()
            && let Some(place) = self.captured_node(node)
        {
            return place;
        }
        // What `index` is called with has its value before the call borrows.
        if let Kind::Index { base, .. } | Kind::Slice { base, .. } = tree[node].kind
            && !self.is_plain(base)
        {
            self.prepare(node);
        }
        match tree[node].kind {
            Kind::Local(name) => self.named(name),
            Kind::Static(def) => {
                let ty = self.b.ty(ty);
                self.b.place(None, Step::Static(def), ty)
            }
            Kind::Field { base, index } => {
                let base = self.place_in(base, kept);
                self.part(base, Step::Field(index), ty)
            }
            Kind::Deref(pointer) => self.behind(pointer, ty),
            Kind::Index { base, index } => {
                let base = self.place_in(base, kept);
                let index = self.operand(index);
                self.element(base, index, ty)
            }
            Kind::Slice { base, start, end, is_count, inclusive } => {
                let base = self.place_in(base, kept);
                let start = start.map(|start| self.operand(start));
                let end = end.map(|end| self.operand(end));
                self.range_of(base, (start, end), is_count, inclusive, ty)
            }
            Kind::Failure(value) => self.failure_place(value, ty),
            Kind::OptValue(base) => {
                let place = self.place(base);
                if let Some((_, guards)) = self.chained.iter().rev().find(|(chain, _)| *chain == base) {
                    let guards = guards.clone();
                    self.use_all(&guards);
                }
                self.success_place(place, ty)
            }
            Kind::Unwrap(base) => self.unwrapped(base, kept, ty),
            // Nothing can change it, so what only reads a part of it need not
            // copy the whole.
            Kind::Const(_) if self.cx.is_copy(ty) && self.promotes(node) => {
                let reference = self.promoted(node);
                let to = self.cx.reference(false, ty);
                let pointer = self.hold(Value::Use(reference), to);
                self.part(pointer, Step::Deref, ty)
            }
            _ => self.temp(node, kept),
        }
    }

    /// A temporary with the value of `node`.
    pub fn temp(&mut self, node: Node, kept: bool) -> PlaceId {
        let place = self.scratch(self.tree[node].ty);
        self.write(node, Some(place));
        self.push_temp(place, kept);
        place
    }

    pub fn push_temp(&mut self, place: PlaceId, kept: bool) {
        if let Step::Local(local) = self.b.body()[place].step {
            self.push(local);
            if let Some(entry) = self.cleanup.last_mut() {
                entry.kept = kept;
            }
        }
    }

    /// The place that a name stands for.
    fn named(&mut self, name: Name) -> PlaceId {
        match self.names.get(&name).copied() {
            Some(Named::Local(local)) => self.b.local_place(local),
            Some(Named::Part { place, by_ref: None }) => place,
            // The binding is a reference to the part, which only the guard sees.
            Some(Named::Part { place, by_ref: Some(mutable) }) => {
                let ty = self.cx.reference(mutable, self.ty(place));
                self.hold(Value::Borrow { mutable, place, only: List::EMPTY }, ty)
            }
            None => unreachable!("a local is declared before it is used"),
        }
    }

    /// The place behind `pointer`, which holds a value of the type `ty`.
    fn behind(&mut self, pointer: Node, ty: TyId) -> PlaceId {
        let tree = self.tree;
        if let Kind::Local(name) = tree[pointer].kind
            && let Some(&Named::Part { place, by_ref: Some(_) }) = self.names.get(&name)
        {
            return place;
        }
        let is_place = tree.is_place(pointer) || self.shared.contains_key(&pointer);
        let pointer = match is_place {
            true => self.place(pointer),
            false => {
                let ty = tree[pointer].ty;
                match self.operand(pointer) {
                    Operand::Copy(place) | Operand::Move(place) => place,
                    value => self.hold(Value::Use(value), ty),
                }
            }
        };
        self.part(pointer, Step::Deref, ty)
    }

    /// The element of `base` at `index`, which is checked.
    pub fn element(&mut self, base: PlaceId, index: Operand, ty: TyId) -> PlaceId {
        let known = match index {
            Operand::Const(slot) => match self.b.body().tables[slot].kind {
                ConstKind::Int(value) => u32::try_from(value).ok(),
                _ => None,
            },
            _ => None,
        };
        let step = match known {
            Some(index) => Step::FromStart(index),
            None => {
                let usize_ty = self.cx.usize();
                Step::Index(self.index_local(index, usize_ty))
            }
        };
        let place = self.part(base, step, ty);
        let len = match self.cx.db.types.kind(self.ty(base)) {
            TyKind::Array(_, len) | TyKind::Simd(_, len) => self.cx.db.types.value(len).as_constant(),
            _ => None,
        };
        let is_inside = matches!((known, len), (Some(index), Some(len)) if i128::from(index) < len);
        if !is_inside {
            self.stmt(Stmt::Bounds(place));
        }
        place
    }

    /// A local that holds `value` and that nothing changes.
    fn index_local(&mut self, value: Operand, ty: TyId) -> LocalId {
        if let Some(place) = value.place()
            && let Step::Local(local) = self.b.body()[place].step
            && (self.b.body()[local].name.is_none() || !self.b.body()[local].mutable)
        {
            return local;
        }
        let local = self.temp_local(ty);
        let place = self.b.local_place(local);
        self.set(place, Value::Use(value));
        local
    }

    /// The part of `base` between two bounds, which are checked (spec 9.7.6).
    fn range_of(
        &mut self,
        base: PlaceId,
        (start, end): (Option<Operand>, Option<Operand>),
        is_count: bool,
        inclusive: bool,
        ty: TyId,
    ) -> PlaceId {
        let usize_ty = self.cx.usize();
        let start = match start {
            Some(start) => start,
            None => self.constant(ConstKind::Int(0), usize_ty),
        };
        let start = self.index_local(start, usize_ty);
        let mut end = match end {
            Some(end) => end,
            None => Operand::Copy(self.hold(Value::Len(base), usize_ty)),
        };
        if is_count {
            let from = Operand::Copy(self.b.local_place(start));
            let sum = Value::Binary(BinOp::Add(Mode::Checked), from, end);
            end = Operand::Copy(self.hold(sum, usize_ty));
        }
        if inclusive {
            // The largest index has none after it, and stays out of range.
            let one = self.constant(ConstKind::Int(1), usize_ty);
            let next = Value::Binary(BinOp::Add(Mode::Saturating), end, one);
            end = Operand::Copy(self.hold(next, usize_ty));
        }
        let end = self.index_local(end, usize_ty);
        let place = self.part(base, Step::Range { start, end }, ty);
        self.stmt(Stmt::Bounds(place));
        place
    }

    /// The success value of the `?T` or `T?E` in `place`.
    pub fn success_place(&mut self, place: PlaceId, ty: TyId) -> PlaceId {
        let outcome = self.cx.outcome(self.ty(place));
        let success = outcome.map_or(0, |outcome| outcome.success);
        self.part(place, Step::Payload(success), ty)
    }

    /// `base!`: the success value, where it is, with a trap when there is none.
    fn unwrapped(&mut self, base: Node, kept: bool, ty: TyId) -> PlaceId {
        let (place, variant) = match self.tree[base].kind {
            Kind::Payload { base, variant } => (self.place_in(base, kept), variant),
            _ => {
                let place = self.place_in(base, kept);
                let outcome = self.cx.outcome(self.ty(place));
                (place, outcome.map_or(0, |outcome| outcome.success))
            }
        };
        let (found, missing) = (self.b.block(), self.b.block());
        self.test_variant(place, variant, found, missing);
        self.b.begin(missing);
        self.exit(crate::mir::Exit::Trap(crate::mir::Trap::NoValue));
        self.b.begin(found);
        self.part(place, Step::Payload(variant), ty)
    }

    /// The part of `place` that `path` names, a field at a time.
    pub fn field_path(&mut self, place: PlaceId, path: &[crate::types::ty::Field]) -> PlaceId {
        let mut place = place;
        for &name in path {
            let ty = self.ty(place);
            let Some((index, ty)) = kinds::field_of(self.cx.db, self.cx.env, ty, name) else { break };
            place = self.part(place, Step::Field(index), ty);
        }
        place
    }

    // ---------------------------------------------------------------------
    // Captures

    /// The place of `node` in the closure being lowered, when it is exactly what
    /// the closure captures.
    fn captured_node(&mut self, node: Node) -> Option<PlaceId> {
        let tree = self.tree;
        let mut path = Vec::new();
        let mut part = node;
        let name = loop {
            match tree[part].kind {
                Kind::Local(name) => break name,
                Kind::Field { base, index } => {
                    path.push(Path::Field(index));
                    part = base;
                }
                Kind::Deref(base) => {
                    path.push(Path::Deref);
                    part = base;
                }
                _ => return None,
            }
        };
        if self.names.contains_key(&name) {
            return None;
        }
        path.reverse();
        let captures = &tree.closures[self.closure?].captures;
        let index = captures
            .iter()
            .position(|capture| (capture.local == name) && (capture.path == path))?;
        Some(self.capture_place(index))
    }

    /// The place that the closure being lowered captured as its `index`th.
    fn capture_place(&mut self, index: usize) -> PlaceId {
        let tree = self.tree;
        let closure = self.closure.map(|closure| &tree.closures[closure]);
        let Some(capture) = closure.map(|closure| &closure.captures[index]) else {
            unreachable!("only a closure captures")
        };
        let own = self.b.body().param_ids().next().unwrap_or(LocalId::RESULT);
        let mut own = self.b.local_place(own);
        if let TyKind::Ref { to, .. } = self.cx.db.types.kind(self.ty(own)) {
            own = self.part(own, Step::Deref, to);
        }
        let step = Step::Field(index as u32);
        match capture.mode {
            CaptureMode::Move => self.part(own, step, capture.ty),
            mode => {
                let ty = self.cx.reference(mode == CaptureMode::Mutable, capture.ty);
                let reference = self.part(own, step, ty);
                self.part(reference, Step::Deref, capture.ty)
            }
        }
    }

    /// The place that `capture`, of a closure made here, names.
    pub fn capture_source(&mut self, capture: &Capture) -> PlaceId {
        let mut rest = &capture.path[..];
        let mut place = match self.names.get(&capture.local) {
            Some(_) => {
                if let (Some(&Named::Part { place, by_ref: Some(_) }), Some((Path::Deref, after))) =
                    (self.names.get(&capture.local), rest.split_first())
                {
                    rest = after;
                    place
                } else {
                    self.named(capture.local)
                }
            }
            None => {
                let tree = self.tree;
                let Some(closure) = self.closure else { unreachable!("only a closure captures") };
                let around = &tree.closures[closure].captures;
                let found = around
                    .iter()
                    .position(|own| (own.local == capture.local) && rest.starts_with(&own.path));
                let Some(found) = found else { unreachable!("a closure captures what those in it do") };
                rest = &rest[around[found].path.len()..];
                self.capture_place(found)
            }
        };
        for step in rest {
            let ty = self.ty(place);
            place = match *step {
                Path::Deref => {
                    let to = match self.cx.db.types.kind(ty) {
                        TyKind::Ref { to, .. } | TyKind::Own(to) => to,
                        _ => ty,
                    };
                    self.part(place, Step::Deref, to)
                }
                Path::Field(index) => {
                    let held = kinds::held_by_value(self.cx.db, self.cx.env, ty);
                    self.part(place, Step::Field(index), held[index as usize])
                }
            };
        }
        place
    }

    // ---------------------------------------------------------------------
    // What is evaluated before a place is found

    /// Evaluates what is inside the place `node`, from left to right. For a
    /// value, that is all of it.
    pub fn prepare(&mut self, node: Node) {
        if self.b.is_open() && !self.shared.contains_key(&node) && !self.early.contains_key(&node) {
            hex_syntax::stack::deep(|| self.prepare_kind(node));
        }
    }

    fn prepare_kind(&mut self, node: Node) {
        let tree = self.tree;
        match tree[node].kind {
            Kind::Local(_) | Kind::Static(_) | Kind::Const(_) => {}
            Kind::Field { base, .. } => self.prepare(base),
            Kind::OptValue(base) | Kind::Unwrap(base) => self.prepare(tree.optional_place(base)),
            Kind::Index { base, index } => {
                self.prepare(base);
                self.evaluate_early(index);
            }
            Kind::Slice { base, start, end, .. } => {
                self.prepare(base);
                for bound in start.into_iter().chain(end) {
                    self.evaluate_early(bound);
                }
            }
            Kind::Deref(pointer) if tree.overloaded.contains(&pointer) => {
                if let Kind::Call { ref args, .. } = tree[pointer].kind {
                    for &arg in args {
                        self.prepare_arg(arg);
                    }
                }
            }
            Kind::Deref(pointer) if tree.is_place(pointer) => self.prepare(pointer),
            Kind::Deref(pointer) => self.evaluate_early(pointer),
            _ => {
                let place = self.temp(node, false);
                self.early.insert(node, Early::Place(place));
            }
        }
    }

    /// Evaluates the argument `node` of a call as far as it goes before the
    /// call borrows what its arguments name.
    pub fn prepare_arg(&mut self, node: Node) {
        let mut inner = node;
        loop {
            match self.tree[inner].kind {
                Kind::Borrow { mutable, place } if mutable || !self.promotes(place) => return self.prepare(place),
                Kind::PayloadRef { base, .. } => return self.prepare(base),
                Kind::Coerce { how, value } if how != Coercion::Never => inner = value,
                _ => return self.evaluate_early(node),
            }
        }
    }

    /// Whether the argument `node` borrows a place, which a call does last.
    pub fn is_late(&self, node: Node) -> bool {
        let mut node = node;
        loop {
            node = match self.tree[node].kind {
                Kind::Borrow { .. } | Kind::PayloadRef { .. } => return true,
                Kind::Coerce { how, value } if how != Coercion::Never => value,
                _ => return false,
            };
        }
    }

    fn evaluate_early(&mut self, node: Node) {
        if self.shared.contains_key(&node) || self.early.contains_key(&node) {
            return;
        }
        let operand = self.operand(node);
        let operand = self.settled(operand);
        self.early.insert(node, Early::Operand(operand));
    }

    /// `operand` as it is now, whatever changes afterwards.
    pub fn settled(&mut self, operand: Operand) -> Operand {
        let Some(place) = operand.place() else { return operand };
        if self.is_own_temp(place) {
            return operand;
        }
        let ty = self.ty(place);
        let place = self.hold(Value::Use(operand), ty);
        self.own(place);
        match operand {
            Operand::Copy(_) => Operand::Copy(place),
            _ => Operand::Move(place),
        }
    }

    /// Whether `place` is a whole local that the source does not name, which
    /// only the value in use is in.
    pub fn is_own_temp(&self, place: PlaceId) -> bool {
        match self.b.body()[place].step {
            Step::Local(local) => self.b.body()[local].name.is_none() && (local != LocalId::RESULT),
            _ => false,
        }
    }

    /// Whether finding the place `node` runs nothing: no check, test, or call.
    pub fn is_plain(&self, node: Node) -> bool {
        let tree = self.tree;
        let mut node = node;
        loop {
            node = match tree[node].kind {
                Kind::Local(_) | Kind::Static(_) => return true,
                Kind::Field { base, .. } => base,
                Kind::Deref(pointer) if !tree.overloaded.contains(&pointer) && tree.is_place(pointer) => pointer,
                _ => return false,
            };
        }
    }

    /// The local that the place `node` is in, when it is in one.
    pub fn root(&self, node: Node) -> Option<LocalId> {
        let tree = self.tree;
        let mut node = node;
        loop {
            node = match tree[node].kind {
                Kind::Local(name) => {
                    return match self.names.get(&name) {
                        Some(&Named::Local(local)) => Some(local),
                        // It is in the closure itself.
                        _ => self.b.body().param_ids().next(),
                    };
                }
                Kind::Borrow { place, .. } => place,
                Kind::PayloadRef { base, .. } => base,
                Kind::Coerce { value, .. } => value,
                Kind::Field { base, .. } | Kind::Index { base, .. } | Kind::Slice { base, .. } => base,
                Kind::OptValue(base) | Kind::Unwrap(base) => tree.optional_place(base),
                Kind::Deref(pointer) => match tree[pointer].kind {
                    Kind::Call { ref args, .. } if tree.overloaded.contains(&pointer) => args[0],
                    _ => pointer,
                },
                _ => return None,
            };
        }
    }

    /// Whether `operand` reads a place that borrowing or changing a place in
    /// `root` could be about.
    pub fn may_overlap(&self, operand: Operand, root: Option<LocalId>) -> bool {
        let Some(mut place) = operand.place() else { return false };
        loop {
            let here = self.b.body()[place];
            match here.step {
                Step::Deref => return true,
                Step::Local(local) => return (Some(local) == root) || (root.is_none() && !self.is_own_temp(place)),
                _ => {}
            }
            match here.parent {
                Some(parent) => place = parent,
                None => return false,
            }
        }
    }

    /// Ends what is above the first `depth` entries of `cleanup` on this way
    /// through a branch, and goes on at `to`.
    pub fn join(&mut self, depth: usize, to: crate::mir::BlockId) {
        self.leave_to(depth, Leaving::Otherwise);
        self.goto(to);
    }
}
