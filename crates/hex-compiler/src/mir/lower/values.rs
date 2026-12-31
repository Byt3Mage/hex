//! Expressions as values (spec 9.3 to 9.9), and calls.

use std::rc::Rc;

use hex_syntax::{ast, list::List, stack};

use super::{Lowering, flow::Branches};
use crate::{
    asm::Block,
    bodies::tree::{self, CaptureMode, Coercion, FnRef, Kind, Node},
    diagnostics::Diagnostic,
    mir::{
        Asm, AsmBind, AsmGiven, BinOp, Callee, Compare, ConstKind, Convert, Exit, Mode, Operand, PlaceId, Step, Stmt,
        UnOp, Value,
        errors::{MirErrorKind, Stays},
    },
    types::{
        closures::CallKind,
        items::ConstKind as ItemKind,
        kinds,
        subst::param_value,
        traits,
        ty::{Arg, Field, TyId, TyKind, ValueId},
    },
};

/// One thing that a call takes.
#[derive(Clone, Copy)]
pub enum Taken {
    Value(Node),
    /// A borrow of the place, which the call makes last.
    Ref {
        mutable: bool,
        place: Node,
    },
}

impl Taken {
    fn node(self) -> Node {
        match self {
            Taken::Value(node) | Taken::Ref { place: node, .. } => node,
        }
    }
}

/// What the operands of something are for.
#[derive(Clone, Copy)]
enum Order<'u> {
    /// A literal or an operator, which borrows as it goes.
    InTurn,
    /// A call, which borrows once all have their values (spec 9.1.5), with the
    /// field list of each parameter (10.12), or nothing when none has one.
    Call(&'u [List<List<Field>>]),
}

impl Order<'_> {
    /// The fields that the `index`th operand is used for, when it says so.
    fn used(self, index: usize) -> Option<List<List<Field>>> {
        match self {
            Order::InTurn => None,
            Order::Call(used) => used.get(index).copied().filter(|used| !used.is_empty()),
        }
    }
}

fn values(nodes: &[Node]) -> impl Iterator<Item = Taken> + Clone + '_ {
    nodes.iter().map(|&node| Taken::Value(node))
}

/// How many nodes are looked at to tell whether evaluating one changes nothing.
const QUIET: usize = 16;

impl Lowering<'_, '_> {
    /// Writes the value of `node` into the place `dest`, which holds none yet.
    /// Without one, the value is thrown away; it is one that needs no drop.
    ///
    /// Some of it may still run once the place is written, so `node` must not be
    /// able to name the place, unless `writes_last` says that nothing does.
    pub fn write(&mut self, node: Node, dest: Option<PlaceId>) {
        if !self.b.is_open() {
            return;
        }
        let at = std::mem::replace(&mut self.at, self.tree[node].span);
        if self.early.contains_key(&node) || self.shared.contains_key(&node) {
            let operand = self.operand(node);
            if let Some(dest) = dest {
                self.set(dest, Value::Use(operand));
            }
        } else {
            stack::deep(|| self.write_kind(node, dest));
        }
        self.at = at;
    }

    fn write_kind(&mut self, node: Node, dest: Option<PlaceId>) {
        let tree = self.tree;
        let ty = tree[node].ty;
        match tree[node].kind {
            Kind::Block { ref stmts, tail } => self.block(stmts, tail, dest),
            Kind::If { ref cond, then, otherwise } => self.if_else(cond, then, otherwise, dest),
            Kind::Match { scrutinee, ref arms } => self.match_arms(scrutinee, arms, dest),
            Kind::While { id, ref cond, body } => self.while_loop(id, cond, body, dest),
            Kind::Loop { id, body } => self.loop_forever(id, body, dest),
            Kind::For { id, iter, next, pat, body } => self.for_loop(id, iter, next, (pat, body), dest),
            Kind::Copies { id, ref copies } => self.copies(id, copies, dest),
            Kind::Break { target, value } => self.break_loop(target, value),
            Kind::Continue { target } => self.continue_loop(target),
            Kind::Return(value) => self.return_value(value),
            Kind::Try { value, failure } => self.try_value(value, failure, dest),
            Kind::Catch { value, binding, handler } => self.catch(value, binding, handler, dest),
            Kind::OptChain { base, body } => self.chain(base, body, dest),
            Kind::Payload { base, variant } => self.payload(base, variant, dest),
            Kind::PayloadRef { mutable, base, variant } => self.payload_ref(mutable, base, variant, ty, dest),
            Kind::ObjectCast(object) => self.object_cast(object, ty, dest),
            Kind::Binary { op: ast::BinOp::And, lhs, rhs } => self.either(lhs, rhs, true, dest),
            Kind::Binary { op: ast::BinOp::Or, lhs, rhs } => self.either(lhs, rhs, false, dest),
            Kind::Assign { place, value } => {
                self.assign(place, value);
                self.set_void(dest);
            }
            Kind::AssignOp { op, place, value, method } => {
                self.assign_op(op, place, value, method);
                self.set_void(dest);
            }
            Kind::Update { ref fields, rest } => self.update(fields, rest, dest, ty),
            Kind::Comptime(value) if self.is_comptime => self.write(value, dest),
            Kind::Coerce { how: Coercion::Never, value } => {
                self.effect(value);
                // Nothing comes after a place that holds a `never`.
                if self.b.is_open() {
                    self.exit(Exit::Unreachable);
                }
            }
            Kind::Stated { value, written } => {
                let place = self.scratch(ty);
                self.b.declare(place, written);
                self.write(value, Some(place));
                if self.b.is_open() {
                    let value = Value::Use(self.read(place));
                    match dest {
                        Some(dest) => self.set(dest, value),
                        None => self.stmt(Stmt::Use(place)),
                    }
                }
            }
            Kind::Coerce { how: Coercion::Widen, value } => self.widen(value, ty, dest),
            Kind::Call { .. }
            | Kind::Later { .. }
            | Kind::CallValue { .. }
            | Kind::CallTrait { .. }
            | Kind::Special { .. } => {
                self.call(node, dest);
            }
            Kind::Asm { ref block, ref binds, ref values, ref widths } => {
                self.asm(block, binds, values, widths);
                match self.cx.db.types.kind(ty) {
                    TyKind::Never => self.exit(Exit::Unreachable),
                    _ => self.set_void(dest),
                }
            }
            _ => {
                let value = match self.names_place(node) {
                    true => {
                        let place = self.place(node);
                        if dest.is_none() && self.cx.is_copy(ty) {
                            self.stmt(Stmt::Use(place));
                            return;
                        }
                        Value::Use(self.read(place))
                    }
                    false => self.value(node),
                };
                match (dest, value) {
                    (Some(dest), _) => self.set(dest, value),
                    (None, Value::Use(Operand::Copy(_) | Operand::Const(_))) => {}
                    // It may trap or move something even so.
                    (None, _) => {
                        self.hold(value, ty);
                    }
                }
            }
        }
    }

    /// Whether `write` writes its place by one statement, after which nothing of
    /// `node` runs.
    fn writes_last(&self, node: Node) -> bool {
        match self.tree[node].kind {
            Kind::Binary { op, .. } => !matches!(op, ast::BinOp::And | ast::BinOp::Or),
            Kind::Coerce { how, .. } => !matches!(how, Coercion::Never | Coercion::Widen),
            Kind::Borrow { .. }
            | Kind::Call { .. }
            | Kind::Later { .. }
            | Kind::CallValue { .. }
            | Kind::CallTrait { .. }
            | Kind::Unary { .. }
            | Kind::Cast(_)
            | Kind::Struct(_)
            | Kind::Union { .. }
            | Kind::Array(_)
            | Kind::Repeat { .. }
            | Kind::Int(_)
            | Kind::Float(_)
            | Kind::Bool(_)
            | Kind::Char(_) => true,
            _ => false,
        }
    }

    pub fn set_void(&mut self, dest: Option<PlaceId>) {
        if let Some(dest) = dest {
            let void = self.void();
            self.set(dest, Value::Use(void));
        }
    }

    /// Evaluates `node`, whose value is dropped when the scope is left.
    pub fn effect(&mut self, node: Node) {
        if !self.b.is_open() {
            return;
        }
        let ty = self.tree[node].ty;
        if self.cx.needs_drop(ty) {
            let place = self.scratch(ty);
            self.write(node, Some(place));
            self.own(place);
        } else {
            self.write(node, None);
        }
    }

    /// The value of `node`, to be used before anything else runs.
    pub fn operand(&mut self, node: Node) -> Operand {
        if !self.b.is_open() {
            return self.void();
        }
        let ty = self.tree[node].ty;
        match self.early.remove(&node) {
            Some(super::Early::Operand(operand)) => return operand,
            Some(super::Early::Place(place)) => return self.read(place),
            None => {}
        }
        if self.names_place(node) || self.shared.contains_key(&node) {
            let place = self.place(node);
            // What is wrong with moving it is said of it alone.
            let at = std::mem::replace(&mut self.at, self.tree[node].span);
            let operand = self.read(place);
            self.at = at;
            return operand;
        }
        if let Some(kind) = self.known(node) {
            return self.constant(kind, ty);
        }
        match self.cx.db.types.kind(ty) {
            TyKind::Void | TyKind::Never => {
                self.write(node, None);
                self.void()
            }
            _ => {
                let place = self.scratch(ty);
                self.write(node, Some(place));
                self.own(place);
                self.read(place)
            }
        }
    }

    /// Whether `node` is lowered as a place that is read. A constant is one in
    /// the language, but a value here.
    fn names_place(&self, node: Node) -> bool {
        !matches!(self.tree[node].kind, Kind::Const(_)) && self.is_place(node)
    }

    /// Whether `node` is a place, or a part of a value that is in one here.
    fn is_place(&self, node: Node) -> bool {
        match self.tree[node].kind {
            Kind::Field { .. } | Kind::Index { .. } | Kind::OptValue(_) | Kind::Failure(_) => true,
            _ => self.tree.is_place(node),
        }
    }

    /// Reads the value in `place`, which moves it out when its type moves.
    pub fn read(&mut self, place: PlaceId) -> Operand {
        if self.cx.is_copy(self.ty(place)) {
            return Operand::Copy(place);
        }
        if self.b.is_open()
            && let Some(from) = self.never_moved(place)
        {
            let file = self.cx.parsed.file;
            let what = self.cx.db.source_text(file, self.at);
            let error = Diagnostic::mir(file, self.at, MirErrorKind::CannotMove { what, from });
            self.cx.diagnostics.push(error);
            // It stays, so nothing else is wrong because of it.
            return Operand::Copy(place);
        }
        Operand::Move(place)
    }

    /// Why the value in `place` stays where it is, whatever is done there (spec
    /// 10.4.2, 10.5.6).
    fn never_moved(&mut self, place: PlaceId) -> Option<Stays> {
        let mut part = place;
        // A pattern may take apart the array that it matches, and an index may
        // not.
        let mut by_pattern = self.matched.is_some();
        loop {
            by_pattern &= Some(part) != self.matched;
            let here = self.b.body()[part];
            let Some(parent) = here.parent else {
                return matches!(here.step, Step::Static(_)).then_some(Stays::Static);
            };
            let ty = self.ty(parent);
            match (here.step, self.cx.db.types.kind(ty)) {
                (Step::Deref, TyKind::Ref { .. }) => return Some(Stays::Reference),
                (Step::Deref, TyKind::Raw { .. }) => return Some(Stays::RawPointer),
                (Step::Index(_) | Step::Range { .. }, _) => return Some(Stays::Index),
                (Step::FromStart(_) | Step::FromEnd { .. } | Step::Middle { .. }, _) if !by_pattern => {
                    return Some(Stays::Index);
                }
                (Step::Field(_) | Step::Payload(_), TyKind::Named { def, .. }) => {
                    let drop = self.cx.db.core_def("Drop");
                    if drop.is_some_and(|drop| traits::impl_for(self.cx.db, drop, def).is_some()) {
                        return Some(Stays::Whole { ty: self.cx.db.show(ty) });
                    }
                }
                _ => {}
            }
            part = parent;
        }
    }

    /// `node` as a constant, when it is one.
    fn known(&mut self, node: Node) -> Option<ConstKind> {
        Some(match self.tree[node].kind {
            Kind::Int(value) => ConstKind::Int(value),
            Kind::Float(bits) => ConstKind::Float(bits),
            Kind::Str(text) => ConstKind::Str(text),
            Kind::CStr(text) => ConstKind::CStr(text),
            Kind::Char(value) => ConstKind::Int((value as u32).into()),
            Kind::Bool(value) => ConstKind::Int(value.into()),
            Kind::Void => ConstKind::Void,
            Kind::Const(of) => self.named_constant(of, self.tree[node].ty),
            Kind::Generic(param) => {
                let value = param_value(&mut self.cx.db.types, param);
                self.number(value)
            }
            Kind::Fn(of) => ConstKind::Fn(of),
            Kind::Type(ty) => ConstKind::Type(ty),
            Kind::TypeInfo { ty, from } => ConstKind::TypeInfo { ty, from },
            Kind::Offset { ty, part } => ConstKind::Offset { ty, part },
            Kind::Satisfies { ty, bounds } => ConstKind::Satisfies { ty, bounds },
            Kind::Comptime(value) if !self.is_comptime => {
                ConstKind::Computed { index: self.compute(value), by_ref: false }
            }
            Kind::Coerce { how: Coercion::Function, value } if let Kind::Fn(of) = self.tree[value].kind => {
                ConstKind::Fn(of)
            }
            Kind::Coerce { how: Coercion::Function, value } if let Kind::Closure(index) = self.tree[value].kind => {
                self.cx.closures.push((index as usize, self.is_comptime));
                self.b.makes(self.tree.closures[index as usize].id);
                ConstKind::Closure(self.tree[value].ty)
            }
            _ => return None,
        })
    }

    /// The constant `of`, by its value when that is a number that is known.
    fn named_constant(&mut self, of: FnRef, ty: TyId) -> ConstKind {
        let is_number = matches!(
            self.cx.db.types.kind(ty),
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Bool | TyKind::Char
        );
        if is_number
            && of.args.is_empty()
            && let ItemKind::Value { value: Some(value), .. } = self.cx.db.const_item(of.def).kind
        {
            return self.number(value);
        }
        ConstKind::Item { of, by_ref: false }
    }

    fn number(&mut self, value: ValueId) -> ConstKind {
        match self.cx.db.types.value(value).as_constant() {
            Some(value) => ConstKind::Int(value),
            None => ConstKind::Value(value),
        }
    }

    /// The index of the body that computes `node` at compile time.
    fn compute(&mut self, node: Node) -> u32 {
        self.cx.computed.push(node);
        self.cx.computed.len() as u32 - 1
    }

    /// The value of a `node` that `write_kind` does not lower by itself.
    fn value(&mut self, node: Node) -> Value {
        let tree = self.tree;
        let ty = tree[node].ty;
        if let Some(kind) = self.known(node) {
            return Value::Use(self.constant(kind, ty));
        }
        match tree[node].kind {
            Kind::Struct(ref fields) => {
                let start = self.operands(fields.iter().map(|&(_, node)| Taken::Value(node)), Order::InTurn);
                self.in_order(start, fields.iter().map(|&(index, _)| index as usize));
                Value::Build(self.given_from(start))
            }
            Kind::Array(ref elems) => {
                let start = self.operands(values(elems), Order::InTurn);
                Value::Build(self.given_from(start))
            }
            Kind::Union { variant, payload } => {
                let payload = match payload {
                    Some(payload) => self.operand(payload),
                    None => self.void(),
                };
                Value::Variant { index: variant, payload }
            }
            Kind::Repeat { elem, len } => {
                let value = self.operand(elem);
                let usize_ty = self.cx.usize();
                let count = self.number(len);
                Value::Repeat { value, count: self.b.constant(count, usize_ty) }
            }
            Kind::TupleSlice { base, start, end } => {
                let base = self.place(base);
                let from = self.given.len();
                let held = kinds::held_by_value(self.cx.db, self.cx.env, self.ty(base));
                for index in start..end {
                    let part = self.part(base, Step::Field(index), held[index as usize]);
                    let operand = self.read(part);
                    self.given.push(operand);
                }
                Value::Build(self.given_from(from))
            }
            Kind::Range { start, end, is_count, add } => {
                self.range((start, end), is_count, add);
                let from = self.given.len() - usize::from(start.is_some()) - usize::from(end.is_some());
                Value::Build(self.given_from(from))
            }
            Kind::Borrow { mutable, place } => {
                if !mutable && self.promotes(place) {
                    return Value::Use(self.promoted(place));
                }
                let kept = self.extended.contains(&node);
                let place = self.place_in(place, kept);
                self.borrow_value(mutable, place)
            }
            Kind::RawBorrow { mutable, place } => Value::Address { mutable, place: self.place(place) },
            Kind::Unary { op, operand } => {
                let operand = self.operand(operand);
                let op = match op {
                    ast::UnOp::Neg => UnOp::Neg(Mode::Checked),
                    _ => UnOp::Not,
                };
                Value::Unary(op, operand)
            }
            Kind::Binary { op, lhs, rhs } => self.binary(op, lhs, rhs),
            Kind::Cast(value) => self.cast(value, ty),
            Kind::Coerce { how, value } => self.coerced(how, value, ty),
            Kind::Closure(index) => self.closure_value(index as usize),
            Kind::ObjectTypeId(object) => {
                let u64_ty = self.cx.intern(TyKind::Int { signed: false, bits: 64 });
                let object = self.object(object);
                let id = self.hold(Value::TypeOf(object), u64_ty);
                Value::Build(self.b.lists().operands.alloc(&[Operand::Copy(id)]))
            }
            ref kind => unreachable!("{kind:?} is lowered elsewhere"),
        }
    }

    // ---------------------------------------------------------------------
    // Several operands

    /// Evaluates what a call or a literal takes, from left to right, and leaves
    /// the operands at the end of `given`, from the index it gives.
    ///
    /// An operand that reads a place is copied aside when what comes after it
    /// could change the place.
    fn operands(&mut self, taken: impl Iterator<Item = Taken> + Clone, order: Order) -> usize {
        let start = self.given.len();
        let dummy = self.void();
        let shared = self.share(taken.clone());
        let mut has_late = false;
        for (index, item) in taken.clone().enumerate() {
            if self.given[start..].iter().any(|operand| self.is_read(*operand)) && !self.is_quiet(item, order) {
                self.settle(start, |_, _| true);
            }
            let is_late = self.is_last(index, item, order);
            has_late |= is_late;
            let operand = match item {
                Taken::Value(node) if !is_late => self.operand(node),
                Taken::Value(node) => {
                    match self.is_late(node) {
                        true => self.prepare_arg(node),
                        // A reference that is passed on with fewer fields.
                        false => self.prepare(node),
                    }
                    dummy
                }
                Taken::Ref { place, .. } => {
                    self.prepare(place);
                    dummy
                }
            };
            self.given.push(operand);
        }
        for (index, item) in taken.enumerate() {
            if !has_late || !self.is_last(index, item, order) {
                continue;
            }
            let root = self.root(item.node());
            self.settle(start, |this, operand| this.may_overlap(operand, root));
            let operand = match (item, order.used(index)) {
                (Taken::Value(node), Some(used)) => self.borrow_fields(node, used),
                (Taken::Value(node), None) => self.operand(node),
                (Taken::Ref { mutable, place }, _) => {
                    let place = self.place(place);
                    self.borrow(mutable, place)
                }
            };
            self.given[start + index] = operand;
        }
        for base in shared {
            self.shared.remove(&base);
        }
        start
    }

    /// Whether the `index`th operand is a borrow that is made once all the
    /// others have their values.
    fn is_last(&self, index: usize, item: Taken, order: Order) -> bool {
        match (item, order) {
            (Taken::Ref { .. }, _) => true,
            (Taken::Value(_), Order::InTurn) => false,
            (Taken::Value(node), Order::Call(_)) => self.is_late(node) || order.used(index).is_some(),
        }
    }

    /// Whether `operand` reads a place that something else may change.
    fn is_read(&self, operand: Operand) -> bool {
        operand.place().is_some_and(|place| !self.is_own_temp(place))
    }

    /// Copies aside each operand from `start` on that reads a place, and that
    /// `is_in_way`.
    fn settle(&mut self, start: usize, is_in_way: impl Fn(&Self, Operand) -> bool) {
        for index in start..self.given.len() {
            let operand = self.given[index];
            if self.is_read(operand) && is_in_way(self, operand) {
                self.given[index] = self.settled(operand);
            }
        }
    }

    /// The list of the operands from `start` on, which are taken off `given`.
    fn given_from(&mut self, start: usize) -> List<Operand> {
        let list = self.b.lists().operands.alloc(&self.given[start..]);
        self.given.truncate(start);
        list
    }

    /// Puts the operands from `start` on, the first of which is for the part
    /// that `parts` gives first, in the order of the parts.
    fn in_order(&mut self, start: usize, parts: impl Iterator<Item = usize> + Clone) {
        if parts.clone().enumerate().all(|(index, part)| index == part) {
            return;
        }
        // They are read in the new order, so what one reads must not be what
        // another moves.
        self.settle(start, |_, _| true);
        let written: Vec<Operand> = self.given[start..].to_vec();
        for (operand, part) in written.into_iter().zip(parts) {
            self.given[start + part] = operand;
        }
    }

    /// Finds the place of each tuple that is spread among `taken`, whose
    /// elements share the node of the tuple, and is evaluated once.
    fn share(&mut self, taken: impl Iterator<Item = Taken>) -> Vec<Node> {
        let tree = self.tree;
        let base_of = |item: Taken| {
            let mut node = item.node();
            loop {
                match tree[node].kind {
                    Kind::Coerce { value, .. } => node = value,
                    Kind::Borrow { place, .. } => node = place,
                    Kind::Deref(pointer) => node = pointer,
                    Kind::Field { base, .. } => return Some(base),
                    _ => return None,
                }
            }
        };
        let mut shared = Vec::new();
        let mut last = None;
        for item in taken {
            let base = base_of(item);
            if let Some(base) = base
                && (last == Some(base))
                && !self.shared.contains_key(&base)
                && self.b.is_open()
                // One that is only a place can be named again, and a closure may have
                // captured no more than its elements.
                && !self.is_plain(base)
            {
                shared.push(base);
                let place = self.place(base);
                self.shared.insert(base, place);
            }
            last = base;
        }
        shared
    }

    /// Whether evaluating `item` changes nothing that another operand reads,
    /// and reads nothing that one moves.
    fn is_quiet(&mut self, item: Taken, order: Order) -> bool {
        match item {
            Taken::Ref { place, .. } => self.is_plain(place),
            // It is borrowed later.
            Taken::Value(node) if self.is_late(node) && matches!(order, Order::Call(_)) => {
                let mut place = node;
                while let Kind::Coerce { value, .. } | Kind::Borrow { place: value, .. } = self.tree[place].kind {
                    place = value;
                }
                self.is_plain(place)
            }
            Taken::Value(node) => {
                let mut left = QUIET;
                self.is_node_quiet(node, false, &mut left)
            }
        }
    }

    /// `inside` is set for a part of another value, which is put aside before
    /// the operands that come before it are read.
    fn is_node_quiet(&mut self, node: Node, inside: bool, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let tree = self.tree;
        if self.shared.contains_key(&node) {
            return true;
        }
        match tree[node].kind {
            Kind::Int(_)
            | Kind::Float(_)
            | Kind::Str(_)
            | Kind::CStr(_)
            | Kind::Char(_)
            | Kind::Bool(_)
            | Kind::Void
            | Kind::Const(_)
            | Kind::Generic(_)
            | Kind::Fn(_)
            | Kind::Type(_)
            | Kind::TypeInfo { .. }
            | Kind::Offset { .. }
            | Kind::Satisfies { .. }
            | Kind::Comptime(_) => true,
            Kind::Local(_) | Kind::Static(_) => !inside || self.cx.is_copy(tree[node].ty),
            Kind::Field { base, .. } => {
                (!inside || self.cx.is_copy(tree[node].ty)) && self.is_node_quiet(base, false, left)
            }
            Kind::Deref(pointer) => {
                !tree.overloaded.contains(&pointer)
                    && tree.is_place(pointer)
                    && (!inside || self.cx.is_copy(tree[node].ty))
                    && self.is_node_quiet(pointer, false, left)
            }
            Kind::Index { base, index } => {
                self.is_node_quiet(base, false, left) && self.is_node_quiet(index, true, left)
            }
            Kind::Unary { operand, .. } | Kind::Cast(operand) => self.is_node_quiet(operand, true, left),
            Kind::Coerce { how: Coercion::Success, value } => self.is_node_quiet(value, true, left),
            Kind::Coerce { how: Coercion::Function, value } => matches!(tree[value].kind, Kind::Fn(_)),
            Kind::Binary { op, lhs, rhs } => {
                !matches!(op, ast::BinOp::And | ast::BinOp::Or)
                    && self.is_node_quiet(lhs, true, left)
                    && self.is_node_quiet(rhs, true, left)
            }
            _ => false,
        }
    }

    // ---------------------------------------------------------------------
    // Borrows

    /// A borrow of `place`. A `&` of what a `&` points at is that `&`.
    fn borrow_value(&mut self, mutable: bool, place: PlaceId) -> Value {
        let here = self.b.body()[place];
        if let (false, Step::Deref, Some(parent)) = (mutable, here.step, here.parent)
            && let TyKind::Ref { mutable: false, .. } = self.cx.db.types.kind(self.ty(parent))
        {
            return Value::Use(Operand::Copy(parent));
        }
        let place = if mutable { place } else { self.with_address(place) };
        Value::Borrow { mutable, place, only: List::EMPTY }
    }

    /// `place`, or a copy of what is in it when it has no address: a field of a packed
    /// struct, whose bits are all that there is of it (spec 5.8.3).
    pub fn with_address(&mut self, place: PlaceId) -> PlaceId {
        let here = self.b.body()[place];
        let (Step::Field(_), Some(parent)) = (here.step, here.parent) else { return place };
        if !kinds::is_packed(self.cx.db, self.ty(parent)) {
            return place;
        }
        let ty = self.ty(place);
        self.hold(Value::Use(Operand::Copy(place)), ty)
    }

    pub fn borrow(&mut self, mutable: bool, place: PlaceId) -> Operand {
        match self.borrow_value(mutable, place) {
            Value::Use(operand) => operand,
            value => {
                let ty = self.cx.reference(mutable, self.ty(place));
                let place = self.hold(value, ty);
                self.read(place)
            }
        }
    }

    /// The reference `node` as an argument for a parameter that uses only the
    /// fields in `used` (spec 10.12.3).
    fn borrow_fields(&mut self, node: Node, used: List<List<Field>>) -> Operand {
        let ty = self.tree[node].ty;
        let TyKind::Ref { mutable, to, .. } = self.cx.db.types.kind(ty) else { return self.operand(node) };
        let place = match self.tree[node].kind {
            Kind::Borrow { place, .. } => self.place(place),
            _ => {
                let pointer = self.place(node);
                self.part(pointer, Step::Deref, to)
            }
        };
        let paths = self.cx.db.types.list(used).to_vec();
        let mut only = Vec::with_capacity(paths.len());
        for path in paths {
            let path = self.cx.db.types.list(path).to_vec();
            only.push(self.field_path(place, &path));
        }
        let only = self.b.lists().places.alloc(&only);
        let place = self.hold(Value::Borrow { mutable, place, only }, ty);
        self.read(place)
    }

    /// Whether `&node` is a reference to static data (spec 10.2.7): `node` is a
    /// literal or a constant, or is built from them.
    pub fn promotes(&mut self, node: Node) -> bool {
        if !self.is_constant(node) {
            return false;
        }
        let ty = self.tree[node].ty;
        let Some(sync) = self.cx.db.core_def("Sync") else { return false };
        !self.cx.needs_drop(ty)
            && (traits::solve(self.cx.db, self.cx.env, sync, List::EMPTY, ty).truth() == Some(true))
            && !kinds::holds_cell(self.cx.db, self.cx.env, ty)
    }

    fn is_constant(&mut self, node: Node) -> bool {
        let tree = self.tree;
        match tree[node].kind {
            Kind::Int(_)
            | Kind::Float(_)
            | Kind::Str(_)
            | Kind::CStr(_)
            | Kind::Char(_)
            | Kind::Bool(_)
            | Kind::Void
            | Kind::Const(_)
            | Kind::Generic(_)
            | Kind::Fn(_)
            | Kind::Type(_)
            | Kind::TypeInfo { .. }
            | Kind::Offset { .. }
            | Kind::Satisfies { .. }
            | Kind::Comptime(_) => true,
            Kind::Struct(ref fields) => fields.iter().all(|&(_, node)| self.is_constant(node)),
            Kind::Array(ref elems) => elems.iter().all(|&node| self.is_constant(node)),
            Kind::Union { payload, .. } => payload.is_none_or(|payload| self.is_constant(payload)),
            Kind::Repeat { elem, .. } => self.is_constant(elem),
            Kind::Field { base, .. } => self.is_constant(base),
            Kind::Range { start, end, is_count: false, .. } => {
                start.into_iter().chain(end).all(|node| self.is_constant(node))
            }
            Kind::Borrow { mutable: false, place } => self.promotes(place),
            Kind::Coerce {
                how: Coercion::Success | Coercion::Slice | Coercion::Object | Coercion::Upcast | Coercion::Constraint,
                value,
            } => self.is_constant(value),
            Kind::Coerce { how: Coercion::Function, value } => matches!(tree[value].kind, Kind::Fn(_)),
            _ => false,
        }
    }

    /// The reference to static data that `&node` is.
    pub fn promoted(&mut self, node: Node) -> Operand {
        let ty = self.tree[node].ty;
        let ty = self.cx.reference(false, ty);
        let kind = match self.tree[node].kind {
            Kind::Const(of) => ConstKind::Item { of, by_ref: true },
            _ => ConstKind::Computed { index: self.compute(node), by_ref: true },
        };
        self.constant(kind, ty)
    }

    // ---------------------------------------------------------------------
    // Operators

    /// What the operator does in one step. `None` for `and` and `or`, which are
    /// branches.
    fn operator(op: ast::BinOp) -> Option<BinOp> {
        Some(match op {
            ast::BinOp::Add => BinOp::Add(Mode::Checked),
            ast::BinOp::Sub => BinOp::Sub(Mode::Checked),
            ast::BinOp::Mul => BinOp::Mul(Mode::Checked),
            ast::BinOp::Div => BinOp::Div(Mode::Checked),
            ast::BinOp::Rem => BinOp::Rem(Mode::Checked),
            ast::BinOp::Shl => BinOp::Shl(Mode::Checked),
            ast::BinOp::Shr => BinOp::Shr(Mode::Checked),
            ast::BinOp::AddWrap => BinOp::Add(Mode::Wrapping),
            ast::BinOp::SubWrap => BinOp::Sub(Mode::Wrapping),
            ast::BinOp::MulWrap => BinOp::Mul(Mode::Wrapping),
            ast::BinOp::AddSat => BinOp::Add(Mode::Saturating),
            ast::BinOp::SubSat => BinOp::Sub(Mode::Saturating),
            ast::BinOp::MulSat => BinOp::Mul(Mode::Saturating),
            ast::BinOp::ShlSat => BinOp::Shl(Mode::Saturating),
            ast::BinOp::BitAnd => BinOp::BitAnd,
            ast::BinOp::BitOr => BinOp::BitOr,
            ast::BinOp::BitXor => BinOp::BitXor,
            ast::BinOp::Concat => BinOp::Concat,
            ast::BinOp::Eq => BinOp::Compare(Compare::Eq),
            ast::BinOp::Ne => BinOp::Compare(Compare::Ne),
            ast::BinOp::Lt => BinOp::Compare(Compare::Lt),
            ast::BinOp::Le => BinOp::Compare(Compare::Le),
            ast::BinOp::Gt => BinOp::Compare(Compare::Gt),
            ast::BinOp::Ge => BinOp::Compare(Compare::Ge),
            ast::BinOp::And | ast::BinOp::Or => return None,
        })
    }

    fn binary(&mut self, op: ast::BinOp, lhs: Node, rhs: Node) -> Value {
        let ty = self.tree[lhs].ty;
        let Some(op) = Self::operator(op) else { unreachable!("`and` and `or` are lowered in `either`") };
        if let BinOp::Compare(how) = op {
            match self.cx.db.types.kind(ty) {
                TyKind::Array(..) | TyKind::Slice(_) | TyKind::Str | TyKind::Record { .. } => {
                    return self.compare_parts(how, lhs, rhs, ty);
                }
                TyKind::Void => {
                    self.effect(lhs);
                    self.effect(rhs);
                    let bool_ty = self.cx.intern(TyKind::Bool);
                    let holds = matches!(how, Compare::Eq | Compare::Le | Compare::Ge);
                    return Value::Use(self.constant(ConstKind::Int(holds.into()), bool_ty));
                }
                // The three variants of `Ordering`, by their tags.
                TyKind::Named { .. } => {
                    let lhs = self.tag_of(lhs);
                    let rhs = self.tag_of(rhs);
                    return Value::Binary(op, lhs, rhs);
                }
                _ => {}
            }
        }
        let start = self.operands([lhs, rhs].into_iter().map(Taken::Value), Order::InTurn);
        let (lhs, rhs) = (self.given[start], self.given[start + 1]);
        self.given.truncate(start);
        Value::Binary(op, lhs, rhs)
    }

    /// The tag of the value of `node`, a union.
    fn tag_of(&mut self, node: Node) -> Operand {
        let ty = self.tree[node].ty;
        if let Kind::Union { variant, payload: None } = self.tree[node].kind {
            let (tag_ty, tag) = (self.tag_ty(ty), self.tag_value(ty, variant));
            return self.constant(ConstKind::Int(tag), tag_ty);
        }
        let place = self.place(node);
        self.tag(place)
    }

    fn compare_parts(&mut self, how: Compare, lhs: Node, rhs: Node, ty: TyId) -> Value {
        let taken = [lhs, rhs].map(|place| Taken::Ref { mutable: false, place });
        let start = self.operands(taken.into_iter(), Order::InTurn);
        let args = self.given_from(start);
        let callee = self.b.callee(Callee::Compare { how, ty });
        let bool_ty = self.cx.intern(TyKind::Bool);
        let to = self.scratch(bool_ty);
        self.stmt(Stmt::Call { to, callee, args });
        Value::Use(Operand::Copy(to))
    }

    /// Leaves the bounds of a range at the end of `given`.
    fn range(&mut self, (start, end): (Option<Node>, Option<Node>), is_count: bool, add: Option<FnRef>) {
        let from = self.operands(start.into_iter().chain(end).map(Taken::Value), Order::InTurn);
        let (true, Some(start)) = (is_count, start) else { return };
        let ty = self.tree[start].ty;
        let args = [self.given[from], self.given[from + 1]];
        let sum = self.scratch(ty);
        match add {
            Some(add) => {
                let args = self.b.lists().operands.alloc(&args);
                let callee = self.b.callee(Callee::Fn(add));
                self.stmt(Stmt::Call { to: sum, callee, args });
            }
            None => self.set(sum, Value::Binary(BinOp::Add(Mode::Checked), args[0], args[1])),
        }
        self.given[from + 1] = Operand::Copy(sum);
    }

    /// `value as ty` (spec 9.5).
    fn cast(&mut self, value: Node, ty: TyId) -> Value {
        let from = self.tree[value].ty;
        if from == ty {
            return Value::Use(self.operand(value));
        }
        let operand = self.pointed(value);
        let types = &self.cx.db.types;
        let how = match (types.kind(from), types.kind(ty)) {
            (TyKind::Raw { .. }, TyKind::Raw { .. }) | (TyKind::Ref { .. }, _) => Convert::Pointer,
            (TyKind::Raw { .. }, TyKind::Size { .. } | TyKind::Int { .. }) => Convert::Expose,
            _ => Convert::Number,
        };
        Value::Convert(how, operand)
    }

    /// `value` after the conversion `how` to `ty` (spec 9.6).
    fn coerced(&mut self, how: Coercion, value: Node, ty: TyId) -> Value {
        match how {
            Coercion::Success => {
                let index = self.outcome_of(ty).success;
                Value::Variant { index, payload: self.operand(value) }
            }
            Coercion::Slice => Value::Convert(Convert::Slice, self.operand(value)),
            Coercion::Object => Value::Convert(Convert::Object, self.operand(value)),
            Coercion::Upcast => Value::Convert(Convert::Upcast, self.operand(value)),
            Coercion::Function => {
                let own = self.tree[value].ty;
                self.effect(value);
                let constant = match self.cx.db.types.kind(own) {
                    TyKind::FnDef { def, args } => ConstKind::Fn(FnRef { def, args }),
                    _ => ConstKind::Closure(own),
                };
                Value::Use(self.constant(constant, ty))
            }
            Coercion::Raw => {
                let own = self.tree[value].ty;
                let operand = self.pointed(value);
                let optional = self.cx.outcome(ty);
                match optional {
                    Some(optional) if self.cx.outcome(own).is_none() => {
                        let pointer = self.hold(Value::Convert(Convert::Pointer, operand), optional.value);
                        Value::Variant {
                            index: optional.success,
                            payload: Operand::Copy(pointer),
                        }
                    }
                    _ => Value::Convert(Convert::Pointer, operand),
                }
            }
            Coercion::Pattern => {
                let how = match self.cx.db.types.kind(ty) {
                    TyKind::Ref { .. } | TyKind::Raw { .. } => Convert::Pointer,
                    _ => Convert::Number,
                };
                Value::Convert(how, self.operand(value))
            }
            Coercion::Constraint => Value::Use(self.operand(value)),
            Coercion::Never | Coercion::Widen => unreachable!("they are lowered in `write`"),
        }
    }

    /// The operand `value`, which becomes another pointer. A `&mut` in a place
    /// stays there: only the address of what it refers to is taken (spec
    /// 10.11.9).
    fn pointed(&mut self, value: Node) -> Operand {
        let ty = self.tree[value].ty;
        match self.cx.db.types.kind(ty) {
            TyKind::Ref { mutable: true, to, .. } if self.names_place(value) => {
                let pointer = self.place(value);
                let place = self.part(pointer, Step::Deref, to);
                let raw = self.cx.intern(TyKind::Raw { mutable: true, to });
                Operand::Copy(self.hold(Value::Address { mutable: true, place }, raw))
            }
            _ => self.operand(value),
        }
    }

    /// The anonymous union `value` as one with more variants.
    fn widen(&mut self, value: Node, ty: TyId, dest: Option<PlaceId>) {
        let from = self.owned(value);
        let fields = |this: &Self, ty: TyId| match this.cx.db.types.kind(ty) {
            TyKind::Record { fields, .. } => this.cx.db.types.list(fields).to_vec(),
            _ => Vec::new(),
        };
        let own = fields(self, self.ty(from.place));
        let into = fields(self, ty);
        let tag = self.tag(from.place);
        let done = self.b.block();
        let mut cases = Vec::with_capacity(own.len());
        for index in 0..own.len() {
            cases.push((index as i128, self.b.block()));
        }
        self.switch(tag, &cases);
        for (index, (name, payload)) in own.into_iter().enumerate() {
            self.b.begin(cases[index].1);
            let target = into.iter().position(|(other, _)| *other == name).unwrap_or(0);
            let part = self.part(from.place, Step::Payload(index as u32), payload);
            let payload = self.read(part);
            if let Some(dest) = dest {
                self.set(dest, Value::Variant { index: target as u32, payload });
            }
            self.join(from.depth, done);
        }
        self.cleanup.truncate(from.depth);
        self.b.begin(done);
    }

    /// Goes to the block beside the value of `on`, which has one of them.
    pub fn switch(&mut self, on: Operand, cases: &[(i128, crate::mir::BlockId)]) {
        let exit = match cases {
            [] => Exit::Unreachable,
            [(_, only)] => Exit::Goto(*only),
            [first @ .., (_, otherwise)] => Exit::Switch {
                on,
                cases: self.b.lists().cases.alloc(first),
                otherwise: *otherwise,
            },
        };
        self.exit(exit);
    }

    // ---------------------------------------------------------------------
    // Objects

    /// The place behind the reference `node` to an `any(...)`.
    fn object(&mut self, node: Node) -> PlaceId {
        let ty = self.tree[node].ty;
        let to = match self.cx.db.types.kind(ty) {
            TyKind::Ref { to, .. } => to,
            _ => ty,
        };
        let pointer = match self.operand(node) {
            Operand::Copy(place) | Operand::Move(place) => place,
            value => self.hold(Value::Use(value), ty),
        };
        self.part(pointer, Step::Deref, to)
    }

    /// `object.cast(T)`, a `?&T` (spec 8.6.2).
    fn object_cast(&mut self, node: Node, ty: TyId, dest: Option<PlaceId>) {
        let outcome = self.outcome_of(ty);
        let to = match self.cx.db.types.kind(outcome.value) {
            TyKind::Ref { to, .. } => to,
            _ => outcome.value,
        };
        let object = self.object(node);
        let Some(pointer) = self.b.body()[object].parent else {
            unreachable!("an object is behind a pointer");
        };
        let u64_ty = self.cx.intern(TyKind::Int { signed: false, bits: 64 });
        let bool_ty = self.cx.intern(TyKind::Bool);
        let own = Operand::Copy(self.hold(Value::TypeOf(object), u64_ty));
        let wanted = self.constant(ConstKind::TypeId(to), u64_ty);
        let test = Value::Binary(BinOp::Compare(Compare::Eq), own, wanted);
        let is_it = Operand::Copy(self.hold(test, bool_ty));
        let Branches { yes, no, done } = self.branches(is_it);
        self.b.begin(yes);
        if let Some(dest) = dest {
            let pointer = self.read(pointer);
            let found = self.hold(Value::Convert(Convert::Pointer, pointer), outcome.value);
            let payload = self.read(found);
            self.set(dest, Value::Variant { index: outcome.success, payload });
        }
        self.goto(done);
        self.b.begin(no);
        self.set_none(dest, outcome.failure);
        self.goto(done);
        self.b.begin(done);
    }

    /// Writes the variant `index`, which has no payload.
    pub fn set_none(&mut self, dest: Option<PlaceId>, index: u32) {
        if let Some(dest) = dest {
            let payload = self.void();
            self.set(dest, Value::Variant { index, payload });
        }
    }

    // ---------------------------------------------------------------------
    // Closures

    /// A closure, from what it captures (spec 10.14.1).
    fn closure_value(&mut self, index: usize) -> Value {
        let tree = self.tree;
        self.cx.closures.push((index, self.is_comptime));
        self.b.makes(tree.closures[index].id);
        let start = self.given.len();
        for capture in &tree.closures[index].captures {
            let place = self.capture_source(capture);
            let operand = match capture.mode {
                CaptureMode::Move => {
                    let operand = self.read(place);
                    // The ones after it are read before the closure is made.
                    self.settled(operand)
                }
                mode => self.borrow(mode == CaptureMode::Mutable, place),
            };
            self.given.push(operand);
        }
        Value::Build(self.given_from(start))
    }

    // ---------------------------------------------------------------------
    // Assignment

    /// `place = value` (spec 9.1.2, 10.4.5).
    fn assign(&mut self, place: Node, value: Node) {
        let drops = self.cx.needs_drop(self.tree[place].ty);
        self.prepare(place);
        if !drops && self.is_plain(place) && self.writes_last(value) {
            let place = self.place(place);
            self.write(value, Some(place));
            return;
        }
        let mut operand = self.operand(value);
        if drops || !self.is_plain(place) {
            let root = self.root(place);
            if self.may_overlap(operand, root) {
                operand = self.settled(operand);
            }
        }
        let place = self.place(place);
        if drops {
            self.drop_value(place);
        }
        self.set(place, Value::Use(operand));
    }

    /// `place op= value`, which finds the place once (spec 9.1.3, 10.4.6).
    fn assign_op(&mut self, op: ast::BinOp, place: Node, value: Node, method: Option<FnRef>) {
        self.prepare(place);
        let mut operand = self.operand(value);
        let root = self.root(place);
        if self.may_overlap(operand, root) && (method.is_some() || !self.is_plain(place)) {
            operand = self.settled(operand);
        }
        let place = self.place(place);
        match method {
            None => {
                let Some(op) = Self::operator(op) else { unreachable!("only arithmetic is assigned") };
                self.set(place, Value::Binary(op, Operand::Copy(place), operand));
            }
            Some(method) => {
                let old = self.read(place);
                let args = self.b.lists().operands.alloc(&[old, operand]);
                let callee = self.b.callee(Callee::Fn(method));
                let new = self.scratch(self.ty(place));
                self.stmt(Stmt::Call { to: new, callee, args });
                let new = self.read(new);
                self.set(place, Value::Use(new));
            }
        }
    }

    /// `T { fields, ...rest }`: `rest` with some of its fields replaced (spec
    /// 9.9.6).
    fn update(&mut self, fields: &[(u32, Node)], rest: Node, dest: Option<PlaceId>, ty: TyId) {
        let start = self.operands(fields.iter().map(|&(_, node)| Taken::Value(node)), Order::InTurn);
        self.settle(start, |_, _| true);
        let dest = match dest {
            Some(dest) => dest,
            None => self.scratch(ty),
        };
        self.write(rest, Some(dest));
        let held = kinds::held_by_value(self.cx.db, self.cx.env, ty);
        for (position, &(index, _)) in fields.iter().enumerate() {
            let field = self.part(dest, Step::Field(index), held[index as usize]);
            if self.cx.needs_drop(held[index as usize]) {
                self.drop_value(field);
            }
            let value = self.given[start + position];
            self.set(field, Value::Use(value));
        }
        self.given.truncate(start);
    }

    // ---------------------------------------------------------------------
    // Calls

    fn call(&mut self, node: Node, dest: Option<PlaceId>) {
        let tree = self.tree;
        let ty = tree[node].ty;
        let (start, callee) = match tree[node].kind {
            Kind::Call { callee, ref args } => {
                let signature = self.cx.db.signature(callee.def);
                (
                    self.operands(values(args), Order::Call(&signature.used)),
                    Callee::Fn(callee),
                )
            }
            Kind::Later { what, ref args } => (self.operands(values(args), Order::Call(&[])), Callee::Later(what)),
            Kind::CallValue { callee, ref args } => {
                let start = self.operands(
                    std::iter::once(Taken::Value(callee)).chain(values(args)),
                    Order::Call(&[]),
                );
                let ty = tree[callee].ty;
                (start, Callee::Value { ty, kind: CallKind::CallOnce })
            }
            Kind::CallTrait { callee, kind, ref args } => {
                let kind = kind.unwrap_or(CallKind::Call);
                let own = match kind {
                    CallKind::Call => Taken::Ref { mutable: false, place: callee },
                    CallKind::CallMut => Taken::Ref { mutable: true, place: callee },
                    CallKind::CallOnce => Taken::Value(callee),
                };
                let start = self.operands(std::iter::once(own).chain(values(args)), Order::Call(&[]));
                (start, Callee::Value { ty: tree[callee].ty, kind })
            }
            Kind::Special { def, ref args } => {
                let of = tree[args[0]].ty;
                let name = self.cx.db.name_of(def);
                let taken = match name.as_str() {
                    "destruct" => Taken::Value(args[0]),
                    _ => Taken::Ref { mutable: false, place: args[0] },
                };
                let start = self.operands(std::iter::once(taken), Order::Call(&[]));
                let args = self.cx.db.types.list_of(&[Arg::Ty(of)]);
                (start, Callee::Fn(FnRef { def, args }))
            }
            _ => unreachable!("only a call is one"),
        };
        let args = self.given_from(start);
        let to = match dest {
            Some(dest) => dest,
            None => self.sink(ty),
        };
        let callee = self.b.callee(callee);
        self.stmt(Stmt::Call { to, callee, args });
        if self.cx.db.types.kind(ty) == TyKind::Never {
            self.exit(Exit::Unreachable);
        }
    }

    /// Where a result that nothing uses goes.
    fn sink(&mut self, ty: TyId) -> PlaceId {
        if !matches!(self.cx.db.types.kind(ty), TyKind::Void | TyKind::Never) {
            return self.scratch(ty);
        }
        if let Some(&place) = self.sinks.get(&ty) {
            return place;
        }
        let place = self.scratch(ty);
        self.sinks.insert(ty, place);
        place
    }

    // ---------------------------------------------------------------------
    // Assembly

    fn asm(&mut self, block: &Rc<Block>, binds: &[(u32, Node)], values: &[tree::AsmGiven], widths: &[TyId]) {
        let is_out = |entry: u32| block.binds[entry as usize].is_out;
        let start = self.given.len();
        for &(entry, node) in binds {
            if is_out(entry) {
                self.prepare(node);
            } else {
                let operand = self.operand(node);
                let operand = self.settled(operand);
                self.given.push(operand);
            }
        }
        let mut next = start;
        let mut out = Vec::with_capacity(binds.len());
        for &(entry, node) in binds {
            out.push(match is_out(entry) {
                true => (entry, AsmBind::Out { place: self.place(node), reads: true }),
                false => {
                    next += 1;
                    (entry, AsmBind::In(self.given[next - 1]))
                }
            });
        }
        self.given.truncate(start);
        // One in code that runs at compile time is an error where that gets to it.
        let values = if self.is_comptime { &[] } else { values };
        let values = values.iter().map(|&value| match value {
            tree::AsmGiven::Static(def) => AsmGiven::Static(def),
            tree::AsmGiven::Node(node) => {
                let kind = self.known(node).expect("it is a function, or computed at compile time");
                AsmGiven::Const(self.b.constant(kind, self.tree[node].ty))
            }
        });
        let values = values.collect();
        let widths = widths.iter().map(|&ty| self.b.ty(ty)).collect();
        self.b
            .asm(Asm { block: block.clone(), binds: out, values, widths }, self.at);
    }

    /// A value that is read into a place of its own, or that stays where it is
    /// when its type is `Copy`.
    pub fn owned(&mut self, node: Node) -> Owned {
        let depth;
        let place;
        if self.cx.is_copy(self.tree[node].ty) {
            place = self.place(node);
            depth = self.cleanup.len();
        } else {
            place = self.scratch(self.tree[node].ty);
            self.write(node, Some(place));
            depth = self.cleanup.len();
            self.own(place);
        }
        Owned { place, depth }
    }
}

/// A value that every way through a branch uses up. What is above the first
/// `depth` entries of `cleanup` ends on each of them, before they join.
#[derive(Clone, Copy)]
pub struct Owned {
    pub place: PlaceId,
    pub depth: usize,
}
