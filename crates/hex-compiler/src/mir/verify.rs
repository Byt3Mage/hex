//! Whether a body is well formed: that each number names something, that each
//! part of a place fits the type it is a part of, and that each statement is of
//! one type. A body that is not comes from a mistake in the compiler, so only a
//! build of it with debug assertions looks. What a program may do wrong is for the
//! checkers.

use hex_syntax::{fx::HashMap, index::Idx, list::List};

use super::{
    BinOp, Body, Callee, ConstSlot, Convert, Exit, LocalId, Operand, Part, PlaceId, Step, Stmt, Tables, UnOp, Value,
    instance,
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    types::{
        closures::{self, CallKind},
        kinds,
        traits::{self, Env},
        ty::{Arg, TyId, TyKind},
        value::Value as Known,
        values,
    },
};

/// What is wrong with `body`, which is in the declaration `env`, each with the
/// block and the statement it is in. There is no `env` for an instance.
pub fn verify(db: &mut Db, env: Env, body: &Body, tables: &Tables) -> Vec<String> {
    let mut verifier = Verifier {
        db,
        env,
        body,
        tables,
        at: String::new(),
        wrong: Vec::new(),
    };
    verifier.body();
    verifier.wrong
}

struct Verifier<'a> {
    db: &'a mut Db,
    env: Env,
    body: &'a Body,
    tables: &'a Tables,
    at: String,
    wrong: Vec<String>,
}

/// A pointer: a reference, a raw pointer, or a `*own`.
struct Pointer {
    to: TyId,
}

impl Verifier<'_> {
    fn say(&mut self, what: String) {
        self.wrong.push(format!("{}: {what}", self.at));
    }

    fn need(&mut self, holds: bool, what: &str) {
        if !holds {
            self.say(what.to_string());
        }
    }

    /// Whether the two are one type, whatever their origins.
    fn is_same(&mut self, a: TyId, b: TyId) -> bool {
        let (a, b) = match self.env {
            Some(_) => (self.db.types.erase(a), self.db.types.erase(b)),
            None => (instance::known(self.db, a), instance::known(self.db, b)),
        };
        if a == b {
            return true;
        }
        // An origin of a function type may name its parameter in one alone.
        match (self.db.types.kind(a), self.db.types.kind(b)) {
            (TyKind::Fn { params: a, .. }, TyKind::Fn { params: b, .. }) => a.len() == b.len(),
            _ => self.db.show(a) == self.db.show(b),
        }
    }

    fn same(&mut self, found: TyId, expected: TyId, what: &str) {
        if !self.is_same(found, expected) {
            let (found, expected) = (self.db.show(found), self.db.show(expected));
            self.say(format!("{what} is `{found}`, not `{expected}`"));
        }
    }

    fn kind(&self, ty: TyId) -> TyKind {
        self.db.types.kind(ty)
    }

    fn ty(&self, place: PlaceId) -> TyId {
        self.tables[self.body[place].ty]
    }

    fn pointer(&self, ty: TyId) -> Option<Pointer> {
        match self.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => Some(Pointer { to }),
            _ => None,
        }
    }

    fn is_int(&self, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Int { .. } | TyKind::Size { .. })
    }

    fn body(&mut self) {
        self.at = "locals".to_string();
        self.need(
            self.body.locals.len() > self.body.params,
            "the result and the parameters have locals",
        );
        self.need(
            self.body.stmts.len() == self.body.spans.len(),
            "each statement has a span",
        );
        self.need(!self.body.blocks.is_empty(), "there is a first block");
        for index in 0..self.body.places.len() {
            self.at = format!("place {index}");
            self.place(PlaceId::from_index(index));
        }
        let mut next = 0;
        let mut is_reached = vec![false; self.body.blocks.len()];
        if let Some(first) = is_reached.first_mut() {
            *first = true;
        }
        for id in self.body.block_ids() {
            let block = self.body[id];
            self.at = format!("bb{}", id.index());
            self.need(
                block.stmts.is_empty() || (block.stmts.range().start == next),
                "the blocks are in order",
            );
            next += block.stmts.len();
            for (index, &stmt) in self.body[block.stmts].iter().enumerate() {
                self.at = format!("bb{}[{index}]", id.index());
                self.stmt(stmt);
            }
            self.at = format!("bb{} exit", id.index());
            if let Exit::Switch { on, cases, .. } = block.exit {
                let ty = self.operand(on);
                let is_number = self.is_int(ty) || matches!(self.kind(ty), TyKind::Bool | TyKind::Char);
                self.need(is_number, "a switch is on a number");
                let cases = &self.body[cases];
                let mut listed: Vec<i128> = cases.iter().map(|&(value, _)| value).collect();
                listed.sort_unstable();
                listed.dedup();
                self.need(listed.len() == cases.len(), "each case is listed once");
            }
            for to in block.exit.targets(&self.body.lists) {
                match is_reached.get_mut(to.index()) {
                    Some(reached) => *reached = true,
                    None => self.say(format!("there is no bb{}", to.index())),
                }
            }
        }
        for (index, _) in is_reached.iter().enumerate().filter(|(_, reached)| !**reached) {
            self.wrong.push(format!("bb{index}: nothing goes to it"));
        }
    }

    // ---------------------------------------------------------------------
    // Places

    fn place(&mut self, id: PlaceId) {
        let place = self.body[id];
        let own = self.ty(id);
        let Some(parent) = place.parent else {
            match place.step {
                Step::Local(local) => self.same(own, self.tables[self.body[local].ty], "the local"),
                Step::Static(_) => {}
                _ => self.say("only a local and a static stand alone".to_string()),
            }
            return;
        };
        self.need(parent < id, "a place comes after its parent");
        let ty = self.ty(parent);
        let expected = match place.step {
            Step::Local(_) | Step::Static(_) => return self.say("a local has no parent".to_string()),
            Step::Field(index) | Step::Payload(index) => {
                let held = kinds::held_by_value(self.db, self.env, ty);
                held.get(index as usize).copied()
            }
            Step::Deref => self.pointer(ty).map(|pointer| pointer.to),
            Step::Index(local) => {
                self.index(local);
                self.element(ty)
            }
            Step::FromStart(_) | Step::FromEnd { .. } => self.element(ty),
            Step::Range { start, end } => {
                self.index(start);
                self.index(end);
                match self.kind(ty) {
                    TyKind::Array(elem, _) => Some(self.db.types.intern(TyKind::Slice(elem))),
                    TyKind::Slice(_) | TyKind::Str => Some(ty),
                    _ => None,
                }
            }
            Step::Middle { .. } => match (self.kind(ty), self.kind(own)) {
                (TyKind::Array(elem, _), TyKind::Array(own_elem, _)) if elem == own_elem => Some(own),
                (TyKind::Slice(_), _) => Some(ty),
                _ => None,
            },
        };
        match expected {
            Some(expected) => self.same(own, expected, "the part"),
            None => {
                let ty = self.db.show(ty);
                self.say(format!("`{ty}` has no part {:?}", place.step));
            }
        }
    }

    fn index(&mut self, local: LocalId) {
        let usize_ty = self.db.types.intern(TyKind::Size { signed: false });
        self.same(self.tables[self.body[local].ty], usize_ty, "the index");
    }

    fn element(&self, ty: TyId) -> Option<TyId> {
        match self.kind(ty) {
            TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Simd(elem, _) => Some(elem),
            _ => None,
        }
    }

    // ---------------------------------------------------------------------
    // Statements

    fn operand(&mut self, operand: Operand) -> TyId {
        let (place, moves) = match operand {
            Operand::Copy(place) => (place, false),
            Operand::Move(place) => (place, true),
            Operand::Const(slot) => return self.constant(slot),
        };
        let ty = self.ty(place);
        // An instance may move what turns out to be `Copy`.
        if self.env.is_some()
            && let Some(copy) = self.db.core_def("Copy")
        {
            let is_copy = traits::solve(self.db, self.env, copy, List::EMPTY, ty).truth() == Some(true);
            if is_copy == moves {
                let ty = self.db.show(ty);
                self.say(format!("a `{ty}` is {}", if moves { "moved" } else { "copied" }));
            }
        }
        ty
    }

    fn constant(&self, slot: ConstSlot) -> TyId {
        self.tables[slot].ty
    }

    fn stmt(&mut self, stmt: Stmt) {
        match stmt {
            Stmt::Set { to, value } => self.value(value, self.ty(to)),
            Stmt::Call { to, callee, args } => {
                let args: Vec<TyId> = self.body[args].iter().map(|&arg| self.operand(arg)).collect();
                self.call(self.tables[callee], &args, self.ty(to));
            }
            Stmt::Drop(parts) => {
                for &part in &self.body[parts] {
                    if let Part::Block(place) = part {
                        self.need(
                            matches!(self.kind(self.ty(place)), TyKind::Own(_)),
                            "a block is of a `*own`",
                        );
                    }
                }
            }
            Stmt::Bounds(place) => {
                let step = self.body[place].step;
                let is_checked = matches!(step, Step::Index(_) | Step::Range { .. } | Step::FromStart(_));
                self.need(is_checked, "only an index is checked");
            }
            Stmt::End(_) | Stmt::Use(_) | Stmt::Asm(_) => {}
        }
    }

    fn has_address(&mut self, place: PlaceId) {
        let here = self.body[place];
        if let (Step::Field(_), Some(parent)) = (here.step, here.parent) {
            let around = self.ty(parent);
            let is_packed = kinds::is_packed(self.db, around);
            self.need(!is_packed, "a field of a packed struct has no address");
        }
    }

    fn value(&mut self, value: Value, to: TyId) {
        match value {
            Value::Use(operand) => {
                let ty = self.operand(operand);
                self.same(ty, to, "the value");
            }
            Value::Borrow { mutable, place, only } => {
                let of = self.ty(place);
                self.has_address(place);
                match self.kind(to) {
                    TyKind::Ref { mutable: own, to, .. } if own == mutable => self.same(of, to, "what is borrowed"),
                    _ => self.say("a borrow gives a reference".to_string()),
                }
                for &part in &self.body[only] {
                    let mut above = Some(part);
                    while above.is_some_and(|above| above != place) {
                        above = above.and_then(|above| self.body[above].parent);
                    }
                    self.need(above.is_some(), "only parts of the place are listed");
                }
            }
            Value::Address { mutable, place } => match self.kind(to) {
                TyKind::Raw { mutable: own, to } if own == mutable => {
                    self.has_address(place);
                    self.same(self.ty(place), to, "what is pointed at");
                }
                _ => self.say("an address is a raw pointer".to_string()),
            },
            Value::Unary(op, operand) => {
                let ty = self.operand(operand);
                self.same(ty, to, "the operand");
                let lane = self.lane(ty);
                let fits = match op {
                    UnOp::Neg(_) => self.is_int(lane) || matches!(self.kind(lane), TyKind::Float { .. }),
                    UnOp::Not => self.is_int(lane) || (self.kind(lane) == TyKind::Bool),
                };
                self.need(fits, "the operator is not for this type");
            }
            Value::Binary(op, lhs, rhs) => {
                let (lhs, rhs) = (self.operand(lhs), self.operand(rhs));
                self.binary(op, (lhs, rhs), to);
            }
            Value::Convert(how, operand) => {
                let from = self.operand(operand);
                self.convert(how, from, to);
            }
            Value::Build(parts) => {
                let parts: Vec<TyId> = self.body[parts].iter().map(|&part| self.operand(part)).collect();
                self.build(&parts, to);
            }
            Value::Variant { index, payload } => {
                let payload = self.operand(payload);
                let held = kinds::held_by_value(self.db, self.env, to);
                match held.get(index as usize) {
                    Some(&own) => self.same(payload, own, "the payload"),
                    None => self.say(format!("there is no variant {index}")),
                }
            }
            Value::Repeat { value, .. } => {
                let ty = self.operand(value);
                match self.kind(to) {
                    TyKind::Array(elem, _) => self.same(ty, elem, "the element"),
                    _ => self.say("only an array repeats a value".to_string()),
                }
            }
            Value::Tag(place) => {
                let ty = self.ty(place);
                let is_union = match self.kind(ty) {
                    TyKind::Named { def, .. } => !self.db.fields(def).tags.is_empty(),
                    TyKind::Record { union, .. } => union,
                    _ => false,
                };
                self.need(is_union && self.is_int(to), "only a union has a tag, which is a number");
            }
            Value::Len(place) => {
                let ty = self.ty(place);
                let has_len = matches!(self.kind(ty), TyKind::Array(..) | TyKind::Slice(_) | TyKind::Str);
                self.need(
                    has_len && self.is_int(to),
                    "only an array, a slice, and a `str` have a length",
                );
            }
            Value::TypeOf(place) => {
                let ty = self.ty(place);
                self.need(
                    matches!(self.kind(ty), TyKind::Any { .. }),
                    "only an `any` hides its type",
                );
            }
        }
    }

    /// The type of the lanes of a vector, or `ty` itself.
    fn lane(&self, ty: TyId) -> TyId {
        match self.kind(ty) {
            TyKind::Simd(lane, _) => lane,
            _ => ty,
        }
    }

    fn binary(&mut self, op: BinOp, (lhs, rhs): (TyId, TyId), to: TyId) {
        let lane = self.lane(lhs);
        let is_number = self.is_int(lane) || matches!(self.kind(lane), TyKind::Float { .. });
        match op {
            BinOp::Shl(_) | BinOp::Shr(_) => {
                self.same(lhs, to, "the left operand");
                self.need(
                    self.is_int(lane) && self.is_int(self.lane(rhs)),
                    "a shift is of integers",
                );
            }
            BinOp::Compare(_) => {
                self.same(rhs, lhs, "the right operand");
                self.need(self.kind(self.lane(to)) == TyKind::Bool, "a comparison gives a `bool`");
                let is_one = is_number
                    || matches!(
                        self.kind(lane),
                        TyKind::Bool | TyKind::Char | TyKind::Raw { .. } | TyKind::Type(_)
                    );
                self.need(is_one, "only what is one value is compared at once");
            }
            BinOp::Concat => {
                let arrays = [lhs, rhs, to].map(|ty| matches!(self.kind(ty), TyKind::Array(..)));
                self.need(arrays == [true; 3], "`++` is of arrays");
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                self.same(lhs, to, "the left operand");
                self.same(rhs, to, "the right operand");
                let fits = self.is_int(lane) || (self.kind(lane) == TyKind::Bool);
                self.need(fits, "the operator is of integers");
            }
            _ => {
                self.same(lhs, to, "the left operand");
                self.same(rhs, to, "the right operand");
                self.need(is_number, "arithmetic is of numbers");
            }
        }
    }

    fn convert(&mut self, how: Convert, from: TyId, to: TyId) {
        // The pointer in an optional one.
        let inner = |this: &Self, ty: TyId| match this.kind(ty) {
            TyKind::Named { def, args } if this.db.core_name(def) == Some("Option") => match this.db.types.list(args) {
                &[Arg::Ty(ty)] => ty,
                _ => ty,
            },
            _ => ty,
        };
        let (own, into) = (self.pointer(inner(self, from)), self.pointer(inner(self, to)));
        let lanes = (self.lane(from), self.lane(to));
        let fits = match (how, own, into) {
            (Convert::Number, None, None) => {
                let mut is_number = |ty: TyId| match self.db.types.kind(ty) {
                    TyKind::Float { .. } => true,
                    _ => values::kind_of(self.db, ty).is_some(),
                };
                is_number(lanes.0) && is_number(lanes.1)
            }
            (Convert::Pointer, Some(_), Some(_)) => true,
            (Convert::Expose, Some(_), None) => self.is_int(to),
            (Convert::Slice, Some(own), Some(into)) => {
                matches!(
                    (self.kind(own.to), self.kind(into.to)),
                    (TyKind::Array(..), TyKind::Slice(_))
                )
            }
            (Convert::Object, Some(own), Some(into)) => {
                !kinds::is_unsized(self.db, own.to) && matches!(self.kind(into.to), TyKind::Any { .. })
            }
            (Convert::Upcast, Some(own), Some(into)) => {
                matches!(
                    (self.kind(own.to), self.kind(into.to)),
                    (TyKind::Any { .. }, TyKind::Any { .. })
                )
            }
            _ => false,
        };
        if !fits {
            let (from, to) = (self.db.show(from), self.db.show(to));
            self.say(format!("`{from}` does not become `{to}` by {how:?}"));
        }
    }

    fn build(&mut self, parts: &[TyId], to: TyId) {
        let held = match self.kind(to) {
            TyKind::Array(elem, len) | TyKind::Simd(elem, len) => {
                let count = self.db.types.intern_value(Known::constant(parts.len() as i128));
                self.need(len == count, "there is a value for each element");
                vec![elem; parts.len()]
            }
            TyKind::Closure { .. } => closures::held(self.db, self.env, to).unwrap_or_default(),
            _ => kinds::held_by_value(self.db, self.env, to),
        };
        if held.len() != parts.len() {
            let ty = self.db.show(to);
            self.say(format!("`{ty}` has {} parts, not {}", held.len(), parts.len()));
        }
        for (&part, own) in parts.iter().zip(held) {
            self.same(part, own, "the part");
        }
    }

    // ---------------------------------------------------------------------
    // Calls

    fn call(&mut self, callee: Callee, args: &[TyId], to: TyId) {
        match callee {
            Callee::Fn(callee) => self.call_fn(callee, args, to),
            Callee::Value { ty, kind } => {
                let Some((&own, args)) = args.split_first() else {
                    return self.say("the value that is called comes first".to_string());
                };
                match (kind, self.kind(own)) {
                    (CallKind::Call, TyKind::Ref { mutable: false, to, .. })
                    | (CallKind::CallMut, TyKind::Ref { mutable: true, to, .. }) => self.same(to, ty, "the callee"),
                    (CallKind::CallOnce, _) => self.same(own, ty, "the callee"),
                    _ => self.say("the callee is borrowed as it is called".to_string()),
                }
                let (params, ret) = match self.kind(ty) {
                    TyKind::Fn { params, ret, .. } => (params, ret),
                    TyKind::Closure { id, args } => closures::signature(self.db, self.env, id, args),
                    TyKind::FnDef { def, args } => closures::declared(self.db, self.env, def, args),
                    _ => return,
                };
                let params = self.db.types.list(params).to_vec();
                self.passes(&params, args, false);
                self.same(ret, to, "the result");
            }
            Callee::Compare { ty, .. } => {
                self.need(args.len() == 2, "two are compared");
                for &arg in args {
                    match self.kind(arg) {
                        TyKind::Ref { mutable: false, to, .. } => self.same(to, ty, "what is compared"),
                        _ => self.say("what is compared is behind a `&`".to_string()),
                    }
                }
                self.need(self.kind(to) == TyKind::Bool, "a comparison gives a `bool`");
            }
        }
    }

    fn call_fn(&mut self, callee: FnRef, args: &[TyId], to: TyId) {
        if let Some("tag" | "tagname" | "destruct") = self.db.builtin_name(callee.def) {
            return self.need(args.len() == 1, "it takes one operand");
        }
        let signature = self.db.signature(callee.def);
        let subst = self.db.member_subst(callee.def, callee.args);
        let params: Vec<TyId> = signature
            .params
            .iter()
            .map(|&param| subst.ty(self.db, self.env, param))
            .collect();
        self.passes(&params, args, signature.variadic);
        let ret = subst.ty(self.db, self.env, signature.ret);
        self.same(ret, to, "the result");
    }

    fn passes(&mut self, params: &[TyId], args: &[TyId], variadic: bool) {
        let fits = (params.len() == args.len()) || (variadic && (args.len() > params.len()));
        self.need(fits, "there is an argument for each parameter");
        for (&param, &arg) in params.iter().zip(args) {
            self.same(arg, param, "the argument");
        }
    }
}

/// Reads and uses of a local that no way there gives a value, or after its
/// storage ended. In a program that keeps to the rules, each is a mistake in
/// the compiler. Moves out of a local do not count, and neither does a local that
/// is declared with no value, which `moves` follows.
pub fn unset(db: &Db, body: &Body) -> Vec<String> {
    let mut wrong: Vec<String> = Vec::new();
    // For each block, whether each local has a value on every way to its start.
    let mut starts: HashMap<usize, Vec<bool>> = HashMap::default();
    let mut first = vec![false; body.locals.len()];
    for param in body.param_ids() {
        first[param.index()] = true;
    }
    starts.insert(0, first);
    let mut left = vec![0];
    let mut is_final = false;
    loop {
        let index = match left.pop() {
            Some(index) => index,
            None if is_final => break,
            None => {
                is_final = true;
                left.extend(starts.keys().copied());
                continue;
            }
        };
        let block = body.blocks[index];
        let mut set = starts[&index].clone();
        for &stmt in &body[block.stmts] {
            let (reads, writes) = uses(body, stmt);
            for place in reads {
                if let Some(local) = root(body, place).filter(|&local| !set[local.index()] && !body[local].late)
                    && is_final
                {
                    let name = body[local].name.map_or(String::new(), |name| db.text(name).to_string());
                    wrong.push(format!("bb{index}: {name}%{} has no value", local.index()));
                }
            }
            if let Some(local) = writes.and_then(|place| root(body, place)) {
                set[local.index()] = true;
            }
            if let Stmt::End(local) = stmt {
                set[local.index()] = false;
            }
        }
        if let Exit::Switch { on, .. } = block.exit
            && let Some(local) = on.place().and_then(|place| root(body, place))
            && is_final
            && !set[local.index()]
        {
            wrong.push(format!("bb{index}: %{} has no value at the exit", local.index()));
        }
        if (block.exit == Exit::Return) && is_final && !set[0] {
            wrong.push(format!("bb{index}: there is no result"));
        }
        if is_final {
            continue;
        }
        for to in block.exit.targets(&body.lists) {
            let to = to.index();
            match starts.get_mut(&to) {
                None => {
                    starts.insert(to, set.clone());
                    left.push(to);
                }
                Some(own) => {
                    let mut changed = false;
                    for (own, &new) in own.iter_mut().zip(&set) {
                        changed |= *own && !new;
                        *own &= new;
                    }
                    if changed {
                        left.push(to);
                    }
                }
            }
        }
    }
    wrong.sort();
    wrong.dedup();
    wrong
}

/// The local that `place` is in.
fn root(body: &Body, place: PlaceId) -> Option<LocalId> {
    let mut place = body[place];
    while let Some(parent) = place.parent {
        place = body[parent];
    }
    match place.step {
        Step::Local(local) => Some(local),
        _ => None,
    }
}

/// The places that `stmt` reads, and the whole local that it writes.
fn uses(body: &Body, stmt: Stmt) -> (Vec<PlaceId>, Option<PlaceId>) {
    let mut reads: Vec<PlaceId> = Vec::new();
    let mut operand = |operand: Operand| reads.extend(operand.place());
    let mut writes = None;
    match stmt {
        Stmt::Set { to, value } => {
            writes = Some(to);
            match value {
                Value::Use(a) | Value::Unary(_, a) | Value::Convert(_, a) => operand(a),
                Value::Variant { payload: a, .. } | Value::Repeat { value: a, .. } => operand(a),
                Value::Binary(_, a, b) => [a, b].into_iter().for_each(operand),
                Value::Build(parts) => body[parts].iter().copied().for_each(operand),
                Value::Borrow { place, .. } | Value::Tag(place) | Value::Len(place) | Value::TypeOf(place) => {
                    reads.push(place);
                }
                Value::Address { .. } => {}
            }
        }
        Stmt::Call { to, args, .. } => {
            writes = Some(to);
            body[args].iter().copied().for_each(operand);
        }
        Stmt::Bounds(place) | Stmt::Use(place) => reads.push(place),
        Stmt::Asm(asm) => {
            for &(_, bind) in &body[asm].binds {
                match bind {
                    super::AsmBind::In(value) => reads.extend(value.place()),
                    super::AsmBind::Out { place, .. } => writes = Some(place),
                }
            }
        }
        Stmt::Drop(_) | Stmt::End(_) => {}
    }
    if let Some(place) = writes
        && body[place].parent.is_some()
    {
        // Writing a part goes through what is above it, but for fields.
        writes = None;
    }
    (reads, writes)
}
