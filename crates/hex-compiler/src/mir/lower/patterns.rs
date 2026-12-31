//! Patterns (spec 9.12). A pattern is lowered in two steps: `test` goes on only
//! when the value matches, and `bind` then gives each name its value (spec
//! 9.12.18). In between, a guard sees each name as the part that it stands for
//! (`name_parts`).

use hex_syntax::{fx::HashSet, index::Idx, list::List, stack};

use super::{Lowering, Named};
use crate::{
    bodies::tree::{Arm, PatKind, PatNode},
    mir::{BinOp, BlockId, Callee, Compare, ConstKind, Exit, LocalId, Operand, PlaceId, Step, Stmt, Value},
    resolve::LocalId as Name,
    types::{
        sets,
        ty::{TyId, TyKind},
    },
};

/// What the outside of a pattern tests, for the first test of a `match`.
enum Head {
    /// Nothing, or more than one number tells.
    Other,
    /// That the tag or the number in the place is one of these.
    Values(PlaceId, Vec<i128>),
    /// That the number in the place is from the first to the second.
    Range(PlaceId, i128, i128),
}

impl Lowering<'_, '_> {
    /// The type of what `pat` matches. A pattern that binds a reference has the
    /// type of the reference.
    pub fn matched_ty(&self, pat: PatNode) -> TyId {
        let ty = self.tree[pat].ty;
        match (&self.tree[pat].kind, self.cx.db.types.kind(ty)) {
            (PatKind::Bind { by_ref: Some(_), .. }, TyKind::Ref { to, .. }) => to,
            _ => ty,
        }
    }

    /// The patterns directly in `pat`, with the part of `place` that each
    /// matches.
    fn parts(&mut self, pat: PatNode, place: PlaceId) -> Vec<(PatNode, PlaceId)> {
        let tree = self.tree;
        let mut steps: Vec<(PatNode, Step)> = Vec::new();
        match tree[pat].kind {
            PatKind::Struct(ref fields) => {
                steps.extend(fields.iter().map(|&(index, pat)| (pat, Step::Field(index))));
            }
            PatKind::Union { variant, payload } => {
                steps.extend(payload.map(|pat| (pat, Step::Payload(variant))));
            }
            PatKind::Deref(inner) => steps.push((inner, Step::Deref)),
            PatKind::Slice { ref front, rest: _, middle, ref back } => {
                let first = front.iter().enumerate();
                steps.extend(first.map(|(index, &pat)| (pat, Step::FromStart(index as u32))));
                let between = Step::Middle { front: front.len() as u32, back: back.len() as u32 };
                steps.extend(middle.map(|pat| (pat, between)));
                let last = back.iter().enumerate();
                steps.extend(last.map(|(index, &pat)| {
                    let least = (front.len() + back.len()) as u32;
                    (pat, Step::FromEnd { back: (back.len() - index) as u32, least })
                }));
            }
            _ => {}
        }
        let mut parts = Vec::with_capacity(steps.len());
        for (pat, step) in steps {
            let ty = self.matched_ty(pat);
            parts.push((pat, self.part(place, step, ty)));
        }
        parts
    }

    /// The names that `pat` binds. Each alternative of a `|` binds the same.
    pub fn bound_names(&self, pat: PatNode) -> Vec<Name> {
        let mut names = Vec::new();
        let mut left = vec![pat];
        while let Some(pat) = left.pop() {
            match self.tree[pat].kind {
                PatKind::Bind { local, .. } => names.push(local),
                PatKind::Struct(ref fields) => left.extend(fields.iter().rev().map(|&(_, pat)| pat)),
                PatKind::Union { payload, .. } => left.extend(payload),
                PatKind::Deref(inner) => left.push(inner),
                PatKind::Slice { ref front, middle, ref back, .. } => {
                    left.extend(back.iter().rev().chain(&middle).chain(front.iter().rev()));
                }
                PatKind::Or(ref alternatives) => left.extend(alternatives.first()),
                _ => {}
            }
        }
        names
    }

    // ---------------------------------------------------------------------
    // Tests

    /// Goes on when the value in `place` matches `pat`, and to `miss` when not.
    /// For a pattern with a guard, the names in the alternatives of a `|` are
    /// made to refer to where they are.
    pub fn test(&mut self, pat: PatNode, place: PlaceId, miss: BlockId, is_guarded: bool) {
        stack::deep(|| {
            self.test_here(pat, place, miss, is_guarded);
            for (pat, place) in self.parts(pat, place) {
                self.test(pat, place, miss, is_guarded);
            }
        });
    }

    /// Tests what `pat` says itself, and not what the patterns in it do, but for
    /// those of a `|`.
    fn test_here(&mut self, pat: PatNode, place: PlaceId, miss: BlockId, is_guarded: bool) {
        let tree = self.tree;
        match tree[pat].kind {
            PatKind::Wild | PatKind::Bind { .. } | PatKind::Struct(_) | PatKind::Deref(_) | PatKind::Error => {}
            PatKind::Union { variant, .. } => {
                let next = self.b.block();
                self.test_variant(place, variant, next, miss);
                self.b.begin(next);
            }
            PatKind::Value(value) => self.test_values(Operand::Copy(place), &[value], miss),
            PatKind::Float(bits) => {
                let value = self.constant(ConstKind::Float(bits), tree[pat].ty);
                self.test_compare(Compare::Eq, Operand::Copy(place), value, miss);
            }
            PatKind::Type(ty) => {
                let value = self.constant(ConstKind::Type(ty), tree[pat].ty);
                self.test_compare(Compare::Eq, Operand::Copy(place), value, miss);
            }
            PatKind::Str(text) => {
                let ty = tree[pat].ty;
                let text = self.constant(ConstKind::Str(text), ty);
                let str_ty = self.cx.intern(TyKind::Str);
                let bool_ty = self.cx.intern(TyKind::Bool);
                let callee = self.b.callee(Callee::Compare { how: Compare::Eq, ty: str_ty });
                let args = self.b.lists().operands.alloc(&[Operand::Copy(place), text]);
                let to = self.scratch(bool_ty);
                self.stmt(Stmt::Call { to, callee, args });
                self.test_values(Operand::Copy(to), &[1], miss);
            }
            PatKind::Range(low, high) => self.test_range(place, low, high, miss),
            PatKind::Slice { ref front, rest, middle: _, ref back } => {
                if let TyKind::Slice(_) = self.cx.db.types.kind(self.ty(place)) {
                    self.test_len(place, front.len() + back.len(), rest, miss);
                }
            }
            PatKind::Or(ref alternatives) => self.test_any(pat, alternatives, place, miss, is_guarded),
        }
    }

    /// Goes on when `on` is one of `values`.
    fn test_values(&mut self, on: Operand, values: &[i128], miss: BlockId) {
        let next = self.b.block();
        let cases: Vec<(i128, BlockId)> = values.iter().map(|&value| (value, next)).collect();
        let cases = self.b.lists().cases.alloc(&cases);
        self.exit(Exit::Switch { on, cases, otherwise: miss });
        self.b.begin(next);
    }

    fn test_compare(&mut self, how: Compare, lhs: Operand, rhs: Operand, miss: BlockId) {
        let bool_ty = self.cx.intern(TyKind::Bool);
        let holds = self.hold(Value::Binary(BinOp::Compare(how), lhs, rhs), bool_ty);
        self.test_values(Operand::Copy(holds), &[1], miss);
    }

    fn test_range(&mut self, place: PlaceId, low: i128, high: i128, miss: BlockId) {
        let ty = self.ty(place);
        // A bound that every value of the type keeps to is not tested.
        let base = self.cx.db.types.base(ty);
        let limits = sets::limits(self.cx.db, base);
        let ranges = sets::ranges(self.cx.db, ty).unwrap_or_else(|| limits.into_iter().collect());
        let least = ranges.first().map_or(low, |&(least, _)| least);
        let most = ranges.last().map_or(high, |&(_, past)| past - 1);
        for (bound, is_tested, how) in [(low, low > least, Compare::Ge), (high, high < most, Compare::Le)] {
            if is_tested {
                let bound = self.constant(ConstKind::Int(bound), ty);
                self.test_compare(how, Operand::Copy(place), bound, miss);
            }
        }
    }

    /// Goes on when the slice in `place` has `count` elements, or with `more`,
    /// at least as many.
    fn test_len(&mut self, place: PlaceId, count: usize, more: bool, miss: BlockId) {
        if more && (count == 0) {
            return;
        }
        let usize_ty = self.cx.usize();
        let len = Operand::Copy(self.hold(Value::Len(place), usize_ty));
        if more {
            let count = self.constant(ConstKind::Int(count as i128), usize_ty);
            self.test_compare(Compare::Ge, len, count, miss);
        } else {
            self.test_values(len, &[count as i128], miss);
        }
    }

    /// Goes on when one of `alternatives` matches, the first that does.
    fn test_any(&mut self, pat: PatNode, alternatives: &[PatNode], place: PlaceId, miss: BlockId, is_guarded: bool) {
        if let Head::Values(at, values) = self.head(pat, place) {
            let on = self.tested(at);
            return self.test_values(on, &values, miss);
        }
        let names = self.bound_names(pat);
        let which = match names.is_empty() {
            true => None,
            false => {
                let ty = self.cx.usize();
                let local = self.temp_local(ty);
                self.chosen.insert(pat, local);
                Some(local)
            }
        };
        if is_guarded {
            for &name in &names {
                let ty = self.tree.locals[Idx::index(name)].ty;
                let to = match (self.mode_of(pat, name), self.cx.db.types.kind(ty)) {
                    (Some(_), TyKind::Ref { to, .. }) => to,
                    _ => ty,
                };
                let ty = self.cx.reference(false, to);
                let local = self.temp_local(ty);
                self.guard_refs.insert(name, local);
            }
        }
        let hit = self.b.block();
        for (index, &alternative) in alternatives.iter().enumerate() {
            let is_last = (index + 1) == alternatives.len();
            let next = if is_last { miss } else { self.b.block() };
            self.test(alternative, place, next, is_guarded);
            if let Some(which) = which {
                let usize_ty = self.cx.usize();
                let which = self.b.local_place(which);
                let index = self.constant(ConstKind::Int(index as i128), usize_ty);
                self.set(which, Value::Use(index));
                if is_guarded {
                    self.refer(alternative, place);
                }
            }
            self.goto(hit);
            if !is_last {
                self.b.begin(next);
            }
        }
        self.b.begin(hit);
    }

    /// How `pat` binds `name`: by value, or by a reference of this kind.
    fn mode_of(&self, pat: PatNode, name: Name) -> Option<bool> {
        let mut left = vec![pat];
        while let Some(pat) = left.pop() {
            match self.tree[pat].kind {
                PatKind::Bind { local, by_ref } if local == name => return by_ref,
                PatKind::Struct(ref fields) => left.extend(fields.iter().map(|&(_, pat)| pat)),
                PatKind::Union { payload, .. } => left.extend(payload),
                PatKind::Deref(inner) => left.push(inner),
                PatKind::Slice { ref front, middle, ref back, .. } => {
                    left.extend(front.iter().chain(&middle).chain(back));
                }
                PatKind::Or(ref alternatives) => left.extend(alternatives),
                _ => {}
            }
        }
        None
    }

    /// Points the reference that a guard sees each name of `pat` through at the
    /// part it stands for.
    fn refer(&mut self, pat: PatNode, place: PlaceId) {
        if let PatKind::Bind { local, .. } = self.tree[pat].kind
            && let Some(&reference) = self.guard_refs.get(&local)
        {
            let reference = self.b.local_place(reference);
            let place = self.with_address(place);
            self.set(reference, Value::Borrow { mutable: false, place, only: List::EMPTY });
        }
        for (pat, place) in self.parts(pat, place) {
            self.refer(pat, place);
        }
    }

    /// The tag or the number in `place`, to be compared.
    fn tested(&mut self, place: PlaceId) -> Operand {
        match self.cx.db.types.kind(self.ty(place)) {
            TyKind::Named { .. } | TyKind::Record { .. } => self.tag(place),
            _ => Operand::Copy(place),
        }
    }

    // ---------------------------------------------------------------------
    // The first test of a `match`

    /// What the outside of `pat` tests. A `|` of numbers or of variants alone is
    /// one test.
    fn head(&mut self, pat: PatNode, place: PlaceId) -> Head {
        let tree = self.tree;
        match tree[pat].kind {
            PatKind::Value(value) => Head::Values(place, vec![value]),
            PatKind::Range(low, high) => Head::Range(place, low, high),
            PatKind::Union { variant, .. } => {
                let tag = self.tag_value(self.ty(place), variant);
                Head::Values(place, vec![tag])
            }
            PatKind::Deref(inner) => {
                let ty = self.matched_ty(inner);
                let place = self.part(place, Step::Deref, ty);
                self.head(inner, place)
            }
            PatKind::Or(ref alternatives) => {
                let mut all = Vec::with_capacity(alternatives.len());
                for &alternative in alternatives {
                    match tree[alternative].kind {
                        PatKind::Value(value) => all.push(value),
                        PatKind::Union { variant, payload: None } => {
                            all.push(self.tag_value(self.ty(place), variant));
                        }
                        _ => return Head::Other,
                    }
                }
                Head::Values(place, all)
            }
            _ => Head::Other,
        }
    }

    /// Goes from the tag or the number that several arms test to the first arm
    /// that may take it: to `tests` for one whose outside tests something else,
    /// and otherwise to the block given back for it, where its outside is known
    /// to match. `None` when fewer than two arms test it.
    pub fn switch_arms(&mut self, place: PlaceId, arms: &[Arm], tests: &[BlockId]) -> Option<Vec<BlockId>> {
        let heads: Vec<Head> = arms.iter().map(|arm| self.head(arm.pat, place)).collect();
        let mut at = None;
        let mut count = 0;
        for head in &heads {
            if let Head::Values(own, _) = *head {
                if *at.get_or_insert(own) != own {
                    return None;
                }
                count += 1;
            }
        }
        let at = at.filter(|_| count >= 2)?;
        let inside: Vec<BlockId> = arms.iter().map(|_| self.b.block()).collect();
        // The arms so far that may take values that are not listed.
        let mut loose: Vec<usize> = Vec::new();
        let mut cases: Vec<(i128, BlockId)> = Vec::new();
        let mut seen: HashSet<i128> = HashSet::default();
        for (index, head) in heads.iter().enumerate() {
            let Head::Values(_, values) = head else {
                loose.push(index);
                // Nothing goes past an arm that takes every value.
                match (arms[index].guard, &self.tree[arms[index].pat].kind) {
                    (None, PatKind::Wild | PatKind::Bind { .. }) => break,
                    _ => continue,
                }
            };
            for &value in values {
                if !seen.insert(value) {
                    continue;
                }
                let takes = |&&index: &&usize| match heads[index] {
                    Head::Range(own, low, high) => (own != at) || ((low <= value) && (value <= high)),
                    _ => true,
                };
                let first = loose.iter().find(takes);
                cases.push((value, first.map_or(inside[index], |&first| tests[first])));
            }
        }
        let on = self.tested(at);
        let otherwise = match loose.first() {
            Some(&first) => tests[first],
            // Every value is listed.
            None => cases.pop().map_or(tests[arms.len()], |(_, last)| last),
        };
        let cases = self.b.lists().cases.alloc(&cases);
        self.exit(Exit::Switch { on, cases, otherwise });
        Some(inside)
    }

    /// Tests the outside of `pat`, as `head` gives it.
    pub fn test_head(&mut self, pat: PatNode, place: PlaceId, miss: BlockId) {
        match self.head(pat, place) {
            Head::Values(at, values) => {
                let on = self.tested(at);
                self.test_values(on, &values, miss);
            }
            Head::Range(at, low, high) => self.test_range(at, low, high, miss),
            Head::Other => {}
        }
    }

    /// Tests what `test_head` leaves.
    pub fn test_inside(&mut self, pat: PatNode, place: PlaceId, miss: BlockId, is_guarded: bool) {
        match (self.head(pat, place), &self.tree[pat].kind) {
            (Head::Other, _) => self.test(pat, place, miss, is_guarded),
            (_, PatKind::Deref(_)) => {
                for (pat, place) in self.parts(pat, place) {
                    self.test_inside(pat, place, miss, is_guarded);
                }
            }
            (_, PatKind::Union { .. }) => {
                for (pat, place) in self.parts(pat, place) {
                    self.test(pat, place, miss, is_guarded);
                }
            }
            _ => {}
        }
    }

    // ---------------------------------------------------------------------
    // Names

    /// Makes each name of `pat` stand for the part of `place` that it matches,
    /// for its guard.
    pub fn name_parts(&mut self, pat: PatNode, place: PlaceId) {
        match self.tree[pat].kind {
            PatKind::Bind { local, by_ref } => {
                self.names.insert(local, Named::Part { place, by_ref });
            }
            PatKind::Or(_) => {
                for name in self.bound_names(pat) {
                    let Some(&reference) = self.guard_refs.get(&name) else {
                        unreachable!("the test of a pattern with a guard makes one for each name");
                    };
                    let reference = self.b.local_place(reference);
                    let to = match self.cx.db.types.kind(self.ty(reference)) {
                        TyKind::Ref { to, .. } => to,
                        _ => self.ty(reference),
                    };
                    let place = self.part(reference, Step::Deref, to);
                    let by_ref = self.mode_of(pat, name);
                    self.names.insert(name, Named::Part { place, by_ref });
                }
            }
            _ => {
                for (pat, place) in self.parts(pat, place) {
                    self.name_parts(pat, place);
                }
            }
        }
    }

    /// Gives each name of `pat`, which `place` matches, its value, and drops
    /// them when the scope is left.
    pub fn bind_all(&mut self, pat: PatNode, place: PlaceId) {
        for local in self.bind(pat, place) {
            self.push(local);
        }
    }

    /// Gives each name of `pat` its value, and gives back their locals.
    pub fn bind(&mut self, pat: PatNode, place: PlaceId) -> Vec<LocalId> {
        let names = self.bound_names(pat);
        let locals = names.into_iter().map(|name| self.declare(name)).collect();
        let around = self.matched.replace(place);
        self.fill(pat, place);
        self.matched = around;
        locals
    }

    /// Finds which of `alternatives` matches where one of them always does, so that
    /// nothing tested `pat` before.
    fn test_alternatives(&mut self, pat: PatNode, alternatives: &[PatNode], place: PlaceId) -> LocalId {
        let miss = self.b.block();
        self.test_any(pat, alternatives, place, miss, false);
        let hit = self.b.block();
        self.goto(hit);
        self.b.begin(miss);
        self.exit(Exit::Unreachable);
        self.b.begin(hit);
        self.chosen.remove(&pat).expect("a pattern that was tested has one")
    }

    fn fill(&mut self, pat: PatNode, place: PlaceId) {
        let tree = self.tree;
        match tree[pat].kind {
            PatKind::Bind { local, by_ref } => {
                let Some(&Named::Local(local)) = self.names.get(&local) else {
                    unreachable!("each name of a pattern is declared before it is given a value");
                };
                let at = std::mem::replace(&mut self.at, tree[pat].span);
                let value = match by_ref {
                    Some(mutable) => Value::Borrow { mutable, place, only: List::EMPTY },
                    None => Value::Use(self.read(place)),
                };
                let local = self.b.local_place(local);
                self.set(local, value);
                self.at = at;
            }
            PatKind::Or(ref alternatives) => {
                if self.bound_names(pat).is_empty() {
                    return;
                }
                let which = match self.chosen.remove(&pat) {
                    Some(which) => which,
                    None => self.test_alternatives(pat, alternatives, place),
                };
                let which = Operand::Copy(self.b.local_place(which));
                let cases: Vec<(i128, BlockId)> = (0..alternatives.len())
                    .map(|index| (index as i128, self.b.block()))
                    .collect();
                let done = self.b.block();
                self.switch(which, &cases);
                for (&alternative, &(_, block)) in alternatives.iter().zip(&cases) {
                    self.b.begin(block);
                    self.fill(alternative, place);
                    self.goto(done);
                }
                self.b.begin(done);
            }
            _ => {
                for (pat, place) in self.parts(pat, place) {
                    self.fill(pat, place);
                }
            }
        }
    }
}
