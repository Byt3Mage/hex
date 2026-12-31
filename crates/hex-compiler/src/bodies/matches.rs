//! Whether patterns cover every value (spec 9.2.3, 9.11.2), by Maranget's
//! algorithm: the patterns are rows of a matrix, and for each constructor of
//! the first column's type, those that accept it are taken apart. A value that
//! no row accepts is the one the message names.

use hex_syntax::{fx::HashSet, stack};

use super::{
    BodyErrorKind, BodyWarningKind, Checker,
    places::Shape,
    tree::{Arm, Kind, Node, PatKind, PatNode},
};
use crate::{
    diagnostics::{Diagnostic, Reported},
    made::Made,
    types::{
        sets,
        ty::{Arg, Field, TyId, TyKind},
    },
};

/// A pattern as it is compared: what it binds plays no part.
#[derive(Clone, Copy)]
enum Cell {
    Any,
    Pat(PatNode),
}

type Row = Vec<Cell>;

/// How many steps one `match` may take. More are needed only by patterns made
/// to need them, since each step splits the cases of one column.
const MOST_STEPS: usize = 1 << 18;

/// A constructor of a type, with the values it is applied to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctor {
    /// From the first to the second, both included.
    Values(i128, i128),
    Struct,
    Variant(u32),
    /// A value of an open union that is no variant.
    Unlisted,
    /// A slice, or an array, of `front + back` elements, or of at least as
    /// many when `more`.
    Slice {
        front: usize,
        back: usize,
        more: bool,
    },
}

impl Checker<'_> {
    /// Reports each `match` that does not cover every value, and each pattern
    /// that must match every value and does not.
    pub fn check_matches(&mut self) {
        for pat in std::mem::take(&mut self.after.irrefutable) {
            let rows = vec![vec![Cell::Pat(pat)]];
            let (ty, span) = (self.body[pat].ty, self.body[pat].span);
            if let Some(missing) = self.missing(rows, ty) {
                self.error(span, BodyErrorKind::Refutable { missing });
            }
        }
        for (pat, value) in std::mem::take(&mut self.after.conditions) {
            self.check_condition(pat, value);
        }
        for node in std::mem::take(&mut self.after.matches) {
            let Kind::Match { scrutinee, ref arms } = self.body[node].kind else { continue };
            // An arm with a guard may not run.
            let sure = arms.iter().filter(|arm| arm.guard.is_none());
            let rows: Vec<Row> = sure.map(|arm| vec![Cell::Pat(arm.pat)]).collect();
            let ty = self.body[scrutinee].ty;
            if let Some(missing) = self.missing(rows, ty) {
                let span = self.body[scrutinee].span;
                self.error(span, BodyErrorKind::NotExhaustive { missing });
            }
            self.check_arms(node);
        }
    }

    /// Warns of each arm of the `match` at `node` that the arms before it leave nothing
    /// for (spec 9.11.13).
    fn check_arms(&mut self, node: Node) {
        // What an arm matches is not known where there is an error. In an instance, other
        // arguments may leave something for it.
        let mut def = self.def;
        while let Some(&Made::Value { of }) = self.db.made(def) {
            def = of;
        }
        if self.db.made(def).is_some() || Reported::earlier(&self.body.diagnostics).is_some() {
            return;
        }
        let Kind::Match { scrutinee, ref arms } = self.body[node].kind else { return };
        let arms: Vec<(PatNode, bool)> = arms.iter().map(|arm| (arm.pat, arm.guard.is_none())).collect();
        let ty = self.body[scrutinee].ty;
        // A number among many is looked up, and compared with no other.
        let mut numbers: HashSet<i128> = HashSet::default();
        let mut others: Vec<Row> = Vec::new();
        let mut before: Vec<Row> = Vec::with_capacity(arms.len());
        for (pat, is_sure) in arms {
            let mut own = Vec::new();
            self.flatten(vec![Cell::Pat(pat)], &mut own);
            let mut steps = MOST_STEPS;
            let is_reached = own.iter().any(|row| match self.number_of(row[0]) {
                Some(number) => !numbers.contains(&number) && self.takes_more(&others, row.clone(), &[ty], &mut steps),
                None => self.takes_more(&before, row.clone(), &[ty], &mut steps),
            });
            if !is_reached {
                // A pattern that could not be read may have been any.
                if self.body.pats.iter().any(|pat| matches!(pat.kind, PatKind::Error)) {
                    return;
                }
                self.warn(self.body[pat].span, BodyWarningKind::NeverRuns);
            }
            if !is_sure {
                continue;
            }
            for row in own {
                match self.number_of(row[0]) {
                    Some(number) => {
                        numbers.insert(number);
                    }
                    None => others.push(row.clone()),
                }
                before.push(row);
            }
        }
    }

    fn number_of(&self, cell: Cell) -> Option<i128> {
        match cell {
            Cell::Pat(pat) if let PatKind::Value(value) = self.body[pat].kind => Some(value),
            _ => None,
        }
    }

    /// Whether `row` matches values of the types `tys` that none of `rows` does. The first
    /// of each of `rows` is no `|` and no reference.
    fn takes_more(&mut self, rows: &[Row], row: Row, tys: &[TyId], steps: &mut usize) -> bool {
        stack::deep(|| self.takes_more_in(rows, row, tys, steps))
    }

    fn takes_more_in(&mut self, rows: &[Row], row: Row, tys: &[TyId], steps: &mut usize) -> bool {
        let Some((&ty, rest)) = tys.split_first() else { return rows.is_empty() };
        if rows.is_empty() || (*steps == 0) {
            return true;
        }
        *steps -= 1;
        let mut ty = ty;
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty) {
            ty = to;
        }
        let mut own = Vec::new();
        self.flatten(row, &mut own);
        let mut all = rows.to_vec();
        all.extend_from_slice(&own);
        // The rows that match where the first part is taken away, for the next one.
        let next = |this: &Self, rows: &[Row], take: &dyn Fn(Cell) -> Option<Row>| {
            let mut out = Vec::new();
            for row in rows {
                if let Some(mut taken) = take(row[0]) {
                    taken.extend_from_slice(&row[1..]);
                    match taken.is_empty() {
                        true => out.push(taken),
                        false => this.flatten(taken, &mut out),
                    }
                }
            }
            out
        };
        let Some(ctors) = self.constructors(ty, &all) else {
            // Values that cannot be listed: one that `own` names, or for a pattern that
            // matches anything, one that nothing names.
            return own.into_iter().any(|row| {
                let first = row[0];
                let take = |cell: Cell| (self.is_same(cell, first) || matches!(cell, Cell::Any)).then(Vec::new);
                let left = next(self, rows, &take);
                self.takes_more(&left, row[1..].to_vec(), rest, steps)
            });
        };
        for ctor in ctors {
            let parts = self.parts_of(ty, ctor);
            let count = parts.len();
            let taken = next(self, &own, &|cell| self.take_apart(cell, ctor, count));
            if taken.is_empty() {
                continue;
            }
            let left = next(self, rows, &|cell| self.take_apart(cell, ctor, count));
            let mut tys = parts;
            tys.extend_from_slice(rest);
            if taken.into_iter().any(|row| self.takes_more(&left, row, &tys, steps)) {
                return true;
            }
        }
        false
    }

    /// Whether the two name one value of a type whose values cannot be listed.
    fn is_same(&self, a: Cell, b: Cell) -> bool {
        let (Cell::Pat(a), Cell::Pat(b)) = (a, b) else { return false };
        match (&self.body[a].kind, &self.body[b].kind) {
            (PatKind::Str(a), PatKind::Str(b)) => a == b,
            (PatKind::Float(a), PatKind::Float(b)) => a == b,
            (PatKind::Type(a), PatKind::Type(b)) => a == b,
            _ => false,
        }
    }

    /// Whether `arms` match every value of `ty` that is the variant `index`, or for a
    /// `bool`, that number.
    pub fn covers(&mut self, arms: &[Arm], ty: TyId, index: u32) -> bool {
        let ty = self.resolve(ty);
        let ctor = match self.db.types.kind(ty) {
            TyKind::Bool => Ctor::Values(index.into(), index.into()),
            _ => Ctor::Variant(index),
        };
        let parts = self.parts_of(ty, ctor);
        let mut rows = Vec::new();
        for arm in arms.iter().filter(|arm| arm.guard.is_none()) {
            self.flatten(vec![Cell::Pat(arm.pat)], &mut rows);
        }
        let taken = rows.iter().filter_map(|row| self.take_apart(row[0], ctor, parts.len()));
        let taken: Vec<Row> = taken.collect();
        let mut steps = MOST_STEPS;
        !taken.is_empty() && self.uncovered(taken, &parts, &mut steps).is_none()
    }

    /// Warns of a condition that is one binding which always matches (spec
    /// 9.11.11).
    fn check_condition(&mut self, pat: PatNode, value: Node) {
        let (ty, span) = (self.body[pat].ty, self.body[pat].span);
        let is_inside = |error: &Diagnostic| (error.span.start >= span.start) && (error.span.end <= span.end);
        let failed = self.db.types.has_error(Arg::Ty(ty)) || self.body.diagnostics.iter().any(is_inside);
        if failed || self.missing(vec![vec![Cell::Pat(pat)]], ty).is_some() {
            return;
        }
        let mut matched = self.body[value].ty;
        while let TyKind::Ref { to, .. } = self.db.types.kind(matched) {
            matched = to;
        }
        let hint = match (self.db.types.kind(matched), &self.body[pat].kind) {
            (_, PatKind::Bind { local, .. }) if self.outcome(matched).is_some() => {
                let name = self.body.locals[local.index()].name.name;
                format!("; write `{}!` to test for a value", self.db.text(name))
            }
            _ => String::new(),
        };
        self.warn(span, BodyWarningKind::AlwaysMatches { hint });
    }

    /// A value of the type `ty` that none of `rows` matches, as a pattern.
    fn missing(&mut self, rows: Vec<Row>, ty: TyId) -> Option<String> {
        let mut steps = MOST_STEPS;
        let found = self.uncovered(rows, &[ty], &mut steps)?;
        Some(found.into_iter().next().unwrap_or_else(|| "_".to_string()))
    }

    /// Values of the types `tys` that no row matches together.
    fn uncovered(&mut self, rows: Vec<Row>, tys: &[TyId], steps: &mut usize) -> Option<Vec<String>> {
        stack::deep(|| self.uncovered_in(rows, tys, steps))
    }

    fn uncovered_in(&mut self, rows: Vec<Row>, tys: &[TyId], steps: &mut usize) -> Option<Vec<String>> {
        let Some((&ty, rest)) = tys.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        if *steps == 0 {
            return Some(vec!["_".to_string(); tys.len()]);
        }
        *steps -= 1;
        // Alternatives are rows of their own, and references are looked
        // through.
        let mut flat: Vec<Row> = Vec::with_capacity(rows.len());
        for row in rows {
            self.flatten(row, &mut flat);
        }
        let mut ty = ty;
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty) {
            ty = to;
        }
        let all_any = flat.iter().all(|row| matches!(row[0], Cell::Any));
        let is_empty = match self.db.types.kind(ty) {
            TyKind::Never => true,
            TyKind::Pattern { set, .. } => set.is_empty(),
            _ => false,
        };
        if all_any && !is_empty {
            let rows = flat.into_iter().map(|row| row[1..].to_vec()).collect();
            let mut found = self.uncovered(rows, rest, steps)?;
            found.insert(0, "_".to_string());
            return Some(found);
        }
        let Some(ctors) = self.constructors(ty, &flat) else {
            // Only a pattern that matches anything covers these.
            let rows = flat.iter().filter(|row| matches!(row[0], Cell::Any));
            let rows = rows.map(|row| row[1..].to_vec()).collect();
            let mut found = self.uncovered(rows, rest, steps)?;
            found.insert(0, "_".to_string());
            return Some(found);
        };
        for ctor in ctors {
            let parts = self.parts_of(ty, ctor);
            let mut rows = Vec::new();
            for row in &flat {
                if let Some(mut taken) = self.take_apart(row[0], ctor, parts.len()) {
                    taken.extend_from_slice(&row[1..]);
                    rows.push(taken);
                }
            }
            let count = parts.len();
            let mut tys = parts;
            tys.extend_from_slice(rest);
            if let Some(mut found) = self.uncovered(rows, &tys, steps) {
                let rest = found.split_off(count);
                let mut out = vec![self.show_ctor(ty, ctor, &found)];
                out.extend(rest);
                return Some(out);
            }
        }
        None
    }

    /// Adds `row` to `out`, once for each alternative of its first pattern.
    fn flatten(&self, row: Row, out: &mut Vec<Row>) {
        stack::deep(|| self.flatten_in(row, out));
    }

    fn flatten_in(&self, row: Row, out: &mut Vec<Row>) {
        let Cell::Pat(pat) = row[0] else {
            out.push(row);
            return;
        };
        let with = |cell: Cell| {
            let mut row = row.clone();
            row[0] = cell;
            row
        };
        match &self.body[pat].kind {
            PatKind::Or(alternatives) => {
                for &alternative in alternatives {
                    self.flatten(with(Cell::Pat(alternative)), out);
                }
            }
            PatKind::Deref(inner) => self.flatten(with(Cell::Pat(*inner)), out),
            // One with an error is not to blame for what is missing.
            PatKind::Wild | PatKind::Bind { .. } | PatKind::Error => out.push(with(Cell::Any)),
            _ => out.push(row),
        }
    }

    /// The constructors that every value of `ty` has one of, split as far as
    /// the rows tell them apart. `None` when there are too many to list.
    fn constructors(&mut self, ty: TyId, rows: &[Row]) -> Option<Vec<Ctor>> {
        match self.db.types.kind(ty) {
            TyKind::Never => return Some(Vec::new()),
            TyKind::Array(_, len) => {
                let len = self.db.types.value(len).as_constant();
                let (front, back) = self.widest(rows);
                // What is between the elements that some row lists needs no
                // look.
                return Some(vec![match len {
                    Some(len) if (len as usize) <= (front + back) => {
                        Ctor::Slice { front: len as usize, back: 0, more: false }
                    }
                    _ => Ctor::Slice { front, back, more: true },
                }]);
            }
            TyKind::Slice(_) => {
                let (front, back) = self.widest(rows);
                let mut ctors: Vec<Ctor> = (0..(front + back))
                    .map(|len| Ctor::Slice { front: len, back: 0, more: false })
                    .collect();
                ctors.push(Ctor::Slice { front, back, more: true });
                return Some(ctors);
            }
            _ => {}
        }
        if self.db.types.kind(ty) == TyKind::Bool {
            return Some(self.split(vec![(0, 0), (1, 1)], rows));
        }
        // A set that names a parameter may have any value of its base.
        let base = self.db.types.base(ty);
        if let Some(ranges) = sets::ranges(self.db, ty).or_else(|| sets::ranges(self.db, base)) {
            let whole = ranges.into_iter().map(|(start, end)| (start, end - 1)).collect();
            return Some(self.split(whole, rows));
        }
        let parts = self.parts(ty)?;
        Some(match parts.shape {
            Shape::Struct | Shape::Packed => vec![Ctor::Struct],
            Shape::Union => {
                let unlisted = self.is_open_union(ty).then_some(Ctor::Unlisted);
                let variants = (0..parts.fields.len()).map(|index| Ctor::Variant(index as u32));
                variants.chain(unlisted).collect()
            }
            Shape::Raw => return None,
        })
    }

    /// The most elements that a row lists before and after its `..`.
    fn widest(&self, rows: &[Row]) -> (usize, usize) {
        let mut widest = (0, 0);
        for row in rows {
            if let Cell::Pat(pat) = row[0]
                && let PatKind::Slice { front, rest, back, .. } = &self.body[pat].kind
            {
                // One with no `..` tells its own length from those above it.
                let front = front.len() + usize::from(!rest);
                widest = (widest.0.max(front), widest.1.max(back.len()));
            }
        }
        widest
    }

    /// The ranges `whole`, split wherever a row's begins or ends.
    fn split(&self, whole: Vec<(i128, i128)>, rows: &[Row]) -> Vec<Ctor> {
        let mut starts: Vec<i128> = Vec::new();
        for row in rows {
            let Cell::Pat(pat) = row[0] else { continue };
            match self.body[pat].kind {
                PatKind::Value(value) => starts.extend([value, value + 1]),
                PatKind::Range(low, high) => starts.extend([low, high.saturating_add(1)]),
                _ => {}
            }
        }
        starts.sort_unstable();
        starts.dedup();
        let mut out = Vec::new();
        for (least, most) in whole {
            let mut low = least;
            for &start in &starts {
                if (start > low) && (start <= most) {
                    out.push(Ctor::Values(low, start - 1));
                    low = start;
                }
            }
            out.push(Ctor::Values(low, most));
        }
        out
    }

    /// The types of what `ctor` holds.
    fn parts_of(&mut self, ty: TyId, ctor: Ctor) -> Vec<TyId> {
        match (ctor, self.db.types.kind(ty)) {
            (Ctor::Values(..) | Ctor::Unlisted, _) => Vec::new(),
            (Ctor::Slice { front, back, .. }, TyKind::Array(elem, _) | TyKind::Slice(elem)) => {
                vec![elem; front + back]
            }
            (Ctor::Struct, _) => match self.parts(ty) {
                Some(parts) => parts.fields.iter().map(|part| part.ty).collect(),
                None => Vec::new(),
            },
            (Ctor::Variant(index), _) => match self.parts(ty) {
                Some(parts) => vec![parts.fields[index as usize].ty],
                None => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// The patterns that `cell` has for the `count` parts of `ctor`. `None`
    /// when it does not match it.
    fn take_apart(&self, cell: Cell, ctor: Ctor, count: usize) -> Option<Row> {
        let Cell::Pat(pat) = cell else { return Some(vec![Cell::Any; count]) };
        match (&self.body[pat].kind, ctor) {
            (PatKind::Value(value), Ctor::Values(low, high)) => ((*value == low) && (low == high)).then(Vec::new),
            (PatKind::Range(from, to), Ctor::Values(low, high)) => ((*from <= low) && (high <= *to)).then(Vec::new),
            (PatKind::Struct(fields), Ctor::Struct) => {
                let mut row = vec![Cell::Any; count];
                for &(index, pat) in fields {
                    row[index as usize] = Cell::Pat(pat);
                }
                Some(row)
            }
            (PatKind::Union { variant, payload }, Ctor::Variant(index)) if *variant == index => {
                Some(vec![payload.map_or(Cell::Any, Cell::Pat)])
            }
            (PatKind::Slice { front, rest, back, .. }, Ctor::Slice { more, .. }) => {
                let listed = front.len() + back.len();
                let fits = match rest {
                    true => listed <= count,
                    false => (listed == count) && !more,
                };
                fits.then(|| {
                    let mut row = vec![Cell::Any; count];
                    for (cell, &pat) in row.iter_mut().zip(front) {
                        *cell = Cell::Pat(pat);
                    }
                    for (cell, &pat) in row.iter_mut().rev().zip(back.iter().rev()) {
                        *cell = Cell::Pat(pat);
                    }
                    row
                })
            }
            _ => None,
        }
    }

    fn show_ctor(&mut self, ty: TyId, ctor: Ctor, parts: &[String]) -> String {
        match ctor {
            Ctor::Unlisted => "_".to_string(),
            Ctor::Variant(index) if self.outcome(ty).is_some_and(|outcome| outcome.success == index) => {
                format!("{}!", parts[0])
            }
            Ctor::Slice { front, more, .. } => {
                let mut parts = parts.to_vec();
                if more {
                    parts.insert(front, "..".to_string());
                }
                format!("[{}]", parts.join(", "))
            }
            Ctor::Variant(index) => {
                let Some(shape) = self.parts(ty) else { return "_".to_string() };
                let part = shape.fields[index as usize];
                let name = self.db.show_field(part.name);
                match parts[0].as_str() {
                    "_" => format!(".{name}"),
                    payload => format!(".{{ {name}: {payload} }}"),
                }
            }
            Ctor::Struct => {
                let Some(shape) = self.parts(ty) else { return "_".to_string() };
                let fields = shape.fields.iter().zip(parts).filter(|(_, part)| *part != "_");
                let mut fields: Vec<String> = fields
                    .map(|(field, part)| match field.name {
                        Field::Named(_) => format!("{}: {part}", self.db.show_field(field.name)),
                        Field::Index(_) => part.clone(),
                    })
                    .collect();
                let is_tuple = shape.fields.iter().any(|field| matches!(field.name, Field::Index(_)));
                if is_tuple {
                    fields = parts.to_vec();
                } else if fields.len() < shape.fields.len() {
                    fields.push("..".to_string());
                }
                format!(".{{ {} }}", fields.join(", "))
            }
            Ctor::Values(low, high) => {
                let one = |value: i128| match self.db.types.kind(self.db.types.base(ty)) {
                    TyKind::Bool => (value != 0).to_string(),
                    TyKind::Char => match u32::try_from(value).ok().and_then(char::from_u32) {
                        Some(value) => format!("{value:?}"),
                        None => value.to_string(),
                    },
                    _ => value.to_string(),
                };
                match low == high {
                    true => one(low),
                    false => format!("{}..={}", one(low), one(high)),
                }
            }
        }
    }
}
