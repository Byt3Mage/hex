//! Whether each borrow is respected for as long as something may use it (spec
//! 10.11).
//!
//! - `regions`: the variables that stand for origins, and types with them.
//! - `build`: what each statement does to those, and the loans it makes.
//! - `flow`: where each loan goes, and so at which points it is live.
//!
//! Each access of a place is then looked at beside the loans that are live
//! there. A loan is live at a point when some region that may still be used has
//! it, so one on a branch that uses it no more is over there.
//!
//! What flows between two origins of the signature must be stated by it, since
//! the caller sees nothing else. A closure has no signature that is written, so
//! what its body needs of its origins is kept (`Needs`), and is checked where the
//! closure is made and called.

mod build;
mod flow;
mod plain;
mod regions;
#[cfg(test)]
mod tests;

use std::rc::Rc;

use hex_syntax::{fx::HashMap, index::Idx, span::Span};

use self::{
    build::{Builder, Loan, Rule, Way},
    flow::{Point, Reach},
    regions::{Kind, Outer, Region, Regions, STATIC},
};
use super::{
    AsmBind, Body, Exit, LocalId, Lowered, MirErrorKind, Operand, Owner, Part, PlaceId, Step, Stmt, Value,
    errors::Accessed, names,
};
use crate::{
    bodies::tree::Body as Tree,
    db::Db,
    diagnostics::Diagnostic,
    resolve::{DefId, DefKind},
    source::FileId,
    types::{
        items::{ConstKind, Notes, Written},
        subst::Subst,
        traits,
        ty::{Arg, ClosureId, OriginPart, TyId, TyKind},
    },
};

/// What the body of a closure needs of its origins: that every loan in the first
/// of each pair is in the second.
#[derive(Debug, Default)]
pub struct Needs {
    pairs: Vec<(Outer, Outer)>,
}

impl Needs {
    /// `outer`, which the closure `id` needs, in a body that the closure is not of.
    fn seen_outside(&self, id: ClosureId, outer: Outer) -> Outer {
        if !matches!(outer, Outer::Part(_) | Outer::Hidden(_)) {
            return outer;
        }
        let mut all = self.pairs.iter().flat_map(|&(a, b)| [a, b]);
        let first = all.position(|other| other == outer).unwrap_or(0);
        Outer::Foreign(id, first as u32)
    }
}

impl Db {
    /// What the closure `id` needs, once the body that it is in is checked.
    fn needs_of(&mut self, id: ClosureId) -> Option<Rc<Needs>> {
        let def = self.closures[id.0 as usize].def;
        if !self.mirs.running(def) {
            self.mir(def);
        }
        self.closure_needs.get(&id).cloned()
    }
}

/// Checks each body of `def`.
pub fn check(db: &mut Db, def: DefId, lowered: &mut Lowered) {
    let tree = db.body(def);
    let file = db.def(def).file;
    let Lowered { body, closures, computed, diagnostics } = lowered;
    let mut needs = HashMap::default();
    // A closure is checked before every body that has it.
    let mut left: Vec<(ClosureId, &Body)> = Vec::with_capacity(closures.len());
    for body in closures.iter() {
        if let Owner::Closure(id) = body.owner {
            left.push((id, body));
        }
    }
    while let Some((id, body)) = left.pop() {
        let has = closures_of(db, body);
        match left.iter().position(|(other, _)| (*other != id) && has.contains(other)) {
            Some(index) => {
                let first = left.remove(index);
                left.push((id, body));
                left.push(first);
            }
            None => {
                let found = Checker::check(db, &tree, def, file, body, &needs, diagnostics);
                let found = Rc::new(found);
                db.closure_needs.insert(id, found.clone());
                needs.insert(id, found);
            }
        }
    }
    for body in body.iter().chain(&*computed) {
        Checker::check(db, &tree, def, file, body, &needs, diagnostics);
    }
}

/// Checks what `def`, which is no function, says of types: that the arguments it
/// gives them have what they ask for, and that a type has what its impl of a
/// trait promises (spec 10.9.6, 10.9.7).
pub fn check_declaration(db: &mut Db, def: DefId, errors: &mut Vec<Diagnostic>) {
    let rules = rules(db, def);
    let file = db.def(def).file;
    let tree = crate::bodies::empty(db, def);
    let void = db.types.intern(TyKind::Void);
    for (span, rule) in rules {
        let mut body = crate::mir::build::Builder::new(Owner::Def(def), 0);
        body.temp(void, span);
        body.exit(Exit::Return, span);
        let body = body.finish();
        let needs = HashMap::default();
        let mut builder = Builder::new(Regions::new(db, Some(def)), &body, &tree, &needs);
        builder.declare(def, rule);
        let mut checker = Checker {
            builder,
            tree: &tree,
            file,
            errors,
            needs: Needs::default(),
        };
        checker.origins();
    }
}

fn rules(db: &mut Db, def: DefId) -> Vec<(Span, Rule)> {
    let mut rules = Vec::new();
    let written = |notes: &Notes, rules: &mut Vec<(Span, Rule)>| {
        for &(span, written) in &notes.written {
            if let Written::Args { def, args } = written {
                rules.push((span, Rule::Args { def, args }));
            }
        }
    };
    match db.def(def).kind {
        DefKind::Struct | DefKind::Union => written(&db.fields(def).notes, &mut rules),
        DefKind::Impl => {
            let header = db.impl_header(def);
            let (self_ty, span) = (header.self_ty, db.def_span(def));
            let Some(trait_ref) = header.trait_ref else { return rules };
            rules.push((span, Rule::Trait { self_ty, trait_ref }));
            // What the impl leaves out is the trait's own.
            for item in db.members(trait_ref.def) {
                let name = db.def(item).name.map(|name| name.name);
                let is_given = name.is_some_and(|name| db.member(def, name, DefKind::Const).is_some());
                if (db.def(item).kind != DefKind::Const) || is_given {
                    continue;
                }
                let subst = Subst::of_trait(trait_ref.def, trait_ref.args, self_ty);
                if let ConstKind::Type { value: Some(value), bounds, .. } = db.const_item(item).kind {
                    let ty = subst.ty(db, Some(def), value);
                    let bounds = subst.bounds(db, Some(def), bounds);
                    rules.push((span, Rule::Value { ty, bounds }));
                }
            }
        }
        DefKind::Const => {
            let ConstKind::Type { value: Some(ty), bounds, .. } = db.const_item(def).kind else { return rules };
            let span = db.def_span(def);
            rules.push((span, Rule::Value { ty, bounds }));
            let Some(parent) = db
                .def(def)
                .parent
                .filter(|&parent| db.def(parent).kind == DefKind::Impl)
            else {
                return rules;
            };
            let header = db.impl_header(parent);
            let (self_ty, trait_ref) = (header.self_ty, header.trait_ref);
            let name = db.def(def).name.map(|name| name.name);
            let wanted = trait_ref
                .zip(name)
                .and_then(|(trait_ref, name)| Some((trait_ref, db.member(trait_ref.def, name, DefKind::Const)?)));
            if let Some((trait_ref, wanted)) = wanted
                && let ConstKind::Type { bounds, .. } = db.const_item(wanted).kind
            {
                let own = db.identity_args(def);
                let subst = Subst::of_trait(trait_ref.def, trait_ref.args, self_ty).and(wanted, own);
                let bounds = subst.bounds(db, Some(def), bounds);
                rules.push((span, Rule::Value { ty, bounds }));
            }
        }
        _ => {}
    }
    rules
}

/// Every closure that `body` makes, or has in the type of something.
fn closures_of(db: &Db, body: &Body) -> Vec<ClosureId> {
    let mut found = body.made.clone();
    let mut left: Vec<TyId> = body.locals.iter().map(|local| body.tables[local.ty]).collect();
    while let Some(ty) = left.pop() {
        if !db.types.has_closures(Arg::Ty(ty)) {
            continue;
        }
        let kind = db.types.kind(ty);
        if let TyKind::Closure { id, .. } = kind
            && !found.contains(&id)
        {
            found.push(id);
            // What it captures is known by its declaration.
            left.extend(db.closures[id.0 as usize].captures.iter().flatten());
        }
        db.types.each_part(kind, &mut |part| {
            if let Arg::Ty(part) = part {
                left.push(part);
            }
        });
    }
    found
}

/// What is done to a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Access {
    Read,
    /// Borrowed, `&mut` or not.
    Borrow(bool),
    Move,
    Write,
    Drop,
    /// Its storage ends.
    End,
}

/// What the points of a body do to places.
#[derive(Default)]
struct Accesses {
    all: Vec<(Access, Way)>,
    /// Where those of each point start, and at last where they end.
    starts: Vec<u32>,
}

impl Accesses {
    fn at(&self, point: Point) -> &[(Access, Way)] {
        let start = self.starts[point as usize] as usize;
        &self.all[start..(self.starts[(point as usize) + 1] as usize)]
    }
}

/// Calls `f` with what `stmt` does to each place, in order.
pub(super) fn places(body: &Body, stmt: Stmt, f: &mut dyn FnMut(Access, PlaceId)) {
    let operand = |operand: Operand, f: &mut dyn FnMut(Access, PlaceId)| match operand {
        Operand::Copy(place) => f(Access::Read, place),
        Operand::Move(place) => f(Access::Move, place),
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
                Value::Borrow { mutable, place, only } => match only.is_empty() {
                    true => f(Access::Borrow(mutable), place),
                    false => body[only].iter().for_each(|&place| f(Access::Borrow(mutable), place)),
                },
                Value::Tag(place) | Value::Len(place) | Value::TypeOf(place) => f(Access::Read, place),
                // It only takes the address.
                Value::Address { .. } => {}
            }
            f(Access::Write, to);
        }
        Stmt::Call { to, args, .. } => {
            body[args].iter().for_each(|&arg| operand(arg, f));
            f(Access::Write, to);
        }
        Stmt::Drop(parts) => {
            for &part in &body[parts] {
                let (Part::Value(place) | Part::Block(place)) = part;
                f(Access::Drop, place);
            }
        }
        Stmt::Use(place) => f(Access::Read, place),
        Stmt::Asm(asm) => {
            for &(_, bind) in &body[asm].binds {
                match bind {
                    AsmBind::In(value) => operand(value, f),
                    AsmBind::Out { place, .. } => f(Access::Write, place),
                }
            }
        }
        Stmt::Bounds(_) | Stmt::End(_) => {}
    }
}

struct Checker<'c, 'b, 'a> {
    builder: Builder<'b, 'a>,
    tree: &'b Tree,
    file: FileId,
    errors: &'c mut Vec<Diagnostic>,
    needs: Needs,
}

impl Checker<'_, '_, '_> {
    fn check(
        db: &mut Db,
        tree: &Tree,
        def: DefId,
        file: FileId,
        body: &Body,
        needs: &HashMap<ClosureId, Rc<Needs>>,
        errors: &mut Vec<Diagnostic>,
    ) -> Needs {
        let builder = Builder::new(Regions::new(db, Some(db.env_of(def))), body, tree, needs);
        let mut checker = Checker {
            builder,
            tree,
            file,
            errors,
            needs: Needs::default(),
        };
        checker.builder.build();
        checker.loans();
        checker.origins();
        checker.needs
    }

    fn error(&mut self, span: Span, kind: MirErrorKind) {
        self.errors.push(Diagnostic::mir(self.file, span, kind));
    }

    fn span(&self, point: Point) -> Span {
        let Builder { body, graph, .. } = &self.builder;
        match graph.stmt(body, point) {
            Some(index) => body.spans[index],
            None => body[graph.blocks[point as usize]].span,
        }
    }

    fn line(&self, point: Point) -> u32 {
        self.builder
            .regions
            .db
            .sources
            .get(self.file)
            .line(self.span(point).start)
    }

    // ---------------------------------------------------------------------
    // Loans

    fn loans(&mut self) {
        if self.builder.loans.is_empty() {
            return;
        }
        let accesses = self.accesses();
        let mut reach = Reach::default();
        let loans = std::mem::take(&mut self.builder.loans);
        for loan in &loans {
            let types = &self.builder.regions.db.types;
            let is_behind = |way: &Way| {
                let mut rest = way.steps.len()..loan.way.steps.len();
                let is_pointer = |ty| matches!(types.kind(ty), TyKind::Ref { .. } | TyKind::Raw { .. });
                // An index may have been another when the loan was made.
                let is_one = |step: &Step| !matches!(step, Step::Index(_) | Step::Range { .. });
                starts_with(&loan.way, way)
                    && way.steps.iter().all(is_one)
                    && rest.any(|index| (loan.way.steps[index] == Step::Deref) && is_pointer(loan.way.tys[index]))
            };
            // Assigning to a reference makes what is behind it another place.
            let is_over = |point: Point| {
                let mut accesses = accesses.at(point).iter();
                accesses.any(|(access, way)| (*access == Access::Write) && is_behind(way))
            };
            self.builder
                .graph
                .follow(&mut reach, &[(loan.region, loan.point)], true, &is_over);
            self.loan(loan, &reach, &accesses);
        }
    }

    /// Reports the first thing that is done to the place of `loan` against it.
    fn loan(&mut self, loan: &Loan, reach: &Reach, accesses: &Accesses) {
        let is_any = |&&(region, _): &&(Region, Point)| self.builder.graph.kinds[region as usize] == Kind::Any;
        if let Some(&(_, point)) = reach.ends.iter().find(is_any) {
            let name = self.name(&loan.way);
            return self.error(self.span(point), MirErrorKind::NotForAnyCall { name });
        }
        for &point in &reach.order {
            for (access, way) in accesses.at(point) {
                // What a statement writes, it writes at its end.
                if (*access == Access::Write) && !reach.points.has(point + 1) {
                    continue;
                }
                if (way.root == loan.way.root) && self.conflict(loan, *access, way) {
                    return self.conflicting(loan, *access, way, point, reach);
                }
            }
        }
    }

    /// What each point does to the locals that are borrowed, but for making a
    /// loan of one, in order.
    fn accesses(&mut self) -> Accesses {
        let body = self.builder.body;
        let mut is_borrowed = vec![false; body.locals.len()];
        for loan in &self.builder.loans {
            is_borrowed[loan.way.root.index()] = true;
        }
        let mut accesses = Accesses::default();
        let mut found: Vec<(Access, PlaceId)> = Vec::new();
        for point in 0..(self.builder.graph.blocks.len() as Point) {
            accesses.starts.push(accesses.all.len() as u32);
            found.clear();
            match self.builder.graph.stmt(body, point) {
                Some(index) if let Stmt::End(root) = body.stmts[index] => {
                    if is_borrowed[root.index()] {
                        let tys = vec![self.builder.local_ty(root)];
                        accesses.all.push((Access::End, Way { root, steps: Vec::new(), tys }));
                    }
                }
                Some(index) => places(body, body.stmts[index], &mut |access, place| {
                    found.push((access, place))
                }),
                None => {
                    if let Exit::Switch { on, .. } = body[self.builder.graph.blocks[point as usize]].exit
                        && let Some(place) = on.place()
                    {
                        found.push((Access::Read, place));
                    }
                }
            }
            for &(access, place) in &found {
                let mut here = body[place];
                while let Some(parent) = here.parent {
                    let indexes = match here.step {
                        Step::Index(index) => [Some(index), None],
                        Step::Range { start, end } => [Some(start), Some(end)],
                        _ => [None, None],
                    };
                    for root in indexes.into_iter().flatten().filter(|index| is_borrowed[index.index()]) {
                        let tys = vec![self.builder.local_ty(root)];
                        accesses.all.push((Access::Read, Way { root, steps: Vec::new(), tys }));
                    }
                    here = body[parent];
                }
                let is_borrowed = names::root(body, place).is_some_and(|root| is_borrowed[root.index()]);
                if is_borrowed && let Some(way) = self.builder.way(place) {
                    accesses.all.push((access, way));
                }
            }
        }
        accesses.starts.push(accesses.all.len() as u32);
        accesses
    }

    /// Whether doing `access` to `way` breaks `loan` (spec 10.11.5, 10.11.6).
    fn conflict(&mut self, loan: &Loan, access: Access, way: &Way) -> bool {
        if !loan.mutable && matches!(access, Access::Read | Access::Borrow(false)) {
            return false;
        }
        let shared = loan.way.steps.iter().zip(&way.steps);
        for (index, (&own, &other)) in shared.enumerate() {
            let of = loan.way.tys[index];
            let len = self.builder.regions.db.types.array_len(of);
            if (own != other) && self.is_apart(of, own, other, len) {
                return false;
            }
        }
        if way.steps.len() >= loan.way.steps.len() {
            return true;
        }
        // The loan is of a part of what is accessed, or of what it points at.
        for index in way.steps.len()..loan.way.steps.len() {
            let ty = loan.way.tys[index];
            if (access == Access::Drop) && traits::has_drop(self.builder.regions.db, ty) {
                return true;
            }
            if loan.way.steps[index] == Step::Deref {
                match (self.builder.regions.db.types.kind(ty), access) {
                    (TyKind::Own(_), _) => {}
                    (_, Access::Write | Access::End | Access::Drop) => return false,
                    _ => {}
                }
            }
        }
        true
    }

    /// Whether two parts of a place of the type `of` have nothing in common.
    fn is_apart(&mut self, of: crate::types::ty::TyId, a: Step, b: Step, len: Option<u32>) -> bool {
        match (a, b) {
            (Step::Field(_), Step::Field(_)) => match self.builder.regions.db.types.kind(of) {
                TyKind::Named { def, .. } => !self.builder.regions.db.fields(def).raw,
                _ => true,
            },
            (Step::FromStart(a), Step::FromStart(b)) => a != b,
            (Step::FromEnd { back: a, .. }, Step::FromEnd { back: b, .. }) => a != b,
            (Step::FromStart(front), Step::FromEnd { back, least })
            | (Step::FromEnd { back, least }, Step::FromStart(front)) => match len {
                Some(len) => (front + back) != len,
                None => (front + back) < least,
            },
            (Step::FromStart(index), Step::Middle { front, back })
            | (Step::Middle { front, back }, Step::FromStart(index)) => {
                (index < front) || len.is_some_and(|len| (index + back) >= len)
            }
            (Step::FromEnd { back: index, .. }, Step::Middle { front, back })
            | (Step::Middle { front, back }, Step::FromEnd { back: index, .. }) => {
                (index <= back) || len.is_some_and(|len| (front + index) > len)
            }
            _ => false,
        }
    }

    // ---------------------------------------------------------------------
    // Origins of the signature

    /// What each outer region holds goes only where the signature says that it
    /// may.
    fn origins(&mut self) {
        let mut from: HashMap<Region, Vec<(Region, Point)>> = HashMap::default();
        let graph = &self.builder.graph;
        for point in 0..(graph.blocks.len() as Point) {
            for &(a, _) in graph.constraints_at(point) {
                if (a != STATIC) && !matches!(graph.kinds[a as usize], Kind::Local(_) | Kind::Temp) {
                    from.entry(a).or_default().push((a, point));
                }
            }
        }
        let mut from: Vec<_> = from.into_iter().collect();
        from.sort_unstable();
        let mut reach = Reach::default();
        for (inner, mut points) in from {
            points.dedup();
            let is_any = self.builder.graph.kinds[inner as usize] == Kind::Any;
            let first = points[0].1;
            self.builder.graph.follow(&mut reach, &points, false, &|_| false);
            if is_any && reach.is_kept() {
                self.error(self.span(first), MirErrorKind::KeptFromCall);
                continue;
            }
            for &(outer, point) in &reach.ends {
                self.origin(inner, outer, point);
            }
        }
    }

    /// `outer` has what `inner` holds from `point` on.
    fn origin(&mut self, inner: Region, outer: Region, point: Point) {
        if (inner == outer) || self.builder.regions.is_known(inner, outer) {
            return;
        }
        let kinds = &self.builder.graph.kinds;
        let (from, to) = match (kinds[inner as usize], kinds[outer as usize]) {
            (Kind::Outer(from), Kind::Outer(to)) => (from, to),
            (Kind::Any, _) => return self.error(self.span(point), MirErrorKind::KeptFromCall),
            (Kind::Outer(from), _) => {
                let name = self.origin_name(from);
                return self.error(self.span(point), MirErrorKind::NotForAnyCall { name });
            }
            _ => return,
        };
        if matches!(self.builder.body.owner, Owner::Closure(_)) {
            let mut all = vec![to];
            if let Outer::Either(parts) = to {
                all.clear();
                let kinds = &self.builder.graph.kinds;
                self.builder
                    .regions
                    .each(parts, &mut |part| match kinds[part as usize] {
                        Kind::Outer(part) => all.push(part),
                        _ => unreachable!("the parts are outer regions"),
                    });
            }
            for to in all {
                if !self.needs.pairs.contains(&(from, to)) {
                    self.needs.pairs.push((from, to));
                }
            }
            return;
        }
        let inner = self.origin_name(from);
        let is_hidden = |outer: Outer| matches!(outer, Outer::Part(OriginPart::Hidden(_)));
        let kind = match to {
            _ if is_hidden(from) || is_hidden(to) => MirErrorKind::HiddenOutlived {
                to: match to {
                    Outer::Static => "what must last for the whole program".to_string(),
                    to if is_hidden(to) => "where such a borrow is expected".to_string(),
                    to => format!("`{}`", self.origin_name(to)),
                },
            },
            Outer::Static => MirErrorKind::NotStatic { inner },
            _ => MirErrorKind::NotOutlived { inner, outer: self.origin_name(to) },
        };
        let span = self.span(point);
        let is_same = |error: &Diagnostic| {
            (error.span == span) && (error.kind == crate::diagnostics::DiagnosticKind::Mir(kind.clone()))
        };
        if !self.errors.iter().any(is_same) {
            self.error(span, kind);
        }
    }

    /// An origin as the source can name it.
    fn origin_name(&mut self, outer: Outer) -> String {
        let regions = &self.builder.regions;
        match outer {
            Outer::Static => "'static".to_string(),
            Outer::Part(OriginPart::Generic(param)) => regions.db.param_name(param),
            Outer::Part(OriginPart::Fresh { param, .. }) if param != OriginPart::HEADER => self.param_name(param),
            Outer::Part(OriginPart::Place { param, path, .. }) => {
                let mut name = self.param_name(param);
                let regions = &self.builder.regions;
                for &field in regions.db.types.list(path) {
                    name = format!("{name}.{}", regions.db.show_field(field));
                }
                name
            }
            Outer::Part(OriginPart::Hidden(_)) => "a type argument".to_string(),
            Outer::Part(_) => "what `Self` borrows".to_string(),
            Outer::Hidden(ty) => regions.db.show(ty),
            Outer::Own(_) | Outer::Closure | Outer::Foreign(..) => "the closure".to_string(),
            Outer::Either(parts) => {
                let mut regions = Vec::with_capacity(parts.len());
                self.builder.regions.each(parts, &mut |part| regions.push(part));
                let mut names: Vec<String> = Vec::with_capacity(regions.len());
                for region in regions {
                    let Kind::Outer(part) = self.builder.graph.kinds[region as usize] else {
                        unreachable!("the parts are outer regions");
                    };
                    let name = self.origin_name(part);
                    if !names.contains(&name) {
                        names.push(name);
                    }
                }
                names.join(" or ")
            }
        }
    }

    fn param_name(&self, param: u32) -> String {
        let local = LocalId::from_index((param as usize) + 1);
        let name = self.builder.body.locals.get(local.index()).and_then(|local| local.name);
        name.map_or("a parameter".to_string(), |name| {
            format!("'{}", self.builder.regions.db.text(name))
        })
    }

    // ---------------------------------------------------------------------
    // Messages

    fn conflicting(&mut self, loan: &Loan, access: Access, way: &Way, point: Point, reach: &Reach) {
        let name = self.name(&loan.way);
        let line = self.line(loan.point);
        let used = self.used_after(loan, point, reach);
        let is_outer =
            |&&(region, _): &&(Region, Point)| matches!(self.builder.graph.kinds[region as usize], Kind::Outer(_));
        let access = match (access, stmt_at(&self.builder, point + 1)) {
            (Access::Drop, Some(Stmt::End(local))) if (local == way.root) && way.steps.is_empty() => Access::End,
            _ => access,
        };
        let leaves = reach.ends.iter().any(|end| is_outer(&end));
        if matches!(access, Access::End | Access::Drop) && self.place_name(&loan.way).is_none() {
            return self.error(self.span(loan.point), MirErrorKind::TempEnds);
        }
        if (access == Access::End) || (leaves && (access == Access::Drop)) {
            let kind = match (leaves, used) {
                (false, Some(used)) => MirErrorKind::EndsBorrowed {
                    name,
                    ends: self.line(point),
                    used: self.line(used),
                },
                _ => MirErrorKind::Leaves { name },
            };
            return self.error(self.span(loan.point), kind);
        }
        let kind = match access {
            Access::Read => Accessed::Read,
            Access::Borrow(false) => Accessed::Borrowed,
            Access::Borrow(true) => Accessed::BorrowedMut,
            Access::Move => Accessed::Moved,
            Access::Write => Accessed::Assigned,
            Access::Drop | Access::End => Accessed::Dropped,
        };
        let what = self.name(way);
        let used = used.map(|used| self.line(used));
        let mutable = loan.mutable;
        self.error(
            self.span(point),
            MirErrorKind::Borrowed { what, access: kind, name, mutable, line, used },
        );
    }

    /// The first point after `point` where something with the loan is used.
    fn used_after(&self, loan: &Loan, point: Point, reach: &Reach) -> Option<Point> {
        let Builder { graph, .. } = &self.builder;
        let has = |at: Point| reach.points.has(at);
        let mut left = std::collections::VecDeque::from([point]);
        let mut seen = vec![point];
        while let Some(at) = left.pop_front() {
            let mut after = Vec::new();
            let block = graph.blocks[at as usize];
            match at == graph.exit_of(block) {
                true => after.extend(graph.after[block.index()].iter().copied()),
                false => after.push(at + 1),
            }
            after.retain(|&next| has(next) && !seen.contains(&next));
            if after.is_empty() && (at != point) && (at != loan.point) {
                return Some(at);
            }
            seen.extend(&after);
            left.extend(after);
        }
        None
    }

    fn name(&self, way: &Way) -> String {
        self.place_name(way).unwrap_or_else(|| "this value".to_string())
    }

    fn place_name(&self, way: &Way) -> Option<String> {
        let Builder { regions, body, .. } = &self.builder;
        names::of_steps(regions.db, self.tree, body, way.root, &way.steps, &way.tys)
    }
}

/// The statement at `point`, when it is not an exit.
fn stmt_at(builder: &Builder, point: Point) -> Option<Stmt> {
    let index = ((point as usize) < builder.graph.blocks.len()).then(|| builder.graph.stmt(builder.body, point));
    index.flatten().map(|index| builder.body.stmts[index])
}

/// Whether `way` is in `whole`, or is it.
fn starts_with(way: &Way, whole: &Way) -> bool {
    (way.root == whole.root) && way.steps.starts_with(&whole.steps)
}
