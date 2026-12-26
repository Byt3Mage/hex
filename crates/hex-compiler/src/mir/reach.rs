//! What a program leads to: each instance that runs, starting from the bodies
//! without parameters. Each body that is checked for its arguments (spec 7.2.5) is
//! checked when it is reached, and generic code that never stops needing more
//! instances is an error (spec 12.5.6).

use std::collections::VecDeque;

use hex_syntax::{
    fx::{HashMap, HashSet},
    index::Idx,
    list::List,
    span::Span,
    stack,
};

use super::{
    ConstKind, ConstSlot, Convert, MirErrorKind, Operand, Part, Stmt, Value,
    instance::{Code, Glue, Instance, Intrinsic, Target, known_arg, operand_ty, resolve},
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    diagnostics::Diagnostic,
    last,
    resolve::{DefId, DefKind},
    source::FileId,
    types::{
        items::ParamKind,
        layout::NoLayout,
        traits,
        ty::{Arg, TyId, TyKind},
    },
};

/// How many instances of one declaration may lead to each other.
const LONGEST: usize = 512;

/// How much deeper the arguments may be than those that a chain began with.
const DEEPEST: usize = 64;

type Place = (FileId, Span);

/// The first way in which something was reached.
struct Step {
    code: Code,
    /// The step whose instance uses it.
    from: Option<usize>,
    /// How many steps lead here.
    count: usize,
    /// Where code without parameters began the way.
    start: Option<Place>,
}

/// What was reached so far.
#[derive(Default)]
pub(crate) struct Reached {
    steps: Vec<Step>,
    seen: HashSet<Code>,
    /// Where chains began that have no end.
    endless: HashSet<Place>,
    depths: HashMap<TyId, usize>,
    /// What is used and has no code, which an error is the reason for.
    without_code: Vec<Code>,
    /// How many of `steps` the last check has seen (`Db::assert_right`).
    asserted: usize,
}

impl Reached {
    /// Something that is used and has no code, for a program without an error.
    pub(crate) fn without_code(&self) -> Option<Code> {
        self.without_code.first().copied()
    }
}

impl Db {
    /// Looks at everything that the declarations `defs` lead to. The errors are kept
    /// (`Db::late`).
    pub(crate) fn reach(&mut self, defs: &[DefId]) {
        let mut reached = std::mem::take(&mut self.reached);
        let mut waiting = VecDeque::new();
        for &def in defs {
            if self.member_args(def).is_empty() && self.mir(def).body.is_some() {
                let of = FnRef { def, args: List::EMPTY };
                reached.add(self, Code::Fn(of), None, None, &mut waiting);
            }
        }
        while let Some(index) = waiting.pop_front() {
            let Step { code, start, .. } = reached.steps[index];
            let Some(instance) = self.instance(code) else {
                // The value of a constant may be known without any.
                let of = self.def_of(code).map(|def| self.def(def).kind);
                if (of != Some(DefKind::Const)) || self.value_of(code).is_none() {
                    reached.without_code.push(code);
                }
                continue;
            };
            // The compiler's own functions have no place, and are used in one.
            let around = self.used(code);
            let is_plain = self.def_of(code).is_some() && start.is_none();
            self.check_instance(&instance);
            for (next, span) in uses(self, &instance) {
                let place = match self.def_of(code) {
                    Some(def) => Some((self.def(def).file, span)),
                    None => around,
                };
                if let Some(place) = place {
                    self.use_at(next, place);
                }
                let start = if is_plain { place } else { start };
                reached.add(self, next, Some(index), start, &mut waiting);
            }
        }
        self.reached = reached;
    }
}

impl Db {
    /// Panics where the last check finds something in the code of a program without errors
    /// (`last`), so that a build of the compiler with debug assertions tells of it as soon
    /// as a program is checked.
    pub(crate) fn assert_right(&mut self) {
        for index in self.reached.asserted..self.reached.steps.len() {
            let code = self.reached.steps[index].code;
            let Some(instance) = self.instance(code) else { continue };
            let found = last::check(self, &instance);
            let what: Vec<&str> = found.iter().map(|own| own.what.as_str()).collect();
            let text = || self.show_mir(instance.body(), &instance.tables);
            assert!(
                what.is_empty(),
                "{}: {}\n{}",
                self.show_code(code),
                what.join("\n"),
                text()
            );
        }
        self.reached.asserted = self.reached.steps.len();
    }

    /// Reports each type in `instance` that is too large (spec 12.5.7), and each call that
    /// nothing runs for.
    fn check_instance(&mut self, instance: &Instance) {
        let code = instance.code;
        let (body, tables) = (instance.body(), &instance.tables);
        // Next to none has anything wrong, so its code is gone through only then.
        let is_large = |db: &mut Db, ty: TyId| matches!(db.layout(ty), Err(NoLayout::TooLarge(_)));
        let mut is_wrong = tables.tys.iter().any(|&ty| is_large(self, ty));
        for &target in instance.targets() {
            is_wrong |= match target {
                Target::Intrinsic(Intrinsic::SizeOf | Intrinsic::AlignOf, of) => {
                    let ty = self.types.list(of.args).first().copied();
                    matches!(ty, Some(Arg::Ty(ty)) if is_large(self, ty))
                }
                Target::Unknown(_) => true,
                _ => false,
            };
        }
        if !is_wrong {
            return;
        }
        let mut found: Vec<(Span, MirErrorKind)> = Vec::new();
        let mut is_new: HashSet<TyId> = HashSet::default();
        let mut check = |db: &mut Db, ty: TyId, span: Span, found: &mut Vec<(Span, MirErrorKind)>| {
            if is_new.insert(ty)
                && let Err(NoLayout::TooLarge(ty)) = db.layout(ty)
            {
                found.push((span, MirErrorKind::TooLarge { ty: db.show(ty) }));
            }
        };
        for local in &body.locals {
            check(self, tables[local.ty], local.span, &mut found);
        }
        for (&stmt, &span) in body.stmts.iter().zip(&body.spans) {
            let Stmt::Call { callee, .. } = stmt else { continue };
            match instance.target(callee) {
                Target::Intrinsic(Intrinsic::SizeOf | Intrinsic::AlignOf, of) => {
                    if let Some(&Arg::Ty(ty)) = self.types.list(of.args).first() {
                        check(self, ty, span, &mut found);
                    }
                }
                Target::Unknown(def) => {
                    let what = format!("`{}`", self.path(def));
                    found.push((span, MirErrorKind::NoCode { what }));
                }
                _ => {}
            }
        }
        let (own, around) = (self.def_of(code), self.used(code));
        let is_generic = self.function_of(code).is_some_and(|of| !of.args.is_empty());
        for (span, kind) in found {
            // The compiler's own functions have no place, and are used in one.
            let place = match own {
                Some(def) => Some((self.def(def).file, span)),
                None => around,
            };
            let (file, span) = place.expect("the compiler's own code is for what uses it");
            let error = Diagnostic::mir(file, span, kind);
            // The code may have run already, and told of the same.
            if self.is_late_at(file, span) {
                continue;
            }
            self.late(error);
            if let Some((file, span)) = around.filter(|_| is_generic) {
                let what = format!("this is for {}, which is used here", self.show_code(code));
                self.note(file, span, what);
            }
        }
    }
}

impl Reached {
    fn add(
        &mut self,
        db: &mut Db,
        code: Code,
        from: Option<usize>,
        start: Option<Place>,
        waiting: &mut VecDeque<usize>,
    ) {
        if !self.seen.insert(code) || start.is_some_and(|start| self.endless.contains(&start)) {
            return;
        }
        let count = from.map_or(0, |from| self.steps[from].count + 1);
        self.steps.push(Step { code, from, count, start });
        let index = self.steps.len() - 1;
        if let Some(place) = start.filter(|_| self.is_endless(db, index)) {
            self.endless.insert(place);
            let what = db.show_code(self.first(index));
            let kind = MirErrorKind::Endless { what, longest: LONGEST, deepest: DEEPEST };
            db.late(Diagnostic::mir(place.0, place.1, kind));
            return;
        }
        waiting.push_back(index);
    }

    /// What code without parameters used at the start of the way to `index`.
    fn first(&self, index: usize) -> Code {
        let mut step = &self.steps[index];
        while let Some(from) = step.from.filter(|&from| self.steps[from].start.is_some()) {
            step = &self.steps[from];
        }
        step.code
    }

    fn is_endless(&mut self, db: &Db, index: usize) -> bool {
        // Few steps go neither deep nor far.
        let Step { code, count, .. } = self.steps[index];
        if count < 8 {
            return false;
        }
        let (first, own) = (self.first(index), self.depth(db, code));
        if own > (self.depth(db, first) + DEEPEST) {
            return true;
        }
        if count < LONGEST {
            return false;
        }
        let Some(def) = db.def_of(code) else { return false };
        let mut same = 0;
        let mut next = Some(index);
        while let Some(index) = next {
            same += usize::from(db.def_of(self.steps[index].code) == Some(def));
            next = self.steps[index].from;
        }
        same > LONGEST
    }

    /// How deep the arguments of `code` are.
    fn depth(&mut self, db: &Db, code: Code) -> usize {
        let args = match code {
            Code::Fn(of) | Code::Computed { of, .. } | Code::Glue(Glue::Method(of)) => of.args,
            Code::Closure { args, .. } => args,
            Code::Glue(
                Glue::Drop(ty)
                | Glue::Compare { ty, .. }
                | Glue::Call { ty, .. }
                | Glue::Function(ty)
                | Glue::Tag(ty)
                | Glue::TagName(ty)
                | Glue::Destruct(ty),
            ) => return self.depth_of(db, ty),
        };
        let args = db.types.list(args).iter();
        args.map(|&arg| if let Arg::Ty(ty) = arg { self.depth_of(db, ty) } else { 0 })
            .max()
            .unwrap_or(0)
    }

    fn depth_of(&mut self, db: &Db, ty: TyId) -> usize {
        if let Some(&known) = self.depths.get(&ty) {
            return known;
        }
        let mut parts = Vec::new();
        db.types.each_part(db.types.kind(ty), &mut |part| {
            if let Arg::Ty(part) = part {
                parts.push(part);
            }
        });
        let deepest = stack::deep(|| parts.into_iter().map(|part| self.depth_of(db, part)).max());
        let depth = deepest.map_or(0, |deepest| deepest + 1);
        self.depths.insert(ty, depth);
        depth
    }
}

/// What `instance` runs or refers to, with where it does. A static is none of it.
pub(crate) fn uses(db: &mut Db, instance: &Instance) -> Vec<(Code, Span)> {
    let body = instance.body();
    let tables = &instance.tables;
    let mut found = Vec::new();
    let mut constants: Vec<Option<Span>> = vec![None; tables.consts.len()];
    let mut converted: Vec<(TyId, TyId, Span)> = Vec::new();
    for (&stmt, &span) in body.stmts.iter().zip(&body.spans) {
        let mut read = |operand: Operand| {
            if let Operand::Const(slot) = operand {
                constants[Idx::index(slot)].get_or_insert(span);
            }
        };
        match stmt {
            Stmt::Call { callee, args, .. } => {
                if let Target::Code(code) = instance.target(callee) {
                    found.push((code, span));
                }
                body[args].iter().for_each(|&arg| read(arg));
            }
            Stmt::Drop(parts) => {
                for &part in &body[parts] {
                    let (Part::Value(place) | Part::Block(place)) = part;
                    let ty = tables[body[place].ty];
                    if db.drops(ty) {
                        found.push((Code::Glue(Glue::Drop(ty)), span));
                    }
                }
            }
            Stmt::Set { to, value } => match value {
                Value::Use(a) | Value::Unary(_, a) => read(a),
                Value::Convert(how, a) => {
                    read(a);
                    if how == Convert::Object {
                        let from = operand_ty(body, tables, a);
                        converted.push((from, tables[body[to].ty], span));
                    }
                }
                Value::Binary(_, a, b) => {
                    read(a);
                    read(b);
                }
                Value::Build(parts) => body[parts].iter().for_each(|&part| read(part)),
                Value::Variant { payload, .. } => read(payload),
                Value::Repeat { value, .. } => read(value),
                _ => {}
            },
            _ => {}
        }
    }
    for (index, own) in tables.consts.iter().enumerate() {
        let slot: ConstSlot = Idx::from_index(index);
        // One that only ends a block has the place of its body's end.
        let span = constants[Idx::index(slot)].or_else(|| body.spans.last().copied());
        let span = span.unwrap_or_default();
        match own.kind {
            ConstKind::Item { of, .. } | ConstKind::Fn(of) => {
                if let Target::Code(code) = resolve(db, of) {
                    found.push((code, span));
                }
            }
            ConstKind::Computed { index, .. } => {
                if let Some(of) = db.function_of(instance.code) {
                    found.push((Code::Computed { of, index }, span));
                }
            }
            ConstKind::Closure(ty) => found.push((Code::Glue(Glue::Function(ty)), span)),
            _ => {}
        }
    }
    for (from, to, span) in converted {
        for code in methods(db, from, to) {
            found.push((code, span));
        }
    }
    found
}

/// What the vtable has when a `from` becomes a `to`, a pointer to an `any(...)`.
fn methods(db: &mut Db, from: TyId, to: TyId) -> Vec<Code> {
    let pointee = |db: &Db, ty: TyId| match db.types.kind(ty) {
        TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => to,
        _ => ty,
    };
    let (from, to) = (pointee(db, from), pointee(db, to));
    let mut found = Vec::new();
    if db.drops(from) {
        found.push(Code::Glue(Glue::Drop(from)));
    }
    let TyKind::Any { traits, .. } = db.types.kind(to) else { return found };
    for each in traits::elaborate(db, None, traits, from) {
        for def in db.members(each.def) {
            if db.def(def).kind != DefKind::Fn {
                continue;
            }
            let mut args = vec![Arg::Ty(from)];
            args.extend_from_slice(db.types.list(each.args));
            // Its own parameters are origins alone.
            for shape in db.param_shapes(def).iter() {
                if let ParamKind::Origin { .. } = shape {
                    args.push(Arg::Origin(db.types.erased));
                }
            }
            for arg in &mut args {
                *arg = known_arg(db, *arg);
            }
            let args = db.types.list_of(&args);
            let of = FnRef { def, args };
            if traits::in_vtable(db, of)
                && let Target::Code(code) = resolve(db, of)
            {
                found.push(code);
            }
        }
    }
    found
}
