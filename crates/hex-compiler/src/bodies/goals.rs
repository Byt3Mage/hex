//! What an unknown type must implement, and the associated types that depend
//! on one. Each is a goal, tried again when more is known, until nothing more
//! can be found (`Checker::select`).
//!
//! When types alone do not tell which impl is meant, but only one can fit, it
//! is that one: `v * x`, with one impl of `Mul` for the type of `v`, tells the
//! type of `x`.

use hex_syntax::{fx::HashMap, list::List, span::Span};

use super::{BodyErrorKind, Checker, FixedValue, tree::AskedTrait};
use crate::{
    diagnostics::Reported,
    resolve::{DefId, DefKind},
    types::{
        Site, impls,
        items::{Fact, ParamKind},
        subst::Subst,
        traits::{self, Answer},
        ty::{Arg, Bounds, Fold, Origin, TraitRef, TyId, TyKind, Types, ValueId, fold_kind},
        value::{Atom, Call, Place, Value},
    },
};

pub struct Goal {
    pub kind: GoalKind,
    pub span: Span,
    /// What it is for, when the error is not the usual one.
    pub cause: Option<Cause>,
    /// How many goals led to this one.
    depth: u32,
    /// What the goal was when it was last tried, to try it again only when
    /// that has changed.
    tried: Option<(TyId, List<Arg>)>,
    /// Whether it was found to wait for its type.
    waited: bool,
}

/// What a goal is for, which tells the error when it does not hold.
pub enum Cause {
    /// This error.
    Error(BodyErrorKind),
    /// The value of `[value ** N]` is copied.
    Repeated,
}

#[derive(Clone, Copy)]
pub enum GoalKind {
    /// `ty` implements the trait `def` with these arguments.
    Trait { ty: TyId, def: DefId, args: List<Arg> },
    /// `to` is the associated type `item` of `of`.
    Project {
        of: TyId,
        trait_args: List<Arg>,
        item: DefId,
        args: List<Arg>,
        to: TyId,
    },
    /// The two are equal.
    Values(ValueId, ValueId),
    /// `to` is what the call gives, a type or a value.
    Call { call: Call, to: Arg },
}

/// A goal that leads to ever more is given up at this depth.
const DEEPEST: u32 = 128;

enum Step {
    Done,
    Waiting,
    /// It holds unless a closure's captures tell otherwise, once they are known.
    Guessed,
}

impl Goal {
    pub fn new(kind: GoalKind, span: Span) -> Goal {
        Goal {
            kind,
            span,
            cause: None,
            depth: 0,
            tried: None,
            waited: false,
        }
    }

    /// Whether it was never tried.
    pub fn is_new(&self) -> bool {
        self.tried.is_none() && !self.waited && !matches!(self.kind, GoalKind::Values(..) | GoalKind::Call { .. })
    }
}

impl Checker<'_> {
    /// Tries every goal until none can be decided any more.
    pub fn select(&mut self) {
        let mut waiting: Vec<Goal> = Vec::new();
        loop {
            self.wake();
            let mut progress = false;
            for mut goal in std::mem::take(&mut self.goals) {
                let depth = std::mem::replace(&mut self.depth, goal.depth + 1);
                let step = self.step(&mut goal);
                self.depth = depth;
                match step {
                    Step::Done => progress = true,
                    Step::Waiting => match self.waits_for(&goal) {
                        Some(var) => self.parked.entry(var).or_default().push(goal),
                        None => waiting.push(goal),
                    },
                    // What a probe finds is forgotten again.
                    Step::Guessed if self.probing => waiting.push(goal),
                    Step::Guessed => self.guessed.push(goal),
                }
            }
            // What was found may decide a goal that waited, and the new ones
            // come after it.
            waiting.append(&mut self.goals);
            std::mem::swap(&mut waiting, &mut self.goals);
            if !progress && !self.wake() {
                return;
            }
        }
    }

    /// The unknown that `goal` says something of, when it is one, which is all
    /// it can wait for.
    fn waits_for(&self, goal: &Goal) -> Option<u32> {
        let (GoalKind::Trait { ty, .. } | GoalKind::Project { of: ty, .. }) = goal.kind else {
            return None;
        };
        match self.kind(ty) {
            // What a probe finds is forgotten again.
            TyKind::Var { id, .. } if !self.probing => Some(id),
            _ => None,
        }
    }

    /// Puts back the goals whose unknown is found since the last time. Gives
    /// whether there are any.
    fn wake(&mut self) -> bool {
        if self.probing {
            return false;
        }
        let before = self.goals.len();
        for var in self.table.found_since(self.woken) {
            self.goals.extend(self.parked.remove(&var).into_iter().flatten());
        }
        self.woken = self.table.found();
        self.goals.len() > before
    }

    /// The goals that nothing has decided, which are no longer waited for.
    pub fn take_goals(&mut self) -> Vec<Goal> {
        let mut goals = std::mem::take(&mut self.goals);
        goals.extend(std::mem::take(&mut self.parked).into_values().flatten());
        goals
    }

    /// Tries the goals added last, for a `probe` that ends right after, which
    /// must leave those before it as they are.
    pub fn select_last(&mut self) {
        let count = self.goals.len() - 1;
        let last = self.goals.split_off(count);
        let before = std::mem::replace(&mut self.goals, last);
        self.select();
        self.goals = before;
    }

    /// Tries every goal again, now that the captures of the closures are known.
    pub fn select_again(&mut self) {
        self.goals.append(&mut self.guessed);
        for goal in &mut self.goals {
            goal.tried = None;
        }
        self.select();
    }

    fn step(&mut self, goal: &mut Goal) -> Step {
        if goal.depth > DEEPEST {
            self.stuck(goal);
            return Step::Done;
        }
        match goal.kind {
            // Nothing is told of a type that is not known at all.
            GoalKind::Trait { ty, .. } | GoalKind::Project { of: ty, .. }
                if matches!(self.kind(ty), TyKind::Var { .. }) =>
            {
                goal.waited = true;
                Step::Waiting
            }
            GoalKind::Trait { ty, def, args } => {
                let key = (self.resolve(ty), self.resolve_args(args));
                goal.kind = GoalKind::Trait { ty: key.0, def, args: key.1 };
                if goal.tried.replace(key) == Some(key) {
                    return Step::Waiting;
                }
                self.trait_goal(goal, key.0, def, key.1)
            }
            GoalKind::Project { of, trait_args, item, args, to } => {
                let key = (self.resolve(of), self.resolve_args(trait_args));
                goal.kind = GoalKind::Project { of: key.0, trait_args: key.1, item, args, to };
                if goal.tried.replace(key) == Some(key) {
                    return Step::Waiting;
                }
                self.project_goal(goal, key.0, key.1, item, args, to)
            }
            GoalKind::Call { call, to } => {
                let args = self.resolve_args(call.args);
                let call = Call { args, ..call };
                goal.kind = GoalKind::Call { call, to };
                if self.db.types.list(args).iter().any(|&arg| self.db.types.has_vars(arg)) {
                    return Step::Waiting;
                }
                self.called(call, to, goal.span);
                Step::Done
            }
            GoalKind::Values(a, b) => {
                let (a, b) = match (self.resolve_arg(Arg::Value(a)), self.resolve_arg(Arg::Value(b))) {
                    (Arg::Value(a), Arg::Value(b)) => (a, b),
                    _ => return Step::Done,
                };
                goal.kind = GoalKind::Values(a, b);
                if a == b {
                    return Step::Done;
                }
                let is_var = |types: &Types, value| types.value(value).as_var().is_some();
                let open = |types: &Types, value| types.has_vars(Arg::Value(value));
                let types = &self.db.types;
                if (is_var(types, a) && !open(types, b)) || (is_var(types, b) && !open(types, a)) {
                    self.equate_values(a, b);
                    return Step::Done;
                }
                if open(types, a) || open(types, b) {
                    return Step::Waiting;
                }
                let (left, right) = (self.db.show_value(a), self.db.show_value(b));
                self.error(goal.span, BodyErrorKind::ValuesDiffer { left, right });
                Step::Done
            }
        }
    }

    /// Makes `to` what `call` gives, in whose arguments all is found. That is the call
    /// itself while one has a parameter.
    fn called(&mut self, call: Call, to: Arg, span: Span) {
        let is_known = self.db.types.are_known(call.args);
        let at = Site { env: self.env, span: Some(span) };
        match to {
            Arg::Ty(to) => {
                let ty = match is_known {
                    true => {
                        let ty = self.db.called_ty(at, call);
                        self.db.types.erase(ty)
                    }
                    false => self.db.types.intern(TyKind::Call { def: call.def, args: call.args }),
                };
                if !self.unify(to, ty) {
                    let (expected, found) = (self.show(to), self.show(ty));
                    self.error(span, BodyErrorKind::Mismatch { expected, found });
                }
            }
            Arg::Value(to) => {
                let value = match is_known {
                    true => self.db.called_value(at, call),
                    false => Some(Value::call(call)),
                };
                // Without one, there is an error, and nothing more is said of it.
                let Some(value) = value else {
                    self.failed = self.failed.or_else(|| self.db.late_reported());
                    return;
                };
                let value = self.db.types.intern_value(value);
                if !self.equate_values(to, value) {
                    let Arg::Value(to) = self.resolve_arg(Arg::Value(to)) else { return };
                    let (left, right) = (self.db.show_value(to), self.db.show_value(value));
                    self.error(span, BodyErrorKind::ValuesDiffer { left, right });
                }
            }
            Arg::Origin(_) => {}
        }
    }

    fn holds_error(&self, ty: TyId, args: List<Arg>) -> bool {
        self.error_in(ty, args).is_some()
    }

    /// The proof of an error that `ty` or `args` holds.
    fn error_in(&self, ty: TyId, args: List<Arg>) -> Option<Reported> {
        let types = &self.db.types;
        let mut args = types.list(args).iter();
        types.error_in(ty).or_else(|| {
            args.find_map(|&arg| match arg {
                Arg::Ty(ty) => types.error_in(ty),
                _ => None,
            })
        })
    }

    fn trait_goal(&mut self, goal: &mut Goal, ty: TyId, def: DefId, args: List<Arg>) -> Step {
        if self.holds_error(ty, args) {
            return Step::Done;
        }
        self.db.solver.guessed = false;
        match traits::solve(self.db, self.env, def, args, ty) {
            Answer::Yes(found) => {
                if self.db.types.has_closures(Arg::Ty(ty))
                    || self
                        .db
                        .types
                        .list(args)
                        .iter()
                        .any(|&arg| self.db.types.has_closures(arg))
                {
                    self.after.asked.push(AskedTrait { ty, def, args, span: goal.span });
                }
                let guessed = self.db.solver.guessed;
                if !self.unify_args(args, found.args) {
                    self.not_implemented(goal, ty, def, args);
                    return Step::Done;
                }
                if guessed { Step::Guessed } else { Step::Done }
            }
            Answer::No => {
                self.not_implemented(goal, ty, def, args);
                Step::Done
            }
            Answer::Unknown => match self.only_impl(ty, def, args) {
                Fits::One(Some((impl_def, impl_args))) => {
                    let subst = Subst::of(impl_def, impl_args);
                    self.require(impl_def, impl_args, &subst, goal.span);
                    Step::Done
                }
                Fits::One(None) => Step::Done,
                Fits::None => {
                    self.not_implemented(goal, ty, def, args);
                    Step::Done
                }
                Fits::Many => Step::Waiting,
            },
        }
    }

    fn project_goal(
        &mut self,
        goal: &mut Goal,
        of: TyId,
        trait_args: List<Arg>,
        item: DefId,
        args: List<Arg>,
        to: TyId,
    ) -> Step {
        if let Some(reported) = self.error_in(of, trait_args) {
            let error = self.db.types.error(reported);
            self.unify(to, error);
            return Step::Done;
        }
        let Some(trait_def) = self.db.def(item).parent else { return Step::Done };
        let args = self.resolve_args(args);
        let mut found = traits::project(self.db, self.env, of, trait_args, item, args);
        if found.is_none() {
            match traits::solve(self.db, self.env, trait_def, trait_args, of) {
                Answer::No => {
                    self.not_implemented(goal, of, trait_def, trait_args);
                    if let Some(reported) = self.reported() {
                        let error = self.db.types.error(reported);
                        self.unify(to, error);
                    }
                    return Step::Done;
                }
                // It stands for itself, since only a bound tells of it.
                Answer::Yes(answer) if traits::bounds_of(self.db, self.env, of).is_some() || is_any(self, of) => {
                    self.unify_args(trait_args, answer.args);
                    let trait_args = self.resolve_args(answer.args);
                    found = traits::project(self.db, self.env, of, trait_args, item, args);
                    let own = TyKind::Assoc { of, trait_args, item, args };
                    found = found.or_else(|| Some(self.db.types.intern(own)));
                }
                _ => match self.only_impl(of, trait_def, trait_args) {
                    Fits::One(Some((impl_def, impl_args))) => {
                        let by = (impl_def, impl_args);
                        let given = traits::given_type(self.db, by, (trait_def, trait_args), of, (item, args));
                        let Some((value, subst)) = given else { return Step::Waiting };
                        found = Some(self.put(&subst, value));
                    }
                    _ => return Step::Waiting,
                },
            }
        }
        let Some(found) = found else { return Step::Waiting };
        let found = self.db.types.erase(found);
        let found = self.normalize(found);
        if !self.unify(to, found) {
            let (expected, found) = (self.show(to), self.show(found));
            let kind = match goal.cause.take() {
                Some(Cause::Error(kind)) => kind,
                _ => BodyErrorKind::Mismatch { expected, found },
            };
            self.error(goal.span, kind);
        }
        Step::Done
    }

    /// The proof of an error in this body or before it.
    pub fn reported(&self) -> Option<Reported> {
        Reported::earlier(&self.body.diagnostics)
            .or_else(|| Reported::earlier(&self.res.diagnostics))
            .or_else(|| Reported::earlier(&self.parsed.diagnostics))
            .or(self.failed)
    }

    fn not_implemented(&mut self, goal: &mut Goal, ty: TyId, def: DefId, args: List<Arg>) {
        let shown = self.db.show(ty);
        let kind = match goal.cause.take() {
            Some(Cause::Error(kind)) => kind,
            Some(Cause::Repeated) => BodyErrorKind::RepeatCopies {
                ty: shown,
                has_default: matches!(self.core_answer(ty, &["marker", "Default"]), Answer::Yes(_)),
            },
            None => BodyErrorKind::NotImplemented {
                ty: shown,
                bound: self.db.show_trait(TraitRef::new(def, args)),
            },
        };
        self.error(goal.span, kind);
    }

    /// Whether `ty` implements the trait of `core` at `path`, which takes no arguments.
    pub fn core_answer(&mut self, ty: TyId, path: &[&str]) -> Answer {
        match self.db.core_path(path) {
            Some(def) => traits::solve(self.db, self.env, def, List::EMPTY, ty),
            None => Answer::No,
        }
    }

    /// Reports a goal that nothing decides.
    pub fn stuck(&mut self, goal: &Goal) {
        let (ty, def, args) = match goal.kind {
            GoalKind::Trait { ty, def, args } => (ty, def, args),
            GoalKind::Project { of, trait_args, item, .. } => match self.db.def(item).parent {
                Some(parent) => (of, parent, trait_args),
                None => return,
            },
            GoalKind::Values(..) | GoalKind::Call { .. } => {
                if self.reported().is_none() {
                    self.error(goal.span, BodyErrorKind::CannotInfer);
                }
                return;
            }
        };
        let (ty, args) = (self.resolve(ty), self.resolve_args(args));
        if self.holds_error(ty, args) {
            return;
        }
        let kind = if matches!(self.db.types.kind(ty), TyKind::Var { .. }) {
            // An error reported already may be why it is not known.
            if self.reported().is_some() {
                return;
            }
            BodyErrorKind::CannotInfer
        } else {
            let bound = self.db.show_trait(TraitRef::new(def, args));
            BodyErrorKind::AmbiguousImpl { ty: self.db.show(ty), bound }
        };
        self.error(goal.span, kind);
    }

    /// The one impl of `def` that can be for `ty` with arguments that can be
    /// `args`, which are then made one with the impl's.
    fn only_impl(&mut self, ty: TyId, def: DefId, args: List<Arg>) -> Fits {
        let declared = match self.db.types.kind(ty) {
            TyKind::Any { traits, .. } => Some(traits),
            _ => traits::bounds_of(self.db, self.env, ty).map(|bounds| bounds.traits),
        };
        if let Some(traits) = declared {
            let bounds = traits::elaborate(self.db, self.env, traits, ty);
            let mut fitting: Vec<List<Arg>> = Vec::new();
            for bound in bounds.into_iter().filter(|bound| bound.def == def) {
                let bound = self.db.types.called(bound);
                let fits = !fitting.contains(&bound.args) && self.probe(|this| this.unify_args(args, bound.args));
                if fits {
                    fitting.push(bound.args);
                }
            }
            return match fitting[..] {
                [] => Fits::Many,
                [bound] => {
                    self.unify_args(args, bound);
                    Fits::One(None)
                }
                _ => Fits::Many,
            };
        }
        let Some(head) = impls::head_of(&mut self.db.types, ty) else { return Fits::Many };
        let table = self.db.impl_table();
        let Some(all) = table.of_trait.get(&(def, head)) else { return Fits::Many };
        let mut fitting = None;
        for &impl_def in all {
            if self.probe(|this| this.enter_impl(impl_def, ty, args)).is_none() {
                continue;
            }
            if fitting.replace(impl_def).is_some() {
                return Fits::Many;
            }
        }
        match fitting {
            Some(impl_def) => match self.enter_impl(impl_def, ty, args) {
                Some(impl_args) => Fits::One(Some((impl_def, impl_args))),
                None => Fits::None,
            },
            None => Fits::None,
        }
    }

    /// Makes the head of `impl_def` one with `ty` and the arguments of its
    /// trait with `args`. Gives the arguments for its parameters.
    pub fn enter_impl(&mut self, impl_def: DefId, ty: TyId, args: List<Arg>) -> Option<List<Arg>> {
        let header = self.db.impl_header(impl_def);
        let impl_args = self.fresh_args(impl_def);
        let subst = Subst::of(impl_def, impl_args);
        let self_ty = self.put(&subst, header.self_ty);
        let covers_all = is_any(self, self_ty) && is_any(self, ty);
        if !covers_all && !self.unify(self_ty, ty) {
            return None;
        }
        if let Some(trait_ref) = header.trait_ref {
            let own = self.put_args(&subst, trait_ref.args);
            if !self.unify_args(own, args) {
                return None;
            }
        }
        Some(impl_args)
    }

    // ---------------------------------------------------------------------
    // Arguments

    /// An unknown for each parameter of `owner`.
    pub fn fresh_args(&mut self, owner: DefId) -> List<Arg> {
        let shapes = self.db.param_shapes(owner);
        let mut args = Vec::with_capacity(shapes.len());
        for shape in shapes.iter() {
            args.push(match shape {
                ParamKind::Type(_) => Arg::Ty(self.fresh()),
                ParamKind::Value(_) => Arg::Value(self.fresh_value()),
                ParamKind::Origin { .. } => Arg::Origin(self.db.types.erased),
            });
        }
        self.db.types.list_of(&args)
    }

    /// `ty` of a declaration, with the arguments put in.
    pub fn put(&mut self, subst: &Subst, ty: TyId) -> TyId {
        let ty = subst.ty(self.db, self.env, ty);
        let ty = self.db.types.erase(ty);
        self.normalize(ty)
    }

    pub fn put_args(&mut self, subst: &Subst, args: List<Arg>) -> List<Arg> {
        let args: Vec<Arg> = self.db.types.list(args).to_vec();
        let mut out = Vec::with_capacity(args.len());
        for arg in args {
            let arg = subst.arg(self.db, self.env, arg);
            let arg = self.db.types.erase_arg(arg);
            out.push(Normalize { checker: self, done: HashMap::default() }.fold_arg(arg));
        }
        self.db.types.list_of(&out)
    }

    /// Puts an unknown, with a goal to find it, in place of each associated
    /// type and each call that depends on something not known.
    pub fn normalize(&mut self, ty: TyId) -> TyId {
        Normalize { checker: self, done: HashMap::default() }.fold_ty(ty)
    }

    /// `ty` must satisfy `bounds`, written with the parameters `subst` gives.
    pub fn bounds(&mut self, ty: TyId, bounds: Bounds, subst: &Subst, span: Span) {
        for index in 0..bounds.traits.len() {
            let trait_ref = self.db.types.trait_ref(self.db.types.at(bounds.traits, index));
            let args = self.put_args(subst, trait_ref.args);
            self.implements(ty, trait_ref.def, args, span);
            for index in 0..trait_ref.fixed.len() {
                let (item, arg) = self.db.types.at(trait_ref.fixed, index);
                match subst.arg(self.db, self.env, arg) {
                    Arg::Ty(fixed) => {
                        let to = self.db.types.erase(fixed);
                        let to = self.normalize(to);
                        let kind = GoalKind::Project {
                            of: ty,
                            trait_args: args,
                            item,
                            args: List::EMPTY,
                            to,
                        };
                        self.goal(kind, span);
                    }
                    Arg::Value(wanted) => self
                        .after
                        .fixed_values
                        .push(FixedValue { of: ty, args, item, wanted, span }),
                    Arg::Origin(_) => unreachable!("no constant is an origin"),
                }
            }
        }
    }

    /// `ty` must implement `def` with these arguments.
    pub fn implements(&mut self, ty: TyId, def: DefId, args: List<Arg>, span: Span) {
        self.goal(GoalKind::Trait { ty, def, args }, span);
    }

    pub fn goal(&mut self, kind: GoalKind, span: Span) {
        let depth = self.depth;
        self.goals.push(Goal { depth, ..Goal::new(kind, span) });
    }

    /// The arguments of `owner` must satisfy the bounds of its parameters and
    /// make its `where` true.
    pub fn require(&mut self, owner: DefId, args: List<Arg>, subst: &Subst, span: Span) {
        let generics = self.db.generics(owner);
        for (index, param) in generics.params.iter().enumerate() {
            if index < args.len()
                && let (ParamKind::Type(bounds), Arg::Ty(ty)) = (param.kind, self.db.types.at(args, index))
            {
                self.bounds(ty, bounds, subst, span);
            }
        }
        for &fact in &generics.facts {
            match fact {
                Fact::Bound { assoc, bounds } => {
                    let ty = self.put(subst, assoc);
                    self.bounds(ty, bounds, subst, span);
                }
                Fact::Equal { assoc, to } => {
                    let (is, to) = (self.put(subst, assoc), self.put(subst, to));
                    if !self.unify(is, to) {
                        let (expected, found) = (self.show(to), self.show(is));
                        self.error(span, BodyErrorKind::Mismatch { expected, found });
                    }
                }
                Fact::Outlives { .. } => {}
            }
        }
    }

    /// The associated type `name` of `ty`'s implementation of `trait_def`.
    pub fn assoc(&mut self, ty: TyId, trait_def: DefId, trait_args: List<Arg>, name: &str) -> TyId {
        let symbol = self.db.interner.intern(name);
        let to = self.fresh();
        match self.db.member(trait_def, symbol, DefKind::Const) {
            Some(item) => {
                let kind = GoalKind::Project { of: ty, trait_args, item, args: List::EMPTY, to };
                self.goal(kind, self.at);
            }
            None => {
                let name = format!("{}::{name}", self.db.name_of(trait_def));
                let error = self.error_ty(self.at, BodyErrorKind::MissingCore { name });
                self.unify(to, error);
            }
        }
        to
    }

    /// Whether `ty` may implement `def`, with some arguments.
    pub fn may_implement(&mut self, ty: TyId, def: DefId) -> bool {
        let ty = self.resolve(ty);
        self.probe(|this| {
            let args = this.fresh_args(def);
            traits::solve(this.db, this.env, def, args, ty) != Answer::No
        })
    }

    /// Whether `ty` implements the core trait `name`, for certain.
    pub fn is_core(&mut self, ty: TyId, name: &str) -> bool {
        let ty = self.resolve(ty);
        match self.db.core_def(name) {
            Some(def) => traits::solve(self.db, self.env, def, List::EMPTY, ty).truth() == Some(true),
            None => false,
        }
    }
}

/// Which impls fit.
enum Fits {
    None,
    /// One impl with the arguments for its parameters, or a bound.
    One(Option<(DefId, List<Arg>)>),
    /// Several do, or that cannot be told.
    Many,
}

fn is_any(checker: &Checker, ty: TyId) -> bool {
    matches!(checker.db.types.kind(ty), TyKind::Any { .. })
}

struct Normalize<'c, 'a> {
    checker: &'c mut Checker<'a>,
    /// The types done so far, since one can be in another many times.
    done: HashMap<TyId, TyId>,
}

impl Fold for Normalize<'_, '_> {
    fn types(&mut self) -> &mut Types {
        &mut self.checker.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.checker.db.types.has_vars(Arg::Ty(ty)) {
            return ty;
        }
        if let Some(&done) = self.done.get(&ty) {
            return done;
        }
        let kind = self.checker.db.types.kind(ty);
        let kind = fold_kind(self, kind);
        if let TyKind::Assoc { of, trait_args, item, args } = kind {
            let to = self.checker.fresh();
            let kind = GoalKind::Project { of, trait_args, item, args, to };
            self.checker.goal(kind, self.checker.at);
            self.done.insert(ty, to);
            return to;
        }
        if let TyKind::Call { def, args } = kind {
            let to = self.checker.fresh();
            let call = Call { def, args };
            self.checker
                .goal(GoalKind::Call { call, to: Arg::Ty(to) }, self.checker.at);
            self.done.insert(ty, to);
            return to;
        }
        let done = self.checker.db.types.intern(kind);
        self.done.insert(ty, done);
        done
    }

    fn fold_value(&mut self, id: ValueId) -> ValueId {
        let types = &self.checker.db.types;
        if !types.has_calls(Arg::Value(id)) || !types.has_vars(Arg::Value(id)) {
            return id;
        }
        let value = types.value(id).clone();
        let mut calls: Vec<(Call, Value)> = Vec::new();
        value.each_atom(&mut |atom| {
            let Atom::Call(call) = *atom else { return };
            let args = self.checker.db.types.list(call.args).to_vec();
            if !args.iter().any(|&arg| self.checker.db.types.has_vars(arg)) {
                return;
            }
            let args: Vec<Arg> = args.into_iter().map(|arg| self.fold_arg(arg)).collect();
            let args = self.checker.db.types.list_of(&args);
            let to = self.checker.fresh_value();
            let goal = GoalKind::Call { call: Call { args, ..call }, to: Arg::Value(to) };
            self.checker.goal(goal, self.checker.at);
            calls.push((call, self.checker.db.types.value(to).clone()));
        });
        let changed = value.map(Place(self.checker.file, self.checker.at), &mut |atom| match atom {
            Atom::Call(call) => calls
                .iter()
                .find(|(own, _)| own == call)
                .map(|(_, value)| value.clone()),
            _ => None,
        });
        match changed {
            Ok(changed) => self.checker.db.types.intern_value(changed),
            Err(_) => id,
        }
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}
