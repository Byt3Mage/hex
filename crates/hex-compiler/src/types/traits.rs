//! Whether a type implements a trait, and what an associated type stands for.
//!
//! A type implements a trait in one of four ways (spec 6.6), tried in order:
//! by a bound, by a rule of the compiler for its kind (`kinds`), by a row of
//! the compiler's table (`table`), or by an impl. A call trait can also be
//! implied by a stronger one (spec 10.14.4). Origins play no part (spec
//! 10.13.3): what is compared is compared with them erased.
//!
//! What holds can depend on where it is asked, since a `where` states facts
//! inside its item (spec 7.4.4). `Env` is the declaration the question is
//! asked in.

use std::fmt;

use hex_syntax::{
    ast::{CallBy, ItemKind},
    fx::HashMap,
    list::List,
    stack,
    symbol::Symbol,
};

use super::{
    carried, closures,
    impls::{self, Head},
    items::{ConstKind, Fact, ParamKind},
    kinds, sized,
    subst::{Fit, Match, Subst, mentions},
    table::{self, Row},
    ty::{Arg, Bounds, Field, GenericId, TraitRef, TraitRefId, TyId, TyKind, Types, ValueId},
    value::Call,
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    resolve::{DefId, DefKind, Vis},
};

/// The declaration a question is asked in, if any.
pub type Env = Option<DefId>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Yes(Found),
    No,
    /// It depends on something not known: a computed type, which of several
    /// impls is meant, or a type with an error.
    Unknown,
}

/// How a type implements a trait, and the trait's arguments there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Found {
    pub source: Source,
    pub args: List<Arg>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// An impl, with the arguments for its parameters.
    Impl {
        def: DefId,
        args: List<Arg>,
    },
    Bound,
    /// The compiler.
    Builtin,
    /// This call trait, which the type implements and which implies the one
    /// asked for (spec 6.5.5).
    Implied {
        by: DefId,
    },
}

impl Answer {
    pub fn builtin(args: List<Arg>) -> Answer {
        Answer::Yes(Found { source: Source::Builtin, args })
    }

    /// `Yes` by the compiler, for a trait with no parameters.
    pub fn from_truth(truth: Option<bool>) -> Answer {
        match truth {
            Some(true) => Answer::builtin(List::EMPTY),
            Some(false) => Answer::No,
            None => Answer::Unknown,
        }
    }

    pub fn truth(self) -> Option<bool> {
        match self {
            Answer::Yes(_) => Some(true),
            Answer::No => Some(false),
            Answer::Unknown => None,
        }
    }
}

/// All of several truths, where `None` is unknown.
pub fn all(truths: impl IntoIterator<Item = Option<bool>>) -> Option<bool> {
    let mut out = Some(true);
    for truth in truths {
        match truth {
            Some(false) => return Some(false),
            None => out = None,
            Some(true) => {}
        }
    }
    out
}

/// How many questions may be open inside one another.
const DEEPEST: usize = 128;

/// A question: whether a type implements a trait with these arguments.
type Goal = (DefId, List<Arg>, TyId);

/// The questions being answered, and the answers to those that depend on
/// nothing but the program.
#[derive(Default)]
pub(crate) struct Solver {
    open: Vec<Goal>,
    /// The first of `open` whose answer was assumed by one after it that is
    /// answered since.
    assumed: Option<usize>,
    /// Too many questions were open, so every open one is given up.
    gave_up: bool,
    known: HashMap<Goal, Answer>,
    /// What is found while a body is checked.
    body: InBody,
    /// Set when an answer took a closure to be called in the way that was
    /// asked, since its captures are not known yet.
    pub guessed: bool,
    /// Set when an answer would be another in another package (`ImplTable::loose`).
    local: bool,
}

/// A question of `project`: the type, the arguments of the trait, the item,
/// and the item's arguments.
type Projection = (TyId, List<Arg>, DefId, List<Arg>);

/// The answers to questions asked in one body that name its parameters, a
/// closure in it, or an unknown type. They hold until more is known of a
/// closure.
#[derive(Default)]
struct InBody {
    env: Env,
    /// With whether each is `guessed`.
    answers: HashMap<Goal, (Answer, bool)>,
    projected: HashMap<Projection, (Option<TyId>, bool)>,
}

impl Solver {
    /// Keeps the answers to what is asked in the body of `env` from here on,
    /// and gives the body it did so for before.
    pub fn enter_body(&mut self, env: Env) -> Env {
        let before = self.body.env;
        self.body = InBody { env, ..InBody::default() };
        before
    }

    /// Forgets the answers kept for a body, when more is known of a closure.
    pub fn forget(&mut self) {
        self.enter_body(self.body.env);
    }

    /// Whether the answers to what is asked in `env` are kept.
    fn keeps(&self, env: Env) -> bool {
        env.is_some() && (env == self.body.env)
    }
}

/// Whether `ty` implements `def` with arguments that fit `args`.
pub fn solve(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    let erased: Vec<Arg> = db.types.list(args).to_vec();
    let erased: Vec<Arg> = erased.into_iter().map(|arg| db.types.erase_arg(arg)).collect();
    let goal = (def, db.types.list_of(&erased), db.types.erase(ty));
    if let Some(&answer) = db.solver.known.get(&goal) {
        return answer;
    }
    if db.solver.keeps(env)
        && let Some(&(answer, guessed)) = db.solver.body.answers.get(&goal)
    {
        db.solver.guessed |= guessed;
        return answer;
    }
    let assume = |db: &mut Db, from: usize| {
        db.solver.assumed = Some(db.solver.assumed.map_or(from, |assumed| assumed.min(from)));
    };
    if let Some(from) = db.solver.open.iter().position(|open| *open == goal) {
        assume(db, from);
        // A type that holds itself behind a pointer has a marker trait when
        // everything else in it does. No other trait may rest on itself (spec
        // 6.6.6).
        let around = db.solver.open[from..].iter();
        return match around.clone().all(|&(def, ..)| kinds::is_marker(db, def)) {
            true => Answer::from_truth(Some(true)),
            false => Answer::No,
        };
    }
    let index = db.solver.open.len();
    // A type that comes back to itself ever larger has no last question.
    db.solver.gave_up = (index > 0) && (db.solver.gave_up || (index > DEEPEST));
    if db.solver.gave_up {
        assume(db, 0);
        return Answer::Unknown;
    }
    let outer = db.solver.assumed.take();
    let guessed = std::mem::take(&mut db.solver.guessed);
    let local = std::mem::take(&mut db.solver.local);
    db.solver.open.push(goal);
    let answer = stack::deep(|| solve_ways(db, env, def, args, ty));
    db.solver.open.pop();
    // An answer that assumed one still open holds only while that one does.
    db.solver.assumed = db.solver.assumed.filter(|&from| from < index);
    let is_open = |arg| db.types.has_params(arg) || db.types.has_vars(arg) || db.types.has_closures(arg);
    let concrete = !is_open(Arg::Ty(ty)) && !erased.iter().any(|&arg| is_open(arg));
    if db.solver.assumed.is_none() && db.impls.is_some() {
        if concrete && !db.solver.local {
            db.solver.known.insert(goal, answer);
        } else if db.solver.keeps(env) {
            let guessed = db.solver.guessed;
            db.solver.body.answers.insert(goal, (answer, guessed));
        }
    }
    db.solver.guessed |= guessed;
    db.solver.local |= local;
    if let Some(outer) = outer {
        assume(db, outer);
    }
    answer
}

fn solve_ways(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    match solve_itself(db, env, def, args, ty) {
        Answer::No => implied(db, env, def, args, ty).unwrap_or(Answer::No),
        answer => answer,
    }
}

/// The call trait that implies the call trait `def`: `Call` for `CallMut`, and
/// `CallMut` for `CallOnce` (spec 10.14.4).
fn stronger(db: &mut Db, def: DefId) -> Option<DefId> {
    let name = match db.core_name(def)? {
        "CallMut" => "Call",
        "CallOnce" => "CallMut",
        _ => return None,
    };
    db.core_def(name)
}

fn implied(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    let by = stronger(db, def)?;
    Some(match solve(db, env, by, args, ty) {
        Answer::Yes(found) => Answer::Yes(Found { source: Source::Implied { by }, args: found.args }),
        answer => answer,
    })
}

/// How `ty` implements `def` without help from another trait.
fn solve_itself(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    if db.core_name(def) == Some("Sized") {
        return sized::answer(db, env, def, ty);
    }
    match db.types.kind(ty) {
        TyKind::Error(_) | TyKind::Var { .. } => return Answer::Unknown,
        // The impl that says what it is is not known yet.
        TyKind::Assoc { of, .. } if !stands_for_itself(&db.types, of) => return Answer::Unknown,
        TyKind::Any { traits, .. } => {
            // One it cannot dispatch may have an impl for every `any(...)`.
            if let Some(found) = from_bounds(db, env, traits, def, args, ty)
                && undispatched(db, env, traits, def, args, ty).is_none()
            {
                return found;
            }
        }
        _ => {
            if let Some(bounds) = bounds_of(db, env, ty) {
                if let Some(found) = from_bounds(db, env, bounds.traits, def, args, ty) {
                    return found;
                }
                return Answer::No;
            }
        }
    }
    if let TyKind::Pattern { base, .. } = db.types.kind(ty) {
        return match db.core_name(def) {
            Some("Pattern") => Answer::builtin(List::EMPTY),
            Some(name) if kinds::is_kept_by_patterns(name) => solve(db, env, def, args, base),
            _ => Answer::No,
        };
    }
    if let Some(answer) = kinds::solve_by_rule(db, env, def, args, ty) {
        return answer;
    }
    if let Some(answer) = from_table(db, env, def, args, ty) {
        return answer;
    }
    from_impls(db, env, def, args, ty)
}

/// Whether only bounds tell of `ty`, and so of its associated types.
pub fn stands_for_itself(types: &Types, ty: TyId) -> bool {
    match types.kind(ty) {
        TyKind::Param(_) | TyKind::Opaque { .. } | TyKind::Call { .. } | TyKind::Any { .. } => true,
        TyKind::Assoc { of, .. } => stands_for_itself(types, of),
        _ => false,
    }
}

/// A bound that a type does not meet, or is not known to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unmet {
    pub bound: String,
    pub is_known: bool,
}

impl fmt::Display for Unmet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.is_known {
            true => write!(f, "does not implement `{}`", self.bound),
            false => write!(f, "cannot be told to implement `{}`", self.bound),
        }
    }
}

/// The first of `bounds` that `ty` is not known to satisfy, but for what it outlives,
/// which is the borrow checker's to tell. One with an error in it is reported already.
pub fn unsatisfied(db: &mut Db, env: Env, bounds: Bounds, ty: TyId) -> Option<Unmet> {
    for index in 0..bounds.traits.len() {
        let id = db.types.at(bounds.traits, index);
        let trait_ref = db.types.trait_ref(id);
        if let Some(is_known) = unmet(db, env, trait_ref, ty) {
            return Some(Unmet { bound: db.show_trait(trait_ref), is_known });
        }
    }
    None
}

/// Whether `ty` is not known to satisfy `goal`, and then whether it is known not to.
/// `None` when it does, or when one of the two has an error, which is reported already,
/// or a type that is still to be inferred: a body asks again with a goal of its own.
pub fn unmet(db: &mut Db, env: Env, goal: TraitRef, ty: TyId) -> Option<bool> {
    let truth = satisfies(db, env, goal, ty);
    let fixed = db.types.list(goal.fixed).iter().map(|&(_, arg)| arg);
    let mut parts = db
        .types
        .list(goal.args)
        .iter()
        .copied()
        .chain(fixed)
        .chain([Arg::Ty(ty)]);
    match truth {
        Some(true) => None,
        Some(false) => Some(true),
        None => (!parts.any(|part| db.types.has_error(part) || db.types.has_vars(part))).then_some(false),
    }
}

/// Whether `ty`, which may not be known yet, may satisfy `bounds`.
pub fn may_satisfy(db: &mut Db, env: Env, bounds: Bounds, ty: TyId) -> bool {
    (0..bounds.traits.len()).all(|index| {
        let trait_ref = db.types.trait_ref(db.types.at(bounds.traits, index));
        satisfies(db, env, trait_ref, ty) != Some(false)
    })
}

/// Whether `ty` is known to implement `def`, a trait with no parameters. One with an
/// error counts, since that is reported already.
pub fn implements(db: &mut Db, env: Env, def: DefId, ty: TyId) -> bool {
    unmet(db, env, TraitRef::new(def, List::EMPTY), ty).is_none()
}

/// Whether `ty` implements the trait of `goal` with its arguments and the
/// constants it fixes.
pub fn satisfies(db: &mut Db, env: Env, goal: TraitRef, ty: TyId) -> Option<bool> {
    let goal = db.types.called(goal);
    let found = match solve(db, env, goal.def, goal.args, ty) {
        Answer::Yes(found) => found,
        answer => return answer.truth(),
    };
    let mut fits = Match::new(&mut db.types).args(goal.args, found.args);
    for index in 0..goal.fixed.len() {
        fits = fits.and(match db.types.at(goal.fixed, index) {
            (item, Arg::Ty(wanted)) => match project(db, env, ty, goal.args, item, List::EMPTY) {
                Some(is) => Match::new(&mut db.types).ty(wanted, is),
                None => Fit::Maybe,
            },
            (item, Arg::Value(wanted)) => value_fits(db, env, (ty, goal.args), item, wanted),
            (_, Arg::Origin(_)) => Fit::Maybe,
        });
    }
    match fits {
        Fit::Yes => Some(true),
        Fit::Maybe => None,
        Fit::No => Some(false),
    }
}

/// Whether the constant `item` of a trait is `wanted` for the type `of`, which
/// implements the trait with these arguments.
pub fn value_fits(db: &mut Db, env: Env, (of, trait_args): (TyId, List<Arg>), item: DefId, wanted: ValueId) -> Fit {
    let is = match known_value(db, env, of, trait_args, item) {
        Some(value) => value,
        None => {
            let mut args = vec![Arg::Ty(of)];
            args.extend_from_slice(db.types.list(trait_args));
            let call = Call { def: item, args: db.types.list_of(&args) };
            if !db.types.are_known(call.args) || stands_for_itself(&db.types, of) {
                return Fit::Maybe;
            }
            match db.called_value(env, call) {
                Some(value) => db.types.intern_value(value),
                // It has an error, which is reported.
                None => return Fit::Yes,
            }
        }
    };
    let (is_constant, wants_constant) = (db.types.value(is).as_constant(), db.types.value(wanted).as_constant());
    match (is_constant, wants_constant) {
        _ if is == wanted => Fit::Yes,
        (Some(_), Some(_)) => Fit::No,
        _ => Fit::Maybe,
    }
}

/// The value of the constant `item` of a trait for the type `of`. `None` when it takes
/// code to know.
pub fn known_value(db: &mut Db, env: Env, of: TyId, trait_args: List<Arg>, item: DefId) -> Option<ValueId> {
    let trait_def = db.def(item).parent?;
    let declared = match db.types.kind(of) {
        TyKind::Any { traits, .. } => Some(traits),
        _ => bounds_of(db, env, of).map(|bounds| bounds.traits),
    };
    if let Some(traits) = declared {
        for bound in elaborate(db, env, traits, of) {
            let bound = db.types.called(bound);
            if (bound.def != trait_def) || (Match::new(&mut db.types).args(trait_args, bound.args) != Fit::Yes) {
                continue;
            }
            let fixed = db.types.list(bound.fixed).iter().find(|(fixed, _)| *fixed == item);
            if let Some(&(_, Arg::Value(value))) = fixed {
                return Some(value);
            }
        }
    }
    let Answer::Yes(Found { source: Source::Impl { def, args }, .. }) = solve(db, env, trait_def, trait_args, of)
    else {
        return None;
    };
    let name = db.def(item).name?.name;
    let given = db.member(def, name, DefKind::Const);
    let ConstKind::Value { value: Some(value), .. } = db.const_item(given.unwrap_or(item)).kind else {
        return None;
    };
    let subst = match given {
        Some(_) => Subst::of(def, args),
        None => Subst::of_trait(trait_def, trait_args, of),
    };
    match subst.arg(db, env, Arg::Value(value)) {
        Arg::Value(value) => Some(value),
        _ => None,
    }
}

/// The method or constant that keeps the trait object `ty`, which lists
/// `traits`, from implementing `def`: a method no vtable can call, or a
/// constant that is not fixed (spec 8.4.1).
pub fn undispatched(
    db: &mut Db,
    env: Env,
    traits: List<TraitRefId>,
    def: DefId,
    args: List<Arg>,
    ty: TyId,
) -> Option<DefId> {
    let fixed: Vec<DefId> = elaborate(db, env, traits, ty)
        .into_iter()
        .flat_map(|bound| db.types.list(bound.fixed).to_vec())
        .map(|(item, _)| item)
        .collect();
    let own = TraitRef::new(def, args);
    let own = db.types.intern_trait_ref(own);
    let own = db.types.list_of(&[own]);
    for needed in elaborate(db, env, own, ty) {
        for member in db.members(needed.def) {
            let dispatched = match db.def(member).kind {
                DefKind::Fn => is_dynamic(db, member),
                _ => fixed.contains(&member),
            };
            if !dispatched {
                return Some(member);
            }
        }
    }
    None
}

/// Whether a trait's method can be called through a vtable (spec 8.3).
pub fn is_dynamic(db: &mut Db, method: DefId) -> bool {
    let Some(parent) = db.def(method).parent else { return false };
    let Some((parsed, ItemKind::Fn(decl))) = db.decl(method) else { return false };
    if !decl.generics.is_empty() || decl.comptime_params(&parsed.ast).next().is_some() {
        return false;
    }
    let signature = db.signature(method);
    let own = GenericId::self_of(parent);
    let Some((&receiver, rest)) = signature.params.split_first() else { return false };
    let by_ref = matches!(db.types.kind(receiver), TyKind::Ref { to, .. } if db.types.kind(to) == TyKind::Param(own));
    by_ref
        && !rest
            .iter()
            .chain([&signature.ret])
            .any(|&ty| names_self(&db.types, ty, own))
}

/// Whether a vtable has the method `of`, whose arguments have no parameters: one that
/// can be called through it, and whose `where` holds, since nothing calls it otherwise.
pub fn in_vtable(db: &mut Db, of: FnRef) -> bool {
    if !is_dynamic(db, of.def) {
        return false;
    }
    let subst = db.member_subst(of.def, of.args);
    let facts = db.generics(of.def).facts.clone();
    facts
        .into_iter()
        .all(|fact| false_fact(db, None, &subst, fact).is_none())
}

/// Whether `ty` holds the type `own`, in a value as well, other than as the owner of
/// an associated type. An opaque type holds every parameter around it.
fn names_self(types: &Types, ty: TyId, own: GenericId) -> bool {
    let arg = Arg::Ty(ty);
    if !types.has_params(arg) {
        return matches!(types.kind(ty), TyKind::Opaque { .. });
    }
    let mut found = false;
    let mut part = |part| {
        found = found
            || match part {
                Arg::Ty(ty) => names_self(types, ty, own),
                part => mentions(types, part, &|param| param == own),
            }
    };
    match types.kind(ty) {
        TyKind::Param(param) => return param == own,
        TyKind::Opaque { .. } => return true,
        TyKind::Assoc { of, trait_args, args, .. } if types.kind(of) == TyKind::Param(own) => {
            types.list(trait_args).iter().for_each(|&arg| part(arg));
            types.list(args).iter().for_each(|&arg| part(arg));
        }
        kind => types.each_part(kind, &mut part),
    }
    found
}

// -------------------------------------------------------------------------
// Bounds

/// What is declared of `ty`, when that is all that is known of it.
pub fn bounds_of(db: &mut Db, env: Env, ty: TyId) -> Option<Bounds> {
    match db.types.kind(ty) {
        TyKind::Param(param) => {
            let bounds = param_bounds(db, param);
            // They may name parameters that are filled in there.
            Some(match env.and_then(|env| db.given(env)) {
                Some(given) => given.bounds(db, None, bounds),
                None => bounds,
            })
        }
        TyKind::Assoc { of, trait_args, item, args } => {
            let mut bounds = Bounds::default();
            if !db.const_items.running(item)
                && let ConstKind::Type { bounds: declared, .. } = db.const_item(item).kind
            {
                bounds = declared;
            }
            if let Some(parent) = db.def(item).parent {
                let subst = Subst::of_trait(parent, trait_args, of).and(item, args);
                bounds = subst.bounds(db, env, bounds);
            }
            for fact in facts(db, env) {
                if let Fact::Bound { assoc, bounds: more } = fact
                    && (db.types.erase(assoc) == db.types.erase(ty))
                {
                    let mut traits = db.types.list(bounds.traits).to_vec();
                    traits.extend_from_slice(db.types.list(more.traits));
                    bounds.traits = db.types.list_of(&traits);
                }
            }
            Some(bounds)
        }
        TyKind::Opaque { def, index, args } => {
            let bounds = db
                .signature(def)
                .opaques
                .get(index as usize)
                .copied()
                .unwrap_or_default();
            let mut bounds = bounds;
            if let Some(carried) = db.types.carried(args) {
                let parts = carried::opaque_parts(db, def, index);
                let origins = db.types.list(carried).to_vec();
                bounds = carried::replace_in_bounds(db, bounds, &mut |part| {
                    let index = parts.iter().position(|&own| own == part)?;
                    match origins.get(index) {
                        Some(&Arg::Origin(origin)) => Some(origin),
                        _ => None,
                    }
                });
            }
            let args = db.types.without_carried(args);
            Some(db.member_subst(def, args).bounds(db, env, bounds))
        }
        TyKind::Call { def, args } => Some(db.bounds_of_call(env, Call { def, args })),
        _ => None,
    }
}

fn param_bounds(db: &mut Db, param: GenericId) -> Bounds {
    if param.index == GenericId::SELF {
        let args = db.identity_args(param.owner);
        let own = db.types.intern_trait_ref(TraitRef::new(param.owner, args));
        return Bounds {
            traits: db.types.list_of(&[own]),
            outlives: List::EMPTY,
        };
    }
    match db.generic_param(param).map(|param| param.kind) {
        Some(ParamKind::Type(bounds)) => bounds,
        _ => Bounds::default(),
    }
}

/// The facts that the `where`s of `env`, and of the trait or impl it is a
/// member of, state. One still being worked out states none yet.
fn facts(db: &mut Db, env: Env) -> Vec<Fact> {
    let mut out = Vec::new();
    let Some(def) = env else { return out };
    let given = db.given(def);
    let def = db.written_as(def);
    let parent = db.impl_or_trait(def);
    for def in [Some(def), parent].into_iter().flatten() {
        if !db.generics.running(def) {
            out.extend_from_slice(&db.generics(def).facts);
        }
    }
    let Some(given) = given else { return out };
    for fact in &mut out {
        *fact = match *fact {
            Fact::Bound { assoc, bounds } => Fact::Bound {
                assoc: given.ty(db, None, assoc),
                bounds: given.bounds(db, None, bounds),
            },
            Fact::Equal { assoc, to } => Fact::Equal {
                assoc: given.ty(db, None, assoc),
                to: given.ty(db, None, to),
            },
            Fact::Outlives { origin, outlived } => Fact::Outlives {
                origin: given.apply_origin(db, None, origin),
                outlived: given.apply_origin(db, None, outlived),
            },
        };
    }
    out
}

/// `traits`, and every trait they require (spec 6.1.4), for `ty`.
pub fn elaborate(db: &mut Db, env: Env, traits: List<TraitRefId>, ty: TyId) -> Vec<TraitRef> {
    let mut out: Vec<TraitRef> = Vec::new();
    let mut waiting: Vec<TraitRefId> = db.types.list(traits).to_vec();
    waiting.reverse();
    while let Some(id) = waiting.pop() {
        let trait_ref = db.types.trait_ref(id);
        if out.contains(&trait_ref) {
            continue;
        }
        out.push(trait_ref);
        // A trait that requires itself with ever larger arguments has no end.
        if out.len() > DEEPEST {
            break;
        }
        for sup in supertraits(db, env, trait_ref, ty).into_iter().rev() {
            waiting.push(db.types.intern_trait_ref(sup));
        }
    }
    out
}

/// The traits that `trait_ref` itself requires of `ty`.
pub fn supertraits(db: &mut Db, env: Env, trait_ref: TraitRef, ty: TyId) -> Vec<TraitRef> {
    if db.trait_items.running(trait_ref.def) {
        return Vec::new();
    }
    let supers = db.trait_item(trait_ref.def).supers;
    let subst = Subst::of_trait(trait_ref.def, trait_ref.args, ty);
    (0..supers.len())
        .map(|index| {
            let sup = db.types.trait_ref(db.types.at(supers, index));
            subst.trait_ref(db, env, sup)
        })
        .collect()
}

/// The answer from what is declared of `ty`. `None` when that does not list
/// the trait.
pub fn from_bounds(
    db: &mut Db,
    env: Env,
    traits: List<TraitRefId>,
    def: DefId,
    args: List<Arg>,
    ty: TyId,
) -> Option<Answer> {
    let mut fitting: Vec<TraitRef> = Vec::new();
    for bound in elaborate(db, env, traits, ty) {
        let bound = db.types.called(bound);
        let fits = (bound.def == def) && Match::new(&mut db.types).args(args, bound.args) != Fit::No;
        if fits && !fitting.iter().any(|other| other.args == bound.args) {
            fitting.push(bound);
        }
    }
    match fitting[..] {
        [] => None,
        [bound] => Some(Answer::Yes(Found { source: Source::Bound, args: bound.args })),
        _ => Some(Answer::Unknown),
    }
}

// -------------------------------------------------------------------------
// The table and the impls

fn from_table(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Option<Answer> {
    db.core_name(def)?;
    let kind = db.types.kind(ty);
    match table::row(db.core_name(def)?, kind)? {
        Row::Plain => Some(Answer::builtin(List::EMPTY)),
        Row::Same => {
            let own = db.types.list_of(&[Arg::Ty(ty)]);
            Some(match Match::new(&mut db.types).args(args, own) {
                Fit::No => Answer::No,
                _ => Answer::builtin(own),
            })
        }
        Row::AnyInt => {
            let &[Arg::Ty(amount)] = db.types.list(args) else { return Some(Answer::No) };
            Some(match db.types.kind(amount) {
                TyKind::Int { .. } | TyKind::Size { .. } => Answer::builtin(args),
                TyKind::Error(_) | TyKind::Var { .. } => Answer::Unknown,
                _ => Answer::No,
            })
        }
        Row::Parts => {
            let mut parts = Vec::new();
            db.types.each_part(kind, &mut |part| {
                if let Arg::Ty(part) = part {
                    parts.push(part);
                }
            });
            let truths: Vec<_> = parts
                .into_iter()
                .map(|part| solve(db, env, def, args, part).truth())
                .collect();
            Some(Answer::from_truth(all(truths)))
        }
    }
}

/// The one impl for the constructor of `ty` whose trait arguments fit `args`,
/// when its bounds and facts hold.
pub fn from_impls(db: &mut Db, env: Env, def: DefId, args: List<Arg>, ty: TyId) -> Answer {
    let mut fitting = Vec::new();
    let from = env.map(|env| db.def(env).package);
    for impl_def in impls_of(db, def, ty) {
        // Another package does not see one that only this one may have, while
        // an instance finds every impl of the program (spec 6.2.9).
        if db.impl_table().loose.contains(&impl_def) {
            db.solver.local = true;
            if from.is_some_and(|from| from != db.def(impl_def).package) {
                continue;
            }
        }
        if let Some(found) = impls::matched(db, env, impl_def, ty, args) {
            fitting.push((impl_def, found));
        }
    }
    let (impl_def, (impl_args, trait_args)) = match fitting[..] {
        [] => return Answer::No,
        [found] => found,
        _ => return Answer::Unknown,
    };
    let Some(impl_args) = impl_args else { return Answer::Unknown };
    match bounds_hold(db, env, impl_def, impl_args) {
        Some(true) => Answer::Yes(Found {
            source: Source::Impl { def: impl_def, args: impl_args },
            args: trait_args,
        }),
        Some(false) => Answer::No,
        None => Answer::Unknown,
    }
}

fn impls_of(db: &mut Db, def: DefId, ty: TyId) -> Vec<DefId> {
    let Some(head) = impls::head_of(&mut db.types, ty) else { return Vec::new() };
    db.impl_table().of_trait.get(&(def, head)).cloned().unwrap_or_default()
}

/// Whether the arguments `args` satisfy the bounds of the parameters of
/// `owner`, and make its facts true.
pub fn bounds_hold(db: &mut Db, env: Env, owner: DefId, args: List<Arg>) -> Option<bool> {
    let generics = db.generics(owner);
    let subst = Subst::of(owner, args);
    let mut truths = Vec::new();
    for (index, param) in generics.params.iter().enumerate() {
        if let (ParamKind::Type(bounds), Arg::Ty(ty)) = (param.kind, db.types.at(args, index)) {
            truths.push(all_hold(db, env, &subst, bounds, ty));
        }
    }
    for &fact in &generics.facts {
        truths.push(fact_holds(db, env, &subst, fact));
    }
    all(truths)
}

/// Whether `fact` is true for the arguments `subst` gives. Outliving is the
/// borrow checker's to tell.
fn fact_holds(db: &mut Db, env: Env, subst: &Subst, fact: Fact) -> Option<bool> {
    match fact {
        Fact::Bound { assoc, bounds } => {
            let ty = subst.ty(db, env, assoc);
            all_hold(db, env, subst, bounds, ty)
        }
        Fact::Equal { assoc, to } => {
            let (a, b) = (subst.ty(db, env, assoc), subst.ty(db, env, to));
            match Match::new(&mut db.types).ty(a, b) {
                Fit::Yes => Some(true),
                Fit::Maybe => None,
                Fit::No => Some(false),
            }
        }
        Fact::Outlives { .. } => Some(true),
    }
}

/// What is wrong with `fact` for the arguments `subst` gives, when it is not known to
/// be true.
pub fn false_fact(db: &mut Db, env: Env, subst: &Subst, fact: Fact) -> Option<String> {
    let truth = fact_holds(db, env, subst, fact);
    if truth == Some(true) {
        return None;
    }
    Some(match fact {
        Fact::Bound { assoc, bounds } => {
            let ty = subst.ty(db, env, assoc);
            let bounds = subst.bounds(db, env, bounds);
            let unmet = unsatisfied(db, env, bounds, ty)?;
            format!("`{}` is `{}`, which {unmet}", db.show(assoc), db.show(ty))
        }
        Fact::Equal { assoc, to } => {
            let (a, b) = (subst.ty(db, env, assoc), subst.ty(db, env, to));
            if (truth.is_none()) && [a, b].into_iter().any(|ty| db.types.has_error(Arg::Ty(ty))) {
                return None;
            }
            let not = if truth.is_some() { "and not" } else { "which cannot be told to be" };
            format!("`{}` is `{}`, {not} `{}`", db.show(assoc), db.show(a), db.show(b))
        }
        Fact::Outlives { .. } => return None,
    })
}

fn all_hold(db: &mut Db, env: Env, subst: &Subst, bounds: Bounds, ty: TyId) -> Option<bool> {
    let bounds = subst.bounds(db, env, bounds);
    let mut truths = Vec::new();
    for index in 0..bounds.traits.len() {
        let trait_ref = db.types.trait_ref(db.types.at(bounds.traits, index));
        truths.push(satisfies(db, env, trait_ref, ty));
    }
    all(truths)
}

// -------------------------------------------------------------------------
// Associated types

/// Where a name after `T::` is found.
#[derive(Clone, Copy, Debug)]
pub enum Lookup {
    /// What is wanted, the constant `item` of a trait with the arguments `args`.
    Trait {
        args: List<Arg>,
        item: DefId,
    },
    /// A type constant of an inherent impl, which is the last with the arguments that it
    /// has.
    Inherent(TyId, DefId, List<Arg>),
    /// A constant with a value of an inherent impl with the arguments `args`.
    Constant {
        args: List<Arg>,
        item: DefId,
    },
    /// In several traits.
    Many,
    None,
    /// The impls are not known yet, since the question is part of one's
    /// header.
    Busy,
}

/// Which constants a name after `T::` may be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wanted {
    /// Those that are types, which are associated types in a trait.
    Type,
    Value,
}

/// The associated type or the constant `name` of `ty` (spec 6.1.2): of the trait `from`
/// when it is given, and otherwise of the first bound that declares it, or of an impl.
pub fn assoc_named(db: &mut Db, env: Env, ty: TyId, from: Option<TraitRef>, name: Symbol, wanted: Wanted) -> Lookup {
    if let Some(from) = from {
        return match assoc_item(db, from.def, name, wanted) {
            Some(item) => Lookup::Trait { args: from.args, item },
            None => Lookup::None,
        };
    }
    let declared = match db.types.kind(ty) {
        TyKind::Any { traits, .. } => Some(traits),
        _ => bounds_of(db, env, ty).map(|bounds| bounds.traits),
    };
    if let Some(traits) = declared {
        for bound in elaborate(db, env, traits, ty) {
            if let Some(item) = assoc_item(db, bound.def, name, wanted) {
                return Lookup::Trait { args: bound.args, item };
            }
        }
        return Lookup::None;
    }
    let Some(head) = impls::head_of(&mut db.types, ty) else { return Lookup::None };
    let table = db.impl_table();
    if db.impls.is_none() {
        return Lookup::Busy;
    }
    for &impl_def in table.inherent.get(&head).into_iter().flatten() {
        let Some(item) = db.member(impl_def, name, DefKind::Const) else { continue };
        let Some((Some(args), _)) = impls::matched(db, env, impl_def, ty, List::EMPTY) else { continue };
        match (db.const_item(item).kind, wanted) {
            (ConstKind::Type { value: Some(value), .. }, Wanted::Type) => {
                return Lookup::Inherent(Subst::of(impl_def, args).ty(db, env, value), impl_def, args);
            }
            (ConstKind::Value { .. }, Wanted::Value) => return Lookup::Constant { args, item },
            _ => {}
        }
    }
    let mut found = Lookup::None;
    for &impl_def in table.for_head.get(&head).into_iter().flatten() {
        let Some(trait_ref) = db.impl_header(impl_def).trait_ref else { continue };
        let Some(item) = assoc_item(db, trait_ref.def, name, wanted) else { continue };
        let Some(args) = impls::matched_any(db, env, impl_def, ty) else { continue };
        found = match (found, args) {
            (Lookup::None, Some(args)) => Lookup::Trait { args, item },
            _ => return Lookup::Many,
        };
    }
    found
}

/// The constant `name` of the trait `def`, when it is what is wanted.
fn assoc_item(db: &mut Db, def: DefId, name: Symbol, wanted: Wanted) -> Option<DefId> {
    let item = db.member(def, name, DefKind::Const)?;
    // One may name itself in its own bound.
    if db.const_items.running(item) {
        return (wanted == Wanted::Type).then_some(item);
    }
    let kind = db.const_item(item).kind;
    let is_wanted = match wanted {
        Wanted::Type => matches!(kind, ConstKind::Type { .. }),
        Wanted::Value => matches!(kind, ConstKind::Value { .. }),
    };
    is_wanted.then_some(item)
}

/// The type that the associated type `item` stands for in `of`'s
/// implementation of its trait with the arguments `trait_args`. `None` while
/// that is not known.
pub fn project(db: &mut Db, env: Env, of: TyId, trait_args: List<Arg>, item: DefId, args: List<Arg>) -> Option<TyId> {
    let origins = [trait_args, args].into_iter().any(|args| {
        let args = db.types.list(args);
        args.iter().any(|&arg| db.types.has_regions(arg))
    });
    if !db.solver.keeps(env) || origins || db.types.has_regions(Arg::Ty(of)) {
        return project_found(db, env, of, trait_args, item, args);
    }
    let asked = (of, trait_args, item, args);
    if let Some(&(found, guessed)) = db.solver.body.projected.get(&asked) {
        db.solver.guessed |= guessed;
        return found;
    }
    let outer = db.solver.assumed.take();
    let guessed = std::mem::take(&mut db.solver.guessed);
    let found = project_found(db, env, of, trait_args, item, args);
    if db.solver.assumed.is_none() {
        let guessed = db.solver.guessed;
        db.solver.body.projected.insert(asked, (found, guessed));
    }
    db.solver.guessed |= guessed;
    db.solver.assumed = match (outer, db.solver.assumed) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    found
}

fn project_found(db: &mut Db, env: Env, of: TyId, trait_args: List<Arg>, item: DefId, args: List<Arg>) -> Option<TyId> {
    stack::deep(|| {
        let trait_def = db.def(item).parent?;
        // What a `where` says it is, or what a bound fixes it to.
        let own = db.types.intern(TyKind::Assoc { of, trait_args, item, args });
        for fact in facts(db, env) {
            if let Fact::Equal { assoc, to } = fact
                && (db.types.erase(assoc) == db.types.erase(own))
            {
                return Some(to);
            }
        }
        let has_origins = db.types.has_origins(Arg::Ty(own));
        let has_regions = db.types.has_regions(Arg::Ty(own));
        // What a call gives may borrow from what it is given.
        let given = match has_regions {
            true => db.types.origins_in(trait_args),
            false => db.types.erased,
        };
        let declared = match db.types.kind(of) {
            TyKind::Any { traits, .. } => Some(traits),
            _ => bounds_of(db, env, of).map(|bounds| bounds.traits),
        };
        if let Some(traits) = declared {
            let mut is_listed = false;
            for bound in elaborate(db, env, traits, of) {
                let bound = db.types.called_with(bound, given);
                if (bound.def != trait_def) || (Match::new(&mut db.types).args(trait_args, bound.args) != Fit::Yes) {
                    continue;
                }
                is_listed = true;
                let fixed = db.types.list(bound.fixed).iter().find(|(fixed, _)| *fixed == item);
                if let Some(&(_, Arg::Ty(ty))) = fixed {
                    return Some(ty);
                }
            }
            if is_listed {
                return None;
            }
        }
        let mark = db.types.equal.len();
        let answer = solve(db, env, trait_def, trait_args, of);
        db.types.equal.truncate(mark);
        let Answer::Yes(mut found) = answer else { return None };
        // The answer is kept for all that differ in nothing but origins, so its own are those
        // of whichever was asked of first.
        if let Source::Impl { def, args } = found.source
            && (has_origins || db.types.list(args).iter().any(|&arg| db.types.has_origins(arg)))
            && let Some((Some(impl_args), args)) = impls::matched(db, env, def, of, trait_args)
        {
            found = Found {
                source: Source::Impl { def, args: impl_args },
                args,
            };
        }
        match found.source {
            Source::Bound => None,
            // The three call traits give one result.
            Source::Implied { by } => {
                let name = db.def(item).name?.name;
                let item = db.member(by, name, DefKind::Const)?;
                let same = TyKind::Assoc { of, trait_args: found.args, item, args };
                project(db, env, of, found.args, item, args).or_else(|| Some(db.types.intern(same)))
            }
            Source::Builtin => match db.types.kind(of) {
                // `Call` has one constant, the result; the operators of a
                // number give the number's type.
                TyKind::Fn { ret, .. } if has_regions => Some(carried::replace(db, ret, &mut |_| Some(given))),
                TyKind::Fn { ret, .. } => Some(ret),
                TyKind::Closure { id, args } => Some(closures::signature(db, env, id, args).1),
                TyKind::FnDef { def, args } => {
                    let ret = closures::declared(db, env, def, args).1;
                    Some(match has_regions {
                        true => carried::replace(db, ret, &mut |_| Some(given)),
                        false => ret,
                    })
                }
                // `Pattern` has one constant, the type that it is on.
                TyKind::Pattern { base, .. } => Some(base),
                _ => Some(of),
            },
            Source::Impl { def, args: impl_args } => {
                let (value, subst) = given_type(db, (def, impl_args), (trait_def, found.args), of, (item, args))?;
                Some(subst.ty(db, env, value))
            }
        }
    })
}

/// The type that the impl of `trait_ref`'s trait with these arguments gives
/// for the associated type `item` of the trait, as it is written, and what to
/// put in place of the parameters in it.
pub fn given_type(
    db: &mut Db,
    (impl_def, impl_args): (DefId, List<Arg>),
    (trait_def, trait_args): (DefId, List<Arg>),
    of: TyId,
    (item, args): (DefId, List<Arg>),
) -> Option<(TyId, Subst)> {
    let name = db.def(item).name?.name;
    let given = db.member(impl_def, name, DefKind::Const);
    let kind = db.const_item(given.unwrap_or(item)).kind;
    let ConstKind::Type { value: Some(value), .. } = kind else { return None };
    let subst = match given {
        Some(given) => Subst::of(impl_def, impl_args).and(given, args),
        // The trait's own is written with its `Self`.
        None => Subst::of_trait(trait_def, trait_args, of).and(item, args),
    };
    Some((value, subst))
}

// -------------------------------------------------------------------------
// Shared with lowering

/// The bound `type(fn(A): R)`: `Call(struct { A }, Output = R)`, or another call
/// trait as `call` says (spec 6.5.5). `None` when `core` has no such trait.
pub fn call_ref(db: &mut Db, call: CallBy, params: List<TyId>, ret: TyId) -> Option<TraitRef> {
    let def = db.core_def(match call {
        CallBy::Shared => "Call",
        CallBy::Mut => "CallMut",
        CallBy::Move => "CallOnce",
    })?;
    let output = db.interner.intern("Output");
    let item = db.member(def, output, DefKind::Const)?;
    let args = call_args(db, params);
    Some(TraitRef {
        def,
        args,
        fixed: db.types.list_of(&[(item, Arg::Ty(ret))]),
        is_signature: true,
    })
}

/// The argument of the call traits for these parameters: a tuple of them.
pub fn call_args(db: &mut Db, params: List<TyId>) -> List<Arg> {
    let fields: Vec<(Field, TyId)> = db
        .types
        .list(params)
        .iter()
        .enumerate()
        .map(|(index, &ty)| (Field::Index(index as u32), ty))
        .collect();
    let fields = db.types.list_of(&fields);
    let tuple = db.types.intern(TyKind::Record { union: false, fields });
    db.types.list_of(&[Arg::Ty(tuple)])
}

/// The type of the field `name` of `ty`, looking through references (spec
/// 9.7.2), and where it can be used.
pub fn field(db: &mut Db, env: Env, ty: TyId, name: Field) -> Option<(TyId, Vis)> {
    match db.types.kind(ty) {
        TyKind::Ref { to, .. } => field(db, env, to, name),
        TyKind::Record { fields, .. } => {
            let found = db.types.list(fields).iter().find(|(own, _)| *own == name);
            found.map(|&(_, ty)| (ty, Vis::Pub))
        }
        TyKind::Named { def, args } => {
            let fields = db.fields(def);
            let found = fields.fields.iter().find(|field| field.name == name)?;
            Some((Subst::of(def, args).ty(db, env, found.ty), found.vis))
        }
        _ => None,
    }
}

/// The types of the fields of a declared struct or union.
pub fn field_tys(db: &mut Db, env: Env, def: DefId, args: List<Arg>) -> Vec<TyId> {
    let fields = db.fields(def);
    let subst = Subst::of(def, args);
    fields.fields.iter().map(|field| subst.ty(db, env, field.ty)).collect()
}

/// Whether `ty` has a `drop` of its own.
pub fn has_drop(db: &mut Db, ty: TyId) -> bool {
    let TyKind::Named { def, .. } = db.types.kind(ty) else { return false };
    let drop = db.core_def("Drop");
    drop.is_some_and(|drop| impl_for(db, drop, def).is_some())
}

/// Whether some impl of the trait `def` is for the declared type `named`.
pub fn impl_for(db: &mut Db, def: DefId, named: DefId) -> Option<DefId> {
    db.impl_table()
        .of_trait
        .get(&(def, Head::Named(named)))?
        .first()
        .copied()
}
