//! Types that are not known yet, and unification. Each unknown is a
//! `TyKind::Var` or a `Value::var` with an entry here, which holds what it was
//! found to be. What is found can be taken back to try something out
//! (`Checker::probe`).

use std::rc::Rc;

use hex_syntax::{
    fx::{HashMap, HashSet},
    list::List,
    stack,
};

use super::{Checker, goals::GoalKind};
use crate::types::{
    subst::same_constructor,
    ty::{Arg, Fold, Origin, TyId, TyKind, Types, ValueId, VarClass, fold_kind},
    value::{Atom, Place, Value},
};

/// An unknown type.
struct Unknown {
    found: Option<TyId>,
    class: VarClass,
}

#[derive(Default)]
pub struct Table {
    tys: Vec<Unknown>,
    values: Vec<Option<ValueId>>,
    /// What was found, in order, to be taken back.
    log: Vec<Found>,
}

/// An unknown that was found.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Found {
    Ty(u32),
    Value(u32),
}

impl Table {
    fn is_open(&self, unknown: Found) -> bool {
        match unknown {
            Found::Ty(var) => self.tys[var as usize].found.is_none(),
            Found::Value(var) => self.values[var as usize].is_none(),
        }
    }

    /// How much was found so far, for `found_since`.
    pub fn found(&self) -> usize {
        self.log.len()
    }

    /// The unknown types found after the first `count` things.
    pub fn found_since(&self, count: usize) -> Vec<u32> {
        let found = self.log[count..].iter().filter_map(|found| match found {
            Found::Ty(var) => Some(*var),
            Found::Value(_) => None,
        });
        found.collect()
    }

    fn undo(&mut self, to: usize) {
        for found in self.log.drain(to..) {
            match found {
                Found::Ty(var) => self.tys[var as usize].found = None,
                Found::Value(var) => self.values[var as usize] = None,
            }
        }
    }
}

impl Checker<'_> {
    pub fn fresh(&mut self) -> TyId {
        self.fresh_of(VarClass::Any)
    }

    pub fn fresh_of(&mut self, class: VarClass) -> TyId {
        let id = self.table.tys.len() as u32;
        self.table.tys.push(Unknown { found: None, class });
        self.db.types.intern(TyKind::Var { id, class })
    }

    pub fn fresh_value(&mut self) -> ValueId {
        let id = self.table.values.len() as u32;
        self.table.values.push(None);
        self.db.types.intern_value(Value::var(id))
    }

    /// The type with what is known of it on the outside, though not of its
    /// parts.
    pub fn shallow(&self, mut ty: TyId) -> TyId {
        while let TyKind::Var { id, .. } = self.db.types.kind(ty)
            && let Some(found) = self.table.tys[id as usize].found
        {
            ty = found;
        }
        ty
    }

    pub fn kind(&self, ty: TyId) -> TyKind {
        self.db.types.kind(self.shallow(ty))
    }

    /// The type with everything known put in.
    pub fn resolve(&mut self, ty: TyId) -> TyId {
        if !self.db.types.has_vars(Arg::Ty(ty)) {
            return ty;
        }
        let at = Place(self.file, self.at);
        Resolve::new(&mut self.db.types, &self.table, &mut self.inside, at).fold_ty(ty)
    }

    pub fn resolve_arg(&mut self, arg: Arg) -> Arg {
        if !self.db.types.has_vars(arg) {
            return arg;
        }
        let at = Place(self.file, self.at);
        Resolve::new(&mut self.db.types, &self.table, &mut self.inside, at).fold_arg(arg)
    }

    pub fn resolve_args(&mut self, args: List<Arg>) -> List<Arg> {
        let args: Vec<Arg> = self.db.types.list(args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.resolve_arg(arg)).collect();
        self.db.types.list_of(&args)
    }

    pub fn show(&mut self, ty: TyId) -> String {
        let ty = self.resolve(ty);
        self.db.show(ty)
    }

    /// Runs `f`, and forgets everything it found out.
    pub fn probe<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let (log, goals, asked) = (self.table.log.len(), self.goals.len(), self.after.asked.len());
        let probing = std::mem::replace(&mut self.probing, true);
        let result = f(self);
        self.probing = probing;
        self.table.undo(log);
        self.goals.truncate(goals);
        self.after.asked.truncate(asked);
        result
    }

    /// Makes the two types one if they can be, and otherwise changes nothing.
    pub fn unify(&mut self, a: TyId, b: TyId) -> bool {
        let (log, goals) = (self.table.log.len(), self.goals.len());
        let same = self.equate(a, b);
        if !same {
            self.table.undo(log);
            self.goals.truncate(goals);
        }
        same
    }

    pub fn unify_args(&mut self, a: List<Arg>, b: List<Arg>) -> bool {
        let (log, goals) = (self.table.log.len(), self.goals.len());
        let same = (a.len() == b.len())
            && (0..a.len()).all(|index| {
                let (a, b) = (self.db.types.at(a, index), self.db.types.at(b, index));
                self.equate_args(a, b)
            });
        if !same {
            self.table.undo(log);
            self.goals.truncate(goals);
        }
        same
    }

    fn equate(&mut self, a: TyId, b: TyId) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return true;
        }
        let (x, y) = (self.db.types.kind(a), self.db.types.kind(b));
        match (x, y) {
            // The older of two stays, so that finding what an unknown is takes
            // few steps.
            (TyKind::Var { id, class }, TyKind::Var { id: other, class: own }) if class == own => match id < other {
                true => self.learn(other, a),
                false => self.learn(id, b),
            },
            // The more is known of an unknown, the longer it stays.
            (TyKind::Var { id, class: VarClass::Any }, _) => self.learn(id, b),
            (_, TyKind::Var { id, class: VarClass::Any }) => self.learn(id, a),
            // An unknown with an error is no longer looked for.
            (TyKind::Var { id, .. }, TyKind::Error(_)) => self.learn(id, b),
            (TyKind::Error(_), TyKind::Var { id, .. }) => self.learn(id, a),
            (TyKind::Error(_), _) | (_, TyKind::Error(_)) => true,
            (TyKind::Var { id, class }, _) => is_of(class, y) && self.learn(id, b),
            (_, TyKind::Var { id, class }) => is_of(class, x) && self.learn(id, a),
            // What is known by now may make one range of two, or none.
            (TyKind::Pattern { .. }, TyKind::Pattern { .. })
                if self.db.types.has_vars(Arg::Ty(a)) || self.db.types.has_vars(Arg::Ty(b)) =>
            {
                let (a, b) = (self.resolve(a), self.resolve(b));
                (a == b) || self.equate_parts(self.db.types.kind(a), self.db.types.kind(b))
            }
            _ => self.equate_parts(x, y),
        }
    }

    /// Makes the parts of two types one, whose constructors must be the same.
    fn equate_parts(&mut self, x: TyKind, y: TyKind) -> bool {
        let same = match (x, y) {
            (TyKind::Assoc { item: x, .. }, TyKind::Assoc { item: y, .. }) => x == y,
            (TyKind::Call { def: x, .. }, TyKind::Call { def: y, .. }) => x == y,
            _ => same_constructor(&self.db.types, x, y),
        };
        if !same {
            return false;
        }
        let (mut lefts, mut rights) = (Vec::new(), Vec::new());
        self.db.types.each_part(x, &mut |part| lefts.push(part));
        self.db.types.each_part(y, &mut |part| rights.push(part));
        let mut pairs = lefts.iter().zip(&rights);
        (lefts.len() == rights.len()) && pairs.all(|(&a, &b)| stack::deep(|| self.equate_args(a, b)))
    }

    fn equate_args(&mut self, a: Arg, b: Arg) -> bool {
        match (a, b) {
            (Arg::Ty(a), Arg::Ty(b)) => self.equate(a, b),
            (Arg::Value(a), Arg::Value(b)) => self.equate_values(a, b),
            // The borrow checker compares origins.
            (Arg::Origin(_), Arg::Origin(_)) => true,
            _ => false,
        }
    }

    pub fn equate_values(&mut self, a: ValueId, b: ValueId) -> bool {
        let (a, b) = match (self.resolve_arg(Arg::Value(a)), self.resolve_arg(Arg::Value(b))) {
            (Arg::Value(a), Arg::Value(b)) => (a, b),
            _ => return false,
        };
        if a == b {
            return true;
        }
        for (var, other) in [(a, b), (b, a)] {
            if let Some(var) = self.db.types.value(var).as_var()
                && !self.db.types.has_vars(Arg::Value(other))
            {
                self.table.values[var as usize] = Some(other);
                self.table.log.push(Found::Value(var));
                return true;
            }
        }
        if let (Some(var), Some(_)) = (self.db.types.value(a).as_var(), self.db.types.value(b).as_var()) {
            self.table.values[var as usize] = Some(b);
            self.table.log.push(Found::Value(var));
            return true;
        }
        let open = self.db.types.has_vars(Arg::Value(a)) || self.db.types.has_vars(Arg::Value(b));
        if open {
            // Nothing is solved through arithmetic (spec 7.2.2), so this waits
            // until something else tells what is in them.
            self.goal(GoalKind::Values(a, b), self.at);
        }
        open
    }

    /// The unknown `var` is `ty`, unless `ty` holds it.
    fn learn(&mut self, var: u32, ty: TyId) -> bool {
        let whole = self.resolve(ty);
        if holds_var(&self.db.types, whole, var, &mut HashSet::default()) {
            return false;
        }
        self.table.tys[var as usize].found = Some(ty);
        self.table.log.push(Found::Ty(var));
        true
    }

    /// The numbers whose types nothing has told yet.
    pub fn open_numbers(&mut self) -> Vec<TyId> {
        let unknowns = self.table.tys.iter().enumerate();
        let open: Vec<TyKind> = unknowns
            .filter(|(_, unknown)| unknown.found.is_none() && (unknown.class != VarClass::Any))
            .map(|(id, unknown)| TyKind::Var { id: id as u32, class: unknown.class })
            .collect();
        open.into_iter().map(|kind| self.db.types.intern(kind)).collect()
    }

    /// The type that a number whose type nothing tells has (spec 7.2.4).
    pub fn default_number(&mut self, class: VarClass) -> TyId {
        self.db.types.intern(match class {
            VarClass::Float => TyKind::Float { bits: 64 },
            VarClass::Int | VarClass::Any => TyKind::Int { signed: true, bits: 32 },
        })
    }

    /// Gives a number whose type is not known its default.
    pub fn settle_number(&mut self, ty: TyId) -> TyId {
        let ty = self.shallow(ty);
        if let TyKind::Var {
            class: class @ (VarClass::Int | VarClass::Float), ..
        } = self.db.types.kind(ty)
        {
            let default = self.default_number(class);
            self.unify(ty, default);
        }
        self.shallow(ty)
    }
}

fn is_of(class: VarClass, kind: TyKind) -> bool {
    match class {
        VarClass::Any => true,
        VarClass::Int => matches!(
            kind,
            TyKind::Int { .. } | TyKind::Size { .. } | TyKind::Var { class: VarClass::Int, .. }
        ),
        VarClass::Float => matches!(kind, TyKind::Float { .. } | TyKind::Var { class: VarClass::Float, .. }),
    }
}

/// `seen` has the types that do not, since one type can be in another many
/// times.
fn holds_var(types: &Types, ty: TyId, var: u32, seen: &mut HashSet<TyId>) -> bool {
    if !types.has_vars(Arg::Ty(ty)) || !seen.insert(ty) {
        return false;
    }
    let kind = types.kind(ty);
    if let TyKind::Var { id, .. } = kind {
        return id == var;
    }
    let mut found = false;
    types.each_ty_part(kind, &mut |part| {
        found = found || stack::deep(|| holds_var(types, part, var, seen));
    });
    found
}

/// The unknowns in each type that was looked through, so that one in which
/// nothing was found since is not looked through again.
#[derive(Default)]
pub struct Inside {
    /// `None` for a type with too many to list.
    of: HashMap<TyId, Option<Rc<[Found]>>>,
}

/// How many unknowns in a type are listed.
const MOST_LISTED: usize = 8;

impl Inside {
    fn get(&mut self, types: &Types, ty: TyId) -> Option<Rc<[Found]>> {
        if let Some(known) = self.of.get(&ty) {
            return known.clone();
        }
        let mut parts: Vec<Arg> = Vec::new();
        types.each_part(types.kind(ty), &mut |part| {
            if types.has_vars(part) {
                parts.push(part);
            }
        });
        let mut found: Option<Vec<Found>> = Some(Vec::new());
        let add = |found: &mut Option<Vec<Found>>, more: Option<&[Found]>| match (found.as_mut(), more) {
            (Some(list), Some(more)) => {
                for unknown in more {
                    if !list.contains(unknown) {
                        list.push(*unknown);
                    }
                }
                if list.len() > MOST_LISTED {
                    *found = None;
                }
            }
            _ => *found = None,
        };
        if let TyKind::Var { id, .. } = types.kind(ty) {
            add(&mut found, Some(&[Found::Ty(id)]));
        }
        for part in parts {
            match part {
                Arg::Ty(part) => {
                    let inside = stack::deep(|| self.get(types, part));
                    add(&mut found, inside.as_deref());
                }
                Arg::Value(value) => match types.value(value).as_var() {
                    Some(var) => add(&mut found, Some(&[Found::Value(var)])),
                    None => add(&mut found, None),
                },
                Arg::Origin(_) => {}
            }
        }
        let found: Option<Rc<[Found]>> = found.map(Rc::from);
        self.of.insert(ty, found.clone());
        found
    }
}

pub struct Resolve<'a> {
    types: &'a mut Types,
    table: &'a Table,
    inside: &'a mut Inside,
    at: Place,
    /// The types done so far, since one can be in another many times.
    done: HashMap<TyId, TyId>,
}

impl<'a> Resolve<'a> {
    pub fn new(types: &'a mut Types, table: &'a Table, inside: &'a mut Inside, at: Place) -> Resolve<'a> {
        Resolve { types, table, inside, at, done: HashMap::default() }
    }
}

impl Fold for Resolve<'_> {
    fn types(&mut self) -> &mut Types {
        self.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        if !self.types.has_vars(Arg::Ty(ty)) {
            return ty;
        }
        let kind = self.types.kind(ty);
        if let TyKind::Var { id, .. } = kind {
            return match self.table.tys[id as usize].found {
                Some(found) => self.fold_ty(found),
                None => ty,
            };
        }
        if let Some(&done) = self.done.get(&ty) {
            return done;
        }
        // One in which nothing is found stays as it is.
        if let Some(inside) = self.inside.get(self.types, ty)
            && inside.iter().all(|&unknown| self.table.is_open(unknown))
        {
            return ty;
        }
        let kind = fold_kind(self, kind);
        let done = self.types.intern(kind);
        self.done.insert(ty, done);
        done
    }

    fn fold_value(&mut self, id: ValueId) -> ValueId {
        if !self.types.has_vars(Arg::Value(id)) {
            return id;
        }
        let types = &*self.types;
        let value = types.value(id);
        let result = value.map(self.at, &mut |atom| match *atom {
            Atom::Var(var) => {
                let mut found = self.table.values[var as usize]?;
                while let Some(var) = types.value(found).as_var()
                    && let Some(next) = self.table.values[var as usize]
                {
                    found = next;
                }
                Some(types.value(found).clone())
            }
            _ => None,
        });
        match result {
            Ok(value) => self.types.intern_value(value),
            Err(_) => id,
        }
    }

    fn fold_origin(&mut self, origin: Origin) -> Origin {
        origin
    }
}
