//! Substitution: replacing generic parameters with the arguments a use
//! supplies. Checking `List(int)` against `struct List(T: type)`, matching an
//! impl, and calling a generic function all read a declaration written in
//! terms of its parameters and need it in terms of the arguments.
//!
//! After substitution, an associated type whose base became a concrete
//! type is replaced by the type the impl gives it: `T::Output` with
//! `T := ?int` becomes `int`, through `impl<T> Try for ?T`. Likewise a type
//! function whose arguments became concrete runs, a comptime argument
//! computed from generic parameters is computed, and a struct or union
//! whose arguments became concrete has its `where` predicates checked.
//! What fails there has no use to report it at, so it is kept with the
//! database (`Db::late_diagnostic`), at the place it is written.

use std::cell::{Cell, RefCell};

use super::{
    errors::SemaErrorKind,
    poly::{Atom, ComptimeTerm, Poly, PolyOp},
    predicates, traits,
    ty::{Arg, Fold, GenericId, List, PolyId, TraitRef, TyId, TyKind, Types, fold_args, fold_kind, fold_trait_ref},
};
use crate::{
    comptime::ConstError,
    db::Db,
    diagnostics::Diagnostic,
    mir::instance::{Instance, Item},
    resolve::DefId,
};

/// The arguments given for some generic parameters. Parameters without an
/// entry are left as they are.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Subst {
    /// A handful of entries at most, so a list is simpler than a map and
    /// just as fast.
    pairs: Vec<(GenericId, Arg)>,
    /// Set when a substituted length or value overflowed 64 bits, as
    /// `[T; N * N]` can with a large `N`, or could not be computed. The
    /// type that held it becomes the error type, and the caller, which
    /// knows where the arguments were written, reports `ValueOverflow`
    /// there unless `failures` says more.
    overflowed: Cell<bool>,
    /// What went wrong computing values in this substitution, each
    /// reported where it is written: an opaque term such as `N / D` that
    /// cannot be computed, or a comptime argument whose computation fails.
    failures: RefCell<Vec<Diagnostic>>,
}

impl Subst {
    pub fn new() -> Subst {
        Subst::default()
    }

    /// The substitution giving the generic parameters of `owner`, in
    /// order, the values `args`: what turns a declared struct's fields into
    /// those of `owner(args)`.
    pub fn of_params(types: &Types, owner: DefId, args: List<Arg>) -> Subst {
        let mut subst = Subst::new();
        for (index, &arg) in types.list(args).iter().enumerate() {
            subst.insert(GenericId { owner, index: index as u32 }, arg);
        }
        subst
    }

    /// Sets the argument for `param`, replacing any earlier one.
    pub fn insert(&mut self, param: GenericId, arg: Arg) {
        match self.pairs.iter_mut().find(|(p, _)| *p == param) {
            Some(pair) => pair.1 = arg,
            None => self.pairs.push((param, arg)),
        }
    }

    pub fn get(&self, param: GenericId) -> Option<Arg> {
        self.pairs.iter().find(|(p, _)| *p == param).map(|&(_, arg)| arg)
    }

    pub fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }

    /// Whether any substitution so far overflowed; see `overflowed`.
    pub fn overflowed(&self) -> bool {
        self.overflowed.get()
    }

    /// The values that could not be computed so far; see `failures`.
    pub fn failures(&self) -> Vec<Diagnostic> {
        self.failures.borrow().clone()
    }

    /// Notes a value that could not be computed, keeping it with the
    /// database as well, since no use may be there to report it.
    fn fail(&self, db: &mut Db, diagnostic: Diagnostic) {
        db.late_diagnostic(diagnostic.clone());
        let mut failures = self.failures.borrow_mut();
        if !failures.contains(&diagnostic) {
            failures.push(diagnostic);
        }
    }

    /// `ty` with every associated type and type function whose parts are
    /// known resolved, as substituting resolves them, and nothing replaced.
    /// The checker's types settle in any order, so `Self::Item` of a
    /// method may be written down before `Self` is known.
    pub fn normalize(db: &mut Db, ty: TyId) -> TyId {
        if !db.types.mentions_params(ty) {
            return ty;
        }
        let none = Subst::new();
        let mut apply = Apply { db, subst: &none, bad_value: false };
        apply.fold_ty(ty)
    }

    /// `ty` with the parameters replaced.
    pub fn ty(&self, db: &mut Db, ty: TyId) -> TyId {
        if self.is_empty() {
            return ty;
        }
        let mut apply = Apply { db, subst: self, bad_value: false };
        apply.fold_ty(ty)
    }

    pub fn trait_ref(&self, db: &mut Db, trait_ref: TraitRef) -> TraitRef {
        if self.is_empty() {
            return trait_ref;
        }
        let mut apply = Apply { db, subst: self, bad_value: false };
        let out = fold_trait_ref(trait_ref, &mut apply);
        // A trait's own value arguments are not inside any type.
        if apply.bad_value {
            self.overflowed.set(true);
        }
        out
    }

    pub fn arg(&self, db: &mut Db, arg: Arg) -> Arg {
        let mut apply = Apply { db, subst: self, bad_value: false };
        let out = match arg {
            Arg::Ty(ty) => Arg::Ty(apply.fold_ty(ty)),
            Arg::Value(value) => Arg::Value(apply.fold_value(value)),
        };
        if apply.bad_value {
            self.overflowed.set(true);
        }
        out
    }
}

/// The fold that performs a substitution.
struct Apply<'a> {
    db: &'a mut Db,
    subst: &'a Subst,
    /// Whether a value directly inside the type being rebuilt overflowed.
    bad_value: bool,
}

impl Fold for Apply<'_> {
    fn types(&mut self) -> &mut Types {
        &mut self.db.types
    }

    fn fold_ty(&mut self, ty: TyId) -> TyId {
        let kind = self.db.types.kind(ty);
        if let TyKind::Param(param) = kind {
            return match self.subst.get(param) {
                Some(Arg::Ty(arg)) => arg,
                // A value given for a type parameter was reported where
                // the argument was written.
                Some(Arg::Value(_)) => TyId::ERROR,
                None => ty,
            };
        }
        // `bad_value` tracks this type's own values; the outer type's flag
        // is put back afterwards.
        let outer = std::mem::replace(&mut self.bad_value, false);
        let folded = fold_kind(kind, self);
        let bad = std::mem::replace(&mut self.bad_value, outer);
        if bad {
            self.subst.overflowed.set(true);
            return TyId::ERROR;
        }
        if let TyKind::Assoc { of, args, item } = folded {
            // Resolve the associated type now that its base may be known.
            if let Some(found) = traits::assoc_of(self.db, of, args, item) {
                return found;
            }
        }
        if let TyKind::Call { def, args } = folded {
            // Run the type function now that its arguments may be known.
            if let Some(found) = self.db.type_call(def, args) {
                return found;
            }
        }
        if let TyKind::Named { def, args } = folded
            && let Some(failed) = predicates::check(self.db, def, args, None)
        {
            self.db.late_diagnostic(failed);
        }
        self.db.types.intern(folded)
    }

    fn fold_value(&mut self, value: PolyId) -> PolyId {
        let types = &self.db.types;
        let subst = self.subst;
        let value_of = |param| match subst.get(param) {
            Some(Arg::Value(arg)) => Some(types.poly(arg).clone()),
            _ => None,
        };
        let Some(replaced) = types.poly(value).subst(value_of) else {
            self.report_failure(value);
            self.bad_value = true;
            return value;
        };
        let mut failed = false;
        let computed = replaced.map_atoms(&mut |atom| match atom {
            Atom::Comptime(term) => {
                let computed = self.comptime_term(term);
                failed |= computed.is_none();
                computed
            }
            _ => None,
        });
        match computed {
            Some(computed) if !failed => self.db.types.intern_poly(computed),
            _ => {
                self.bad_value = true;
                value
            }
        }
    }
}

impl Apply<'_> {
    /// Reports the opaque term of `value` that cannot be computed with
    /// this substitution, such as `N / D` with `D := 0`, where it is
    /// written. An overflow outside any opaque term is reported by the
    /// caller, which knows where the arguments were written.
    fn report_failure(&mut self, value: PolyId) {
        let types = &self.db.types;
        let subst = self.subst;
        let value_of = |param| match subst.get(param) {
            Some(Arg::Value(arg)) => Some(types.poly(arg).clone()),
            _ => None,
        };
        let Some((term, lhs, rhs)) = types.poly(value).failing_op(value_of) else { return };
        let Some((file, span)) = term.at else { return };
        let what = self.db.sources.get(file).text[span.range()].to_string();
        let (lhs, rhs) = (
            crate::sema::display::show_poly(self.db, &lhs),
            crate::sema::display::show_poly(self.db, &rhs),
        );
        let computed = format!("{lhs} {} {rhs}", term.op.symbol());
        let reason = match term.op {
            PolyOp::Div | PolyOp::Rem => "divides by zero or overflows",
            PolyOp::Shl | PolyOp::Shr => "shifts by an amount outside 0 to 63",
            PolyOp::BitAnd | PolyOp::BitOr | PolyOp::BitXor => "overflows",
        };
        let kind = SemaErrorKind::ValueFailed { what, computed, reason };
        self.subst.fail(self.db, Diagnostic::sema(file, span, kind));
    }

    /// A comptime argument computed from generic parameters, with this
    /// substitution applied to its arguments: still a term while they
    /// depend on parameters, and its value once they are concrete. `None`
    /// when computing it fails; the error is kept with the database.
    fn comptime_term(&mut self, term: &ComptimeTerm) -> Option<Poly> {
        let args = fold_args(term.args, self);
        let params = params_of(self.db, self.db.types.list(args));
        if !params.is_empty() {
            return Some(Poly::comptime(ComptimeTerm {
                key: term.key,
                args,
                params: params.into(),
            }));
        }
        let id = self
            .db
            .instances
            .intern(Instance { item: Item::Comptime(term.key), args });
        match self.db.const_eval(id).as_ref().clone() {
            Ok(value) => Some(self.db.as_argument(value)),
            Err(ConstError::Error(diagnostic)) => {
                self.subst.fail(self.db, diagnostic);
                None
            }
            Err(ConstError::Reported | ConstError::Cycle) => None,
        }
    }
}

/// The generic parameters `args` mention, each once.
pub fn params_of(db: &Db, args: &[Arg]) -> Vec<GenericId> {
    let mut found = Vec::new();
    for &arg in args {
        collect_params(&db.types, arg, &mut found);
    }
    found
}

/// Adds the generic parameters `arg` mentions to `found`, each once.
fn collect_params(types: &Types, arg: Arg, found: &mut Vec<GenericId>) {
    match arg {
        Arg::Ty(ty) => match types.kind(ty) {
            TyKind::Param(param) => {
                if !found.contains(&param) {
                    found.push(param);
                }
            }
            kind => types.each_part(kind, &mut |part| collect_params(types, part, found)),
        },
        Arg::Value(value) => {
            let mentioned = RefCell::new(Vec::new());
            types.poly(value).mentions(&|param| {
                mentioned.borrow_mut().push(param);
                false
            });
            for param in mentioned.into_inner() {
                if !found.contains(&param) {
                    found.push(param);
                }
            }
        }
    }
}
