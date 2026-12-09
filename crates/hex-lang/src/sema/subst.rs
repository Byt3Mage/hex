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
    items,
    poly::{Atom, ComptimeTerm, OpTerm, Poly, Unmapped},
    predicates, traits,
    ty::{
        Arg, Fold, GenericId, List, NotConcrete, PolyId, TraitRef, TyId, TyKind, Types, fold_args, fold_kind,
        fold_trait_ref,
    },
    values,
};
use crate::{
    comptime::ConstError,
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind, Reported},
    mir::instance::{ComptimeExpr, Item},
    resolve::DefId,
    syntax::span::Span,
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
    /// The definition whose parameters the arguments are for, when known
    /// (`of_params`): where an overflow is reported.
    owner: Option<DefId>,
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
        subst.owner = Some(owner);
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

    /// Notes a value that overflowed, reporting it at the definition whose
    /// parameters were given values, and gives the proof.
    fn overflow(&self, db: &mut Db) -> Reported {
        self.overflowed.set(true);
        self.report(db, SemaErrorKind::ValueOverflow)
    }

    /// Reports `kind`, a value the substitution made that is wrong, at the
    /// definition whose parameters were given values, and gives the proof.
    fn report(&self, db: &mut Db, kind: SemaErrorKind) -> Reported {
        let diagnostic = match self.owner {
            Some(owner) => Diagnostic::sema(db.def(owner).file, db.def(owner).name_span, kind),
            None => Diagnostic {
                file: None,
                span: Span::default(),
                kind: DiagnosticKind::Sema(kind),
            },
        };
        self.fail(db, diagnostic)
    }

    /// Says the arguments are for the generic parameters of `owner`, and
    /// its impl's or trait's, where what goes wrong is reported.
    pub fn for_owner(mut self, owner: DefId) -> Subst {
        self.owner = Some(owner);
        self
    }

    /// Notes a value that could not be computed, keeping it with the
    /// database as well, since no use may be there to report it.
    fn fail(&self, db: &mut Db, diagnostic: Diagnostic) -> Reported {
        let reported = db.late_diagnostic(diagnostic.clone());
        let mut failures = self.failures.borrow_mut();
        if !failures.contains(&diagnostic) {
            failures.push(diagnostic);
        }
        reported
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
        let mut apply = Apply { db, subst: &none, bad_value: false, failed: None };
        apply.fold_ty(ty)
    }

    /// `ty` with the parameters replaced.
    pub fn ty(&self, db: &mut Db, ty: TyId) -> TyId {
        if self.is_empty() {
            return ty;
        }
        let mut apply = Apply { db, subst: self, bad_value: false, failed: None };
        apply.fold_ty(ty)
    }

    pub fn trait_ref(&self, db: &mut Db, trait_ref: TraitRef) -> TraitRef {
        if self.is_empty() {
            return trait_ref;
        }
        let mut apply = Apply { db, subst: self, bad_value: false, failed: None };
        let out = fold_trait_ref(trait_ref, &mut apply);
        // A trait's own value arguments are not inside any type.
        if apply.bad_value && apply.failed.is_none() {
            let _ = self.overflow(db);
        }
        out
    }

    pub fn arg(&self, db: &mut Db, arg: Arg) -> Arg {
        let mut apply = Apply { db, subst: self, bad_value: false, failed: None };
        let out = match arg {
            Arg::Ty(ty) => Arg::Ty(apply.fold_ty(ty)),
            Arg::Value(value) => Arg::Value(apply.fold_value(value)),
        };
        if apply.bad_value && apply.failed.is_none() {
            let _ = self.overflow(db);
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
    /// The proof for a value that could not be computed, reported where
    /// it is written: what the type that held it is made from, rather
    /// than an overflow.
    failed: Option<Reported>,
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
                // Type lowering gives a type parameter a type always, the
                // error type when what is written is not one.
                Some(Arg::Value(_)) => {
                    let what = "a type parameter is given a value";
                    let reported = self.db.internal_error(Diagnostic::internal(None, what));
                    self.db.types.error(reported)
                }
                None => ty,
            };
        }
        // `bad_value` tracks this type's own values; the outer type's flag
        // is put back afterwards.
        let outer = std::mem::replace(&mut self.bad_value, false);
        let folded = fold_kind(kind, self);
        let bad = std::mem::replace(&mut self.bad_value, outer);
        if bad {
            let reported = match self.failed {
                Some(reported) => reported,
                None => self.subst.overflow(self.db),
            };
            return self.db.types.error(reported);
        }
        if let Some(reported) = self.misplaced_value(folded) {
            return self.db.types.error(reported);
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
            let _ = self.db.late_diagnostic(failed);
        }
        self.db.types.intern(folded)
    }

    /// The value with this substitution's values put in for parameters,
    /// at any depth, and each comptime term computed with its arguments
    /// substituted (see `comptime_value`).
    fn fold_value(&mut self, value: PolyId) -> PolyId {
        let poly = self.db.types.poly(value).clone();
        let subst = self.subst;
        let mapped = poly.map_atoms(&mut |atom| match atom {
            Atom::Param(param) => Ok(match subst.get(*param) {
                Some(Arg::Value(arg)) => Some(self.db.types.poly(arg).clone()),
                _ => None,
            }),
            Atom::Comptime(term) => self.comptime_term(term).map(Some).ok_or(()),
            Atom::Op(_) | Atom::Static(_) | Atom::Error(_) => Ok(None),
        });
        match mapped {
            Ok(mapped) => self.db.types.intern_poly(mapped),
            Err(failure) => {
                // An overflow outside any opaque term is reported by the
                // caller, which knows where the arguments were written; a
                // comptime term's failure is kept with the database.
                if let Unmapped::Op { term, lhs, rhs } = failure
                    && let Some(diagnostic) = value_failed(self.db, &term, &lhs, &rhs)
                {
                    self.failed = Some(self.subst.fail(self.db, diagnostic));
                }
                self.bad_value = true;
                value
            }
        }
    }
}

/// The error for the opaque term `term`, such as `N / D`, that cannot be
/// computed with its operands `lhs` and `rhs`, at the place it is written:
/// `None` for a term with no place.
pub fn value_failed(db: &mut Db, term: &OpTerm, lhs: &Poly, rhs: &Poly) -> Option<Diagnostic> {
    let (file, span) = term.at?;
    let what = db.sources.get(file).text[span.range()].to_string();
    let (lhs, rhs) = (
        crate::sema::display::show_poly(db, lhs),
        crate::sema::display::show_poly(db, rhs),
    );
    let computed = format!("{lhs} {} {rhs}", term.op.symbol());
    let kind = SemaErrorKind::ValueFailed { what, computed, reason: term.op.failure() };
    Some(Diagnostic::sema(file, span, kind))
}

impl Apply<'_> {
    /// The proof for a value known in `kind` that is not a value of the
    /// type where it is used (spec 5.4.5): an array's length that is not
    /// a non-negative `int`, or an argument that is not a value of its
    /// parameter's type. `None` when every value known is one.
    fn misplaced_value(&mut self, kind: TyKind) -> Option<Reported> {
        let (def, args) = match kind {
            TyKind::Array(_, len) => {
                let value = self.db.types.poly(len).as_constant()?;
                if values::LENGTH.holds(value) {
                    return None;
                }
                return Some(self.subst.report(self.db, SemaErrorKind::NegativeLength { value }));
            }
            TyKind::Named { def, args } | TyKind::Call { def, args } => (def, args),
            _ => return None,
        };
        for index in 0..args.len() {
            let Arg::Value(value) = self.db.types.at(args, index) else { continue };
            let Some(value) = self.db.types.poly(value).as_constant() else { continue };
            let Some(ty) = items::param_type(self.db, GenericId { owner: def, index: index as u32 }) else {
                continue;
            };
            if self.db.types.mentions_params(ty) {
                continue;
            }
            if let Some((value, ty)) = values::mismatch(self.db, value, ty) {
                return Some(self.subst.report(self.db, SemaErrorKind::NotAValueOf { value, ty }));
            }
        }
        None
    }

    /// A comptime argument computed from generic parameters, with this
    /// substitution applied to its arguments (see `comptime_value`).
    /// `None` when computing it fails; the error is kept with the
    /// database.
    fn comptime_term(&mut self, term: &ComptimeTerm) -> Option<Poly> {
        let args = fold_args(term.args, self);
        match comptime_value(self.db, term.key, args) {
            Ok(value) => Some(value),
            Err(failure) => {
                if let Some(diagnostic) = failure {
                    self.failed = Some(self.subst.fail(self.db, diagnostic));
                }
                None
            }
        }
    }
}

/// The comptime expression `key` computed with `args`: still a term while
/// they mention generic parameters or inference variables, and its value
/// once they are concrete. The error is the diagnostic for a computation
/// that fails, or `None` for one already reported.
pub fn comptime_value(db: &mut Db, key: ComptimeExpr, args: List<Arg>) -> Result<Poly, Option<Diagnostic>> {
    match db.types.concrete(args) {
        Ok(()) => {}
        Err(NotConcrete::Open) => return Ok(Poly::comptime(super::comptime_form::term(db, key, args))),
        Err(NotConcrete::Erroneous(_)) => return Err(None),
    }
    match crate::comptime::evaluate(db, Item::Comptime(key), args)
        .as_ref()
        .clone()
    {
        Ok(value) => Ok(db.as_argument(value)),
        Err(ConstError::Error(diagnostic)) => Err(Some(diagnostic)),
        Err(ConstError::Reported(_)) => Err(None),
        Err(ConstError::Cycle) => {
            let file = db.def(key.owner).file;
            let span = db.file_ast(file).ast[key.expr].span;
            let kind = crate::comptime::errors::ComptimeErrorKind::ConstCycle;
            Err(Some(Diagnostic::comptime(file, span, kind)))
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
