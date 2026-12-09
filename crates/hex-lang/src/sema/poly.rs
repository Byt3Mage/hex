//! Integer polynomials over generic parameters, used for array lengths and
//! const-generic arguments such as the `N + M` in `[T; N + M]`.
//!
//! A `Poly` is kept in one canonical form, so two polynomials are equal
//! exactly when their `Poly` values are equal. That is what lets
//! `[T; N + M]` and `[T; M + N]` be the same type: both normalise to the
//! same terms, and the type interner sees one `TyKind`.
//!
//! Canonical form: a sorted list of terms, each a coefficient times a
//! product of atoms (a monomial). An atom is a generic parameter, or an
//! opaque term: an operation polynomials cannot express, such as `N / 2`,
//! kept whole with its operands and compared by its structure. Monomials
//! are sorted lists of atoms, a constant is the term with the empty
//! monomial, and no term has a zero coefficient. An opaque term is only
//! made when an operand mentions a parameter; on constants the operation
//! is done at once. Values are exact: integers of any of the language's integer types fit,
//! and the place a value is used checks it is a value of its type there
//! (`sema::values`). Arithmetic beyond `i128`, division by zero, and a
//! shift amount outside 0 to 63 give `None`, and the caller reports it.
//!
//! A comptime argument that is computed from generic parameters, such as
//! the `size(T)` in `zeros(size(T))`, is an atom too: the expression with
//! the arguments it is computed with, computed once they are concrete
//! (see `subst`), and compared by what it computes (`ComptimeTerm`).
//!
//! A value that could not be worked out is the error value
//! (`Poly::error`), which carries the proof that its error is reported, as
//! the error type does. It is never part of arithmetic: every operation
//! with it as an operand gives it back, so a polynomial holding it is the
//! error value alone.

use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
    rc::Rc,
};

use super::ty::{Arg, GenericId, List};
use crate::{
    comptime::statics::StaticId, diagnostics::Reported, mir::instance::ComptimeExpr, source::FileId, syntax::span::Span,
};

/// One factor of a monomial.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Atom {
    Param(GenericId),
    /// An operation on polynomials kept as it is written.
    Op(Rc<OpTerm>),
    /// A value computed at compile time that is not a number, such as a
    /// `&str` or a `&TypeInfo` passed to a comptime parameter. It is only
    /// ever a whole argument, never part of arithmetic.
    Static(StaticId),
    /// A comptime argument that depends on generic parameters, not
    /// computed yet.
    Comptime(Rc<ComptimeTerm>),
    /// The error value: only ever a whole polynomial (see the module doc).
    Error(Reported),
}

/// An opaque term: `lhs op rhs`. `at` is where it is written, so a term
/// that fails once its operands are known is reported there; it plays no
/// part in comparing terms, which compare by how they are written.
#[derive(Clone, Debug)]
pub struct OpTerm {
    pub op: PolyOp,
    pub lhs: Poly,
    pub rhs: Poly,
    pub at: Option<(FileId, Span)>,
}

impl OpTerm {
    /// The parts that identify the term.
    fn key(&self) -> (PolyOp, &Poly, &Poly) {
        (self.op, &self.lhs, &self.rhs)
    }
}

impl PartialEq for OpTerm {
    fn eq(&self, other: &OpTerm) -> bool {
        self.key() == other.key()
    }
}

impl Eq for OpTerm {}

impl Hash for OpTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl PartialOrd for OpTerm {
    fn partial_cmp(&self, other: &OpTerm) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OpTerm {
    fn cmp(&self, other: &OpTerm) -> Ordering {
        self.key().cmp(&other.key())
    }
}

/// A comptime argument computed from generic parameters: `key` computed
/// with `args`, the arguments of the definition that holds it. `params`
/// lists the generic parameters the arguments mention, so the term is
/// known to depend on them, and `vars` says whether they hold inference
/// variables, as a generic function's signature does at a call until its
/// arguments are inferred. Such a term is computed once they are known
/// (`check::values`).
///
/// Terms compare by `form` alone (see `sema::comptime_form`): what the
/// expression computes with `args` put in, not where it is written. So
/// one expression written twice is one term, and a callee's term with the
/// caller's arguments put in is the caller's own. `key` is one place the
/// expression is written, used to compute it and to report errors; like
/// `OpTerm::at`, it plays no part in comparing terms.
#[derive(Clone, Debug)]
pub struct ComptimeTerm {
    pub form: Rc<str>,
    pub key: ComptimeExpr,
    pub args: List<Arg>,
    pub params: Box<[GenericId]>,
    pub vars: bool,
}

impl PartialEq for ComptimeTerm {
    fn eq(&self, other: &ComptimeTerm) -> bool {
        self.form == other.form
    }
}

impl Eq for ComptimeTerm {}

impl Hash for ComptimeTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.form.hash(state);
    }
}

impl PartialOrd for ComptimeTerm {
    fn partial_cmp(&self, other: &ComptimeTerm) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ComptimeTerm {
    fn cmp(&self, other: &ComptimeTerm) -> Ordering {
        self.form.cmp(&other.form)
    }
}

/// The operations an opaque term can hold: the integer operations of
/// values in types that are not sums or products.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PolyOp {
    /// Rounds towards zero.
    Div,
    Rem,
    /// The amount must be from 0 to 63.
    Shl,
    /// Arithmetic: the sign is kept.
    Shr,
    BitAnd,
    BitOr,
    BitXor,
}

impl PolyOp {
    /// `a op b`, computed exactly, or `None` for division by zero, a
    /// result beyond `i128`, or a shift amount outside 0 to 63.
    pub fn apply(self, a: i128, b: i128) -> Option<i128> {
        let amount = || u32::try_from(b).ok().filter(|&b| b < 64);
        match self {
            PolyOp::Div => a.checked_div(b),
            PolyOp::Rem => a.checked_rem(b),
            // Exact: `a * 2^b`, which must not leave `i128`.
            PolyOp::Shl => a.checked_mul(1i128.checked_shl(amount()?)?),
            PolyOp::Shr => a.checked_shr(amount()?),
            PolyOp::BitAnd => Some(a & b),
            PolyOp::BitOr => Some(a | b),
            PolyOp::BitXor => Some(a ^ b),
        }
    }

    /// How the operation is written.
    pub fn symbol(self) -> &'static str {
        match self {
            PolyOp::Div => "/",
            PolyOp::Rem => "%",
            PolyOp::Shl => "<<",
            PolyOp::Shr => ">>",
            PolyOp::BitAnd => "&",
            PolyOp::BitOr => "|",
            PolyOp::BitXor => "^",
        }
    }

    /// Why the operation can fail, for a message.
    pub fn failure(self) -> &'static str {
        match self {
            PolyOp::Div | PolyOp::Rem => "divides by zero or overflows",
            PolyOp::Shl | PolyOp::Shr => "shifts by an amount outside 0 to 63",
            PolyOp::BitAnd | PolyOp::BitOr | PolyOp::BitXor => "overflows",
        }
    }
}

/// Why `Poly::map_atoms` gave no polynomial.
#[derive(Debug)]
pub enum Unmapped {
    /// The arithmetic overflowed outside any opaque term.
    Overflow,
    /// The opaque term cannot be computed with its operands now, `lhs` and
    /// `rhs` (see `PolyOp::apply`).
    Op { term: Rc<OpTerm>, lhs: Poly, rhs: Poly },
    /// `replace` gave no value for an atom.
    Atom,
}

/// A product of atoms, sorted. The empty product is the constant 1.
type Monomial = Box<[Atom]>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Poly {
    /// `(monomial, coefficient)`, sorted by monomial, no zero coefficients.
    terms: Box<[(Monomial, i128)]>,
}

impl Poly {
    /// The constant `value`.
    pub fn constant(value: i128) -> Poly {
        Poly::single(Box::from([]), value)
    }

    /// The generic parameter `param` on its own.
    pub fn param(param: GenericId) -> Poly {
        Poly::single(Box::from([Atom::Param(param)]), 1)
    }

    /// The error value, standing for a value whose error `reported` says
    /// is reported.
    pub fn error(reported: Reported) -> Poly {
        Poly::single(Box::from([Atom::Error(reported)]), 1)
    }

    /// The proof held by the error value, when the polynomial is it or,
    /// through an operation that let it in, holds it anywhere.
    pub fn as_error(&self) -> Option<Reported> {
        self.terms.iter().find_map(|(monomial, _)| {
            monomial.iter().find_map(|atom| match atom {
                Atom::Error(reported) => Some(*reported),
                Atom::Op(term) => term.lhs.as_error().or_else(|| term.rhs.as_error()),
                Atom::Param(_) | Atom::Static(_) | Atom::Comptime(_) => None,
            })
        })
    }

    /// The error value when either operand holds it: what every operation
    /// gives then.
    fn absorbed(a: &Poly, b: &Poly) -> Option<Poly> {
        a.as_error().or_else(|| b.as_error()).map(Poly::error)
    }

    /// The compile-time value `id` as a comptime argument.
    pub fn static_value(id: StaticId) -> Poly {
        Poly::single(Box::from([Atom::Static(id)]), 1)
    }

    /// The compile-time value, when the polynomial is exactly one.
    pub fn as_static(&self) -> Option<StaticId> {
        match &*self.terms {
            [(monomial, 1)] => match &**monomial {
                [Atom::Static(id)] => Some(*id),
                _ => None,
            },
            _ => None,
        }
    }

    /// `lhs op rhs`: computed when both are constants, otherwise an opaque
    /// term. `None` when computing it fails (see `PolyOp::apply`).
    pub fn op(op: PolyOp, lhs: &Poly, rhs: &Poly) -> Option<Poly> {
        Poly::op_at(op, lhs, rhs, None)
    }

    /// `Poly::op`, remembering where the operation is written.
    pub fn op_at(op: PolyOp, lhs: &Poly, rhs: &Poly, at: Option<(FileId, Span)>) -> Option<Poly> {
        if let Some(error) = Poly::absorbed(lhs, rhs) {
            return Some(error);
        }
        if let (Some(a), Some(b)) = (lhs.as_constant(), rhs.as_constant()) {
            return op.apply(a, b).map(Poly::constant);
        }
        let term = OpTerm { op, lhs: lhs.clone(), rhs: rhs.clone(), at };
        Some(Poly::single(Box::from([Atom::Op(Rc::new(term))]), 1))
    }

    /// A comptime argument not computed yet, on its own.
    pub fn comptime(term: ComptimeTerm) -> Poly {
        Poly::single(Box::from([Atom::Comptime(Rc::new(term))]), 1)
    }

    /// The opaque term that fails first when parameters are replaced as
    /// `subst` replaces them: one whose operands can be computed but whose
    /// operation cannot. `None` when the failure is an overflow outside
    /// any opaque term.
    pub fn failing_op(&self, value_of: impl Fn(GenericId) -> Option<Poly> + Copy) -> Option<(Rc<OpTerm>, Poly, Poly)> {
        for (monomial, _) in self.terms.iter() {
            for atom in monomial.iter() {
                let Atom::Op(term) = atom else { continue };
                let (lhs, rhs) = (term.lhs.subst(value_of), term.rhs.subst(value_of));
                match (lhs, rhs) {
                    (None, _) => return term.lhs.failing_op(value_of),
                    (_, None) => return term.rhs.failing_op(value_of),
                    (Some(lhs), Some(rhs)) if Poly::op(term.op, &lhs, &rhs).is_none() => {
                        return Some((term.clone(), lhs, rhs));
                    }
                    _ => {}
                }
            }
        }
        None
    }

    /// Replaces each parameter, comptime term and static value that
    /// `replace` gives a polynomial for, inside opaque terms too, and does
    /// the arithmetic again: an opaque term whose operands become constants
    /// is computed. `replace` is not asked about opaque terms themselves;
    /// it fails with `Err(())` when the atom cannot be given a value, for a
    /// reason of its own.
    pub fn map_atoms(&self, replace: &mut impl FnMut(&Atom) -> Result<Option<Poly>, ()>) -> Result<Poly, Unmapped> {
        let mut total = Poly::constant(0);
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = Poly::constant(*coefficient);
            for atom in monomial.iter() {
                let value = match atom {
                    Atom::Error(reported) => Poly::error(*reported),
                    Atom::Op(op) => {
                        let lhs = op.lhs.map_atoms(replace)?;
                        let rhs = op.rhs.map_atoms(replace)?;
                        match Poly::op_at(op.op, &lhs, &rhs, op.at) {
                            Some(value) => value,
                            None => return Err(Unmapped::Op { term: op.clone(), lhs, rhs }),
                        }
                    }
                    _ => match replace(atom) {
                        Ok(Some(value)) => value,
                        Ok(None) => Poly::single(Box::from([atom.clone()]), 1),
                        Err(()) => return Err(Unmapped::Atom),
                    },
                };
                term = term.mul(&value).ok_or(Unmapped::Overflow)?;
            }
            total = total.add(&term).ok_or(Unmapped::Overflow)?;
        }
        Ok(total)
    }

    /// The value, when the polynomial mentions no parameter.
    pub fn as_constant(&self) -> Option<i128> {
        match &*self.terms {
            [] => Some(0),
            [(monomial, value)] if monomial.is_empty() => Some(*value),
            _ => None,
        }
    }

    /// The parameter, when the polynomial is exactly one parameter.
    pub fn as_param(&self) -> Option<GenericId> {
        match &*self.terms {
            [(monomial, 1)] => match &**monomial {
                [Atom::Param(param)] => Some(*param),
                _ => None,
            },
            _ => None,
        }
    }

    /// The terms in canonical order, for display.
    pub fn terms(&self) -> &[(Box<[Atom]>, i128)] {
        &self.terms
    }

    /// Whether some parameter, inside opaque terms too, satisfies `test`.
    pub fn mentions(&self, test: &impl Fn(GenericId) -> bool) -> bool {
        self.terms.iter().any(|(monomial, _)| {
            monomial.iter().any(|atom| match atom {
                Atom::Param(param) => test(*param),
                Atom::Op(term) => term.lhs.mentions(test) || term.rhs.mentions(test),
                Atom::Static(_) | Atom::Error(_) => false,
                Atom::Comptime(term) => term.params.iter().any(|param| test(*param)),
            })
        })
    }

    /// Whether a comptime term inside, at any depth, has arguments that
    /// hold inference variables.
    pub fn has_var_terms(&self) -> bool {
        self.terms.iter().any(|(monomial, _)| {
            monomial.iter().any(|atom| match atom {
                Atom::Param(_) | Atom::Static(_) | Atom::Error(_) => false,
                Atom::Op(term) => term.lhs.has_var_terms() || term.rhs.has_var_terms(),
                Atom::Comptime(term) => term.vars,
            })
        })
    }

    /// Whether a comptime term not computed yet is inside, at any depth.
    /// A term is made only while its arguments are generic, so a value
    /// holding one is not known yet.
    pub fn has_comptime_terms(&self) -> bool {
        self.terms.iter().any(|(monomial, _)| {
            monomial.iter().any(|atom| match atom {
                Atom::Param(_) | Atom::Static(_) | Atom::Error(_) => false,
                Atom::Op(term) => term.lhs.has_comptime_terms() || term.rhs.has_comptime_terms(),
                Atom::Comptime(_) => true,
            })
        })
    }

    pub fn add(&self, other: &Poly) -> Option<Poly> {
        if let Some(error) = Poly::absorbed(self, other) {
            return Some(error);
        }
        let mut terms: Vec<(Monomial, i128)> = self.terms.to_vec();
        terms.extend(other.terms.iter().cloned());
        Poly::try_from_terms(terms)
    }

    pub fn sub(&self, other: &Poly) -> Option<Poly> {
        let negated = other.scale(-1)?;
        self.add(&negated)
    }

    pub fn mul(&self, other: &Poly) -> Option<Poly> {
        if let Some(error) = Poly::absorbed(self, other) {
            return Some(error);
        }
        let mut terms = Vec::new();
        for (left, a) in self.terms.iter() {
            for (right, b) in other.terms.iter() {
                let mut monomial: Vec<Atom> = left.iter().chain(right.iter()).cloned().collect();
                monomial.sort();
                terms.push((monomial.into_boxed_slice(), a.checked_mul(*b)?));
            }
        }
        Poly::try_from_terms(terms)
    }

    /// Substitutes a value for every parameter, as when a generic is used
    /// with concrete arguments. `None` if a parameter has no value, or the
    /// arithmetic overflows or divides by zero.
    pub fn eval(&self, value_of: impl Fn(GenericId) -> Option<i128> + Copy) -> Option<i128> {
        let mut total: i128 = 0;
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = *coefficient;
            for atom in monomial.iter() {
                let value = match atom {
                    Atom::Param(param) => value_of(*param)?,
                    Atom::Op(op) => op.op.apply(op.lhs.eval(value_of)?, op.rhs.eval(value_of)?)?,
                    // Not a number, not computed yet, or not known.
                    Atom::Static(_) | Atom::Comptime(_) | Atom::Error(_) => return None,
                };
                term = term.checked_mul(value)?;
            }
            total = total.checked_add(term)?;
        }
        Some(total)
    }

    /// Replaces parameters with polynomials, as when a generic is used with
    /// arguments that are themselves generic: `N * 2` with `N := M + 1` is
    /// `2 * M + 2`. Parameters `value_of` gives nothing for are kept, and
    /// an opaque term whose operands become constants is computed. `None`
    /// if the arithmetic overflows or divides by zero.
    pub fn subst(&self, value_of: impl Fn(GenericId) -> Option<Poly> + Copy) -> Option<Poly> {
        let mut total = Poly::constant(0);
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = Poly::constant(*coefficient);
            for atom in monomial.iter() {
                let value = match atom {
                    Atom::Param(param) => value_of(*param).unwrap_or_else(|| Poly::param(*param)),
                    Atom::Op(op) => Poly::op_at(op.op, &op.lhs.subst(value_of)?, &op.rhs.subst(value_of)?, op.at)?,
                    Atom::Static(id) => Poly::static_value(*id),
                    Atom::Error(reported) => Poly::error(*reported),
                    // Its arguments are replaced with the types they
                    // hold by `map_atoms`, as `sema::subst` does.
                    Atom::Comptime(term) => Poly::comptime((**term).clone()),
                };
                term = term.mul(&value)?;
            }
            total = total.add(&term)?;
        }
        Some(total)
    }

    fn scale(&self, factor: i128) -> Option<Poly> {
        if let Some(reported) = self.as_error() {
            return Some(Poly::error(reported));
        }
        let terms = self
            .terms
            .iter()
            .map(|(monomial, c)| Some((monomial.clone(), c.checked_mul(factor)?)))
            .collect::<Option<Vec<_>>>()?;
        Poly::try_from_terms(terms)
    }

    /// The polynomial of one term, which nothing is added to, so it
    /// cannot overflow.
    fn single(monomial: Monomial, coefficient: i128) -> Poly {
        let terms: Box<[(Monomial, i128)]> = match coefficient {
            0 => Box::new([]),
            _ => Box::new([(monomial, coefficient)]),
        };
        Poly { terms }
    }

    /// Sorts the terms, adds up equal monomials and drops zero coefficients.
    fn try_from_terms(mut terms: Vec<(Monomial, i128)>) -> Option<Poly> {
        terms.sort_by(|a, b| a.0.cmp(&b.0));
        let mut merged: Vec<(Monomial, i128)> = Vec::with_capacity(terms.len());
        for (monomial, coefficient) in terms {
            match merged.last_mut() {
                Some((last, sum)) if *last == monomial => *sum = sum.checked_add(coefficient)?,
                _ => merged.push((monomial, coefficient)),
            }
        }
        merged.retain(|(_, coefficient)| *coefficient != 0);
        Some(Poly { terms: merged.into_boxed_slice() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::resolve::DefId;

    fn n() -> Poly {
        Poly::param(GenericId { owner: DefId::new(0), index: 0 })
    }

    fn m() -> Poly {
        Poly::param(GenericId { owner: DefId::new(0), index: 1 })
    }

    /// The error value, for a test: its proof is of a diagnostic made
    /// here.
    fn error() -> Poly {
        let mut reports = crate::diagnostics::Reports::default();
        let reported = reports.keep(crate::diagnostics::Diagnostic::internal(None, "a test's error"));
        Poly::error(reported)
    }

    #[test]
    fn the_error_value_absorbs_every_operation() {
        let error = error();
        assert!(error.as_error().is_some());
        assert_eq!(error.as_constant(), None);
        assert_eq!(error.eval(|_| Some(1)), None);
        // Multiplying by zero would drop an ordinary term.
        for result in [
            error.add(&n()),
            n().sub(&error),
            error.mul(&Poly::constant(0)),
            Poly::constant(0).mul(&error),
            Poly::op(PolyOp::Div, &Poly::constant(1), &error),
            error.subst(|_| Some(Poly::constant(2))),
        ] {
            assert_eq!(result, Some(error.clone()));
        }
        // It is not a parameter, so nothing generic is inside it.
        assert!(!error.mentions(&|_| true));
    }

    #[test]
    fn order_does_not_matter() {
        assert_eq!(n().add(&m()), m().add(&n()));
        assert_eq!(n().mul(&m()), m().mul(&n()));
    }

    #[test]
    fn like_terms_combine_and_cancel() {
        let two_n = n().add(&n()).unwrap();
        assert_eq!(two_n, n().mul(&Poly::constant(2)).unwrap());
        assert_eq!(n().sub(&n()).unwrap().as_constant(), Some(0));
        let expanded = n().add(&Poly::constant(1)).unwrap().mul(&Poly::constant(2)).unwrap();
        let direct = two_n.add(&Poly::constant(2)).unwrap();
        assert_eq!(expanded, direct);
    }

    #[test]
    fn constants_and_evaluation() {
        assert_eq!(Poly::constant(7).as_constant(), Some(7));
        assert_eq!(n().as_constant(), None);
        let p = n().mul(&m()).unwrap().add(&Poly::constant(3)).unwrap();
        assert_eq!(p.eval(|g| Some(if g.index == 0 { 4 } else { 5 })), Some(23));
        assert_eq!(p.eval(|_| None), None);
    }

    #[test]
    fn substitution_expands() {
        // `N * 2` with `N := M + 1` is `2 * M + 2`.
        let doubled = n().mul(&Poly::constant(2)).unwrap();
        let m_plus_one = m().add(&Poly::constant(1)).unwrap();
        let expected = m().mul(&Poly::constant(2)).unwrap().add(&Poly::constant(2)).unwrap();
        let replace = |g: GenericId| (g.index == 0).then(|| m_plus_one.clone());
        assert_eq!(doubled.subst(replace), Some(expected));
        // Parameters without a replacement are kept.
        assert_eq!(n().subst(|_| None), Some(n()));
    }

    #[test]
    fn opaque_terms_compare_by_structure_and_compute_when_known() {
        let half = Poly::op(PolyOp::Div, &n(), &Poly::constant(2)).unwrap();
        assert_eq!(half, Poly::op(PolyOp::Div, &n(), &Poly::constant(2)).unwrap());
        assert_ne!(half, Poly::op(PolyOp::Div, &m(), &Poly::constant(2)).unwrap());
        assert_eq!(half.as_constant(), None);
        // `N / 2 + 1` with `N := 9` is 5.
        let plus_one = half.add(&Poly::constant(1)).unwrap();
        let nine = |g: GenericId| (g.index == 0).then(|| Poly::constant(9));
        assert_eq!(plus_one.subst(nine), Some(Poly::constant(5)));
        assert_eq!(plus_one.eval(|_| Some(9)), Some(5));
        assert!(plus_one.mentions(&|g| g.index == 0));
        assert_eq!(Poly::op(PolyOp::Rem, &Poly::constant(7), &Poly::constant(0)), None);
        let by_n = Poly::op(PolyOp::Div, &Poly::constant(1), &n()).unwrap();
        assert_eq!(by_n.subst(|_| Some(Poly::constant(0))), None);
    }

    #[test]
    fn values_are_exact_and_overflow_past_i128() {
        let past_i64 = Poly::constant(i128::from(i64::MAX)).add(&Poly::constant(1));
        assert_eq!(past_i64.and_then(|p| p.as_constant()), Some(i128::from(i64::MAX) + 1));
        assert_eq!(Poly::constant(i128::MAX).add(&Poly::constant(1)), None);
        assert_eq!(Poly::constant(i128::MAX).mul(&Poly::constant(2)), None);
        assert_eq!(PolyOp::Shl.apply(1, 64), None);
        assert_eq!(PolyOp::Shl.apply(-3, 2), Some(-12));
    }
}
