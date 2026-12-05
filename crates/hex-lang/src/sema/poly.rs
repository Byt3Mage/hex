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
//! is done at once. Arithmetic that overflows `i64`, and division by zero,
//! give `None`, and the caller reports it.
//!
//! A comptime argument that is computed from generic parameters, such as
//! the `size(T)` in `zeros(size(T))`, is an atom too: the expression with
//! the arguments it is computed with, computed once they are concrete
//! (see `subst`).

use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
    rc::Rc,
};

use super::ty::{Arg, GenericId, List};
use crate::{comptime::statics::StaticId, mir::instance::ComptimeExpr, source::FileId, syntax::span::Span};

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
/// known to depend on them.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ComptimeTerm {
    pub key: ComptimeExpr,
    pub args: List<Arg>,
    pub params: Box<[GenericId]>,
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
    /// `a op b`, or `None` for division by zero, overflow, or a shift
    /// amount outside 0 to 63.
    pub fn apply(self, a: i64, b: i64) -> Option<i64> {
        match self {
            PolyOp::Div => a.checked_div(b),
            PolyOp::Rem => a.checked_rem(b),
            PolyOp::Shl => a.checked_shl(u32::try_from(b).ok()?),
            PolyOp::Shr => a.checked_shr(u32::try_from(b).ok()?),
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
}

/// A product of atoms, sorted. The empty product is the constant 1.
type Monomial = Box<[Atom]>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Poly {
    /// `(monomial, coefficient)`, sorted by monomial, no zero coefficients.
    terms: Box<[(Monomial, i64)]>,
}

impl Poly {
    /// The constant `value`.
    pub fn constant(value: i64) -> Poly {
        Poly::from_terms(vec![(Box::from([]), value)])
    }

    /// The generic parameter `param` on its own.
    pub fn param(param: GenericId) -> Poly {
        Poly::from_terms(vec![(Box::from([Atom::Param(param)]), 1)])
    }

    /// The compile-time value `id` as a comptime argument.
    pub fn static_value(id: StaticId) -> Poly {
        Poly::from_terms(vec![(Box::from([Atom::Static(id)]), 1)])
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
        if let (Some(a), Some(b)) = (lhs.as_constant(), rhs.as_constant()) {
            return op.apply(a, b).map(Poly::constant);
        }
        let term = OpTerm { op, lhs: lhs.clone(), rhs: rhs.clone(), at };
        Some(Poly::from_terms(vec![(Box::from([Atom::Op(Rc::new(term))]), 1)]))
    }

    /// A comptime argument not computed yet, on its own.
    pub fn comptime(term: ComptimeTerm) -> Poly {
        Poly::from_terms(vec![(Box::from([Atom::Comptime(Rc::new(term))]), 1)])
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

    /// Replaces each atom that `replace` gives a polynomial for, and does
    /// the arithmetic again. `None` if it overflows.
    pub fn map_atoms(&self, replace: &mut impl FnMut(&Atom) -> Option<Poly>) -> Option<Poly> {
        let mut total = Poly::constant(0);
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = Poly::constant(*coefficient);
            for atom in monomial.iter() {
                let value = match replace(atom) {
                    Some(value) => value,
                    None => Poly::from_terms(vec![(Box::from([atom.clone()]), 1)]),
                };
                term = term.mul(&value)?;
            }
            total = total.add(&term)?;
        }
        Some(total)
    }

    /// The value, when the polynomial mentions no parameter.
    pub fn as_constant(&self) -> Option<i64> {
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
    pub fn terms(&self) -> &[(Box<[Atom]>, i64)] {
        &self.terms
    }

    /// Whether some parameter, inside opaque terms too, satisfies `test`.
    pub fn mentions(&self, test: &impl Fn(GenericId) -> bool) -> bool {
        self.terms.iter().any(|(monomial, _)| {
            monomial.iter().any(|atom| match atom {
                Atom::Param(param) => test(*param),
                Atom::Op(term) => term.lhs.mentions(test) || term.rhs.mentions(test),
                Atom::Static(_) => false,
                Atom::Comptime(term) => term.params.iter().any(|param| test(*param)),
            })
        })
    }

    pub fn add(&self, other: &Poly) -> Option<Poly> {
        let mut terms: Vec<(Monomial, i64)> = self.terms.to_vec();
        terms.extend(other.terms.iter().cloned());
        Poly::try_from_terms(terms)
    }

    pub fn sub(&self, other: &Poly) -> Option<Poly> {
        let negated = other.scale(-1)?;
        self.add(&negated)
    }

    pub fn mul(&self, other: &Poly) -> Option<Poly> {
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
    pub fn eval(&self, value_of: impl Fn(GenericId) -> Option<i64> + Copy) -> Option<i64> {
        let mut total: i64 = 0;
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = *coefficient;
            for atom in monomial.iter() {
                let value = match atom {
                    Atom::Param(param) => value_of(*param)?,
                    Atom::Op(op) => op.op.apply(op.lhs.eval(value_of)?, op.rhs.eval(value_of)?)?,
                    // Not a number, or not computed yet.
                    Atom::Static(_) | Atom::Comptime(_) => return None,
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
                    // Its arguments are replaced with the types they
                    // hold, by the substitution itself (`sema::subst`).
                    Atom::Comptime(term) => Poly::comptime((**term).clone()),
                };
                term = term.mul(&value)?;
            }
            total = total.add(&term)?;
        }
        Some(total)
    }

    fn scale(&self, factor: i64) -> Option<Poly> {
        let terms = self
            .terms
            .iter()
            .map(|(monomial, c)| Some((monomial.clone(), c.checked_mul(factor)?)))
            .collect::<Option<Vec<_>>>()?;
        Poly::try_from_terms(terms)
    }

    /// Canonical form of terms that cannot overflow when combined, such as a
    /// single term.
    fn from_terms(terms: Vec<(Monomial, i64)>) -> Poly {
        Poly::try_from_terms(terms).expect("a single term cannot overflow")
    }

    /// Sorts the terms, adds up equal monomials and drops zero coefficients.
    fn try_from_terms(mut terms: Vec<(Monomial, i64)>) -> Option<Poly> {
        terms.sort_by(|a, b| a.0.cmp(&b.0));
        let mut merged: Vec<(Monomial, i64)> = Vec::with_capacity(terms.len());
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
    fn overflow_is_reported() {
        assert_eq!(Poly::constant(i64::MAX).add(&Poly::constant(1)), None);
        assert_eq!(Poly::constant(i64::MAX).mul(&Poly::constant(2)), None);
    }
}
