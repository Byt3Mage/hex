//! Integer polynomials over generic parameters, used for array lengths and
//! const-generic arguments such as the `N + M` in `[T; N + M]`.
//!
//! A `Poly` is kept in one canonical form, so two polynomials are equal
//! exactly when their `Poly` values are equal. That is what lets
//! `[T; N + M]` and `[T; M + N]` be the same type: both normalise to the
//! same terms, and the type interner sees one `TyKind`.
//!
//! Canonical form: a sorted list of terms, each a coefficient times a
//! product of parameters (a monomial). Monomials are sorted lists of
//! parameters, a constant is the term with the empty monomial, and no term
//! has a zero coefficient. Arithmetic that overflows `i64` gives `None`,
//! and the caller reports it.

use super::ty::GenericId;

/// A product of generic parameters, sorted: `N * N * M` is `[M, N, N]`
/// when `M` sorts first. The empty product is the constant 1.
type Monomial = Box<[GenericId]>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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
        Poly::from_terms(vec![(Box::from([param]), 1)])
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
            [(monomial, 1)] if monomial.len() == 1 => Some(monomial[0]),
            _ => None,
        }
    }

    /// The terms in canonical order, for display.
    pub fn terms(&self) -> &[(Box<[GenericId]>, i64)] {
        &self.terms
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
                let mut monomial: Vec<GenericId> = left.iter().chain(right.iter()).copied().collect();
                monomial.sort();
                terms.push((monomial.into_boxed_slice(), a.checked_mul(*b)?));
            }
        }
        Poly::try_from_terms(terms)
    }

    /// Substitutes a value for every parameter, as when a generic is used
    /// with concrete arguments. `None` if a parameter has no value or the
    /// arithmetic overflows.
    pub fn eval(&self, value_of: impl Fn(GenericId) -> Option<i64>) -> Option<i64> {
        let mut total: i64 = 0;
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = *coefficient;
            for &param in monomial.iter() {
                term = term.checked_mul(value_of(param)?)?;
            }
            total = total.checked_add(term)?;
        }
        Some(total)
    }

    /// Replaces parameters with polynomials, as when a generic is used with
    /// arguments that are themselves generic: `N * 2` with `N := M + 1` is
    /// `2 * M + 2`. Parameters `value_of` gives nothing for are kept.
    /// `None` if the arithmetic overflows.
    pub fn subst(&self, value_of: impl Fn(GenericId) -> Option<Poly>) -> Option<Poly> {
        let mut total = Poly::constant(0);
        for (monomial, coefficient) in self.terms.iter() {
            let mut term = Poly::constant(*coefficient);
            for &param in monomial.iter() {
                let value = value_of(param).unwrap_or_else(|| Poly::param(param));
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
    fn overflow_is_reported() {
        assert_eq!(Poly::constant(i64::MAX).add(&Poly::constant(1)), None);
        assert_eq!(Poly::constant(i64::MAX).mul(&Poly::constant(2)), None);
    }
}
