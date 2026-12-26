//! The values types hold: array lengths, and arguments such as the `8` of
//! `Grid(f32, 8)`. Every kind of value is kept as an integer, a `bool` as 0
//! or 1, a `char` as its code point, and an enum's variant as its value; the
//! type of the place it is in tells which it is.
//!
//! A value may name parameters, so it is a polynomial over them, kept in one
//! form: sorted terms, each a coefficient times a sorted product of atoms,
//! with no coefficient of zero. Equal sums are then equal values, which makes
//! `[T; N + M]` and `[T; M + N]` one type (spec 5.4.2). An operation that a
//! polynomial cannot hold, such as `N / 2`, is an atom of its own, equal only
//! to the same operation on equal values (spec 5.4.3). So is a call, such as
//! `@sizeof(T)`, of one function with equal arguments (`calls`).
//!
//! Values are exact. Whether one is a value of the type it is used at is
//! checked where it is used.

use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
    rc::Rc,
};

use hex_syntax::{index::Idx, list::List, span::Span};

use super::ty::{Arg, GenericId};
use crate::{eval::DataId, resolve::DefId, source::FileId};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Atom {
    Param(GenericId),
    /// A value not known yet, while a body is inferred.
    Var(u32),
    Op(Rc<OpTerm>),
    /// What a function gives, or a constant of a trait, which is run once its arguments
    /// are known (`Db::called_value`).
    Call(Call),
    /// A value of a type that has more than numbers. All that are the same are one
    /// (`Db::same_data`).
    Data(DataId),
}

/// A function with an argument for each of its parameters: those known at compile time,
/// as in `Db::member_args`, and then the others, in the order of its signature. No
/// origin in them is known. For a constant of a trait, those of the trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Call {
    pub def: DefId,
    pub args: List<Arg>,
}

/// Any order will do, as long as it is one.
impl Ord for Call {
    fn cmp(&self, other: &Call) -> Ordering {
        let key = |call: &Call| (call.def.index(), call.args.parts());
        key(self).cmp(&key(other))
    }
}

impl PartialOrd for Call {
    fn partial_cmp(&self, other: &Call) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// An operation with a parameter in one of its operands.
#[derive(Clone, Debug, Eq, PartialOrd, Ord)]
pub struct OpTerm {
    pub op: Op,
    pub lhs: Value,
    pub rhs: Value,
    /// Where it is written, which is no part of what it is.
    pub at: Place,
}

/// Where something is written. Any two are equal, so that a value is the same
/// wherever it is written.
#[derive(Clone, Copy, Debug)]
pub struct Place(pub FileId, pub Span);

impl Default for Place {
    fn default() -> Place {
        Place(FileId::from_index(0), Span::default())
    }
}

impl PartialEq for Place {
    fn eq(&self, _: &Place) -> bool {
        true
    }
}

impl Eq for Place {}

impl PartialOrd for Place {
    fn partial_cmp(&self, other: &Place) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Place {
    fn cmp(&self, _: &Place) -> Ordering {
        Ordering::Equal
    }
}

impl PartialEq for OpTerm {
    fn eq(&self, other: &OpTerm) -> bool {
        (self.op == other.op) && (self.lhs == other.lhs) && (self.rhs == other.rhs)
    }
}

impl Hash for OpTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.op, &self.lhs, &self.rhs).hash(state);
    }
}

/// An integer operation on values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
}

impl Op {
    pub fn symbol(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Rem => "%",
            Op::Shl => "<<",
            Op::Shr => ">>",
            Op::BitAnd => "&",
            Op::BitOr => "|",
            Op::BitXor => "^",
        }
    }

    /// The result on two integers. `None` when there is none: a division by
    /// zero, a shift by less than 0 or more than 63, or a result out of range.
    fn apply(self, a: i128, b: i128) -> Option<i128> {
        let amount = || u32::try_from(b).ok().filter(|&amount| amount < 64);
        match self {
            Op::Add => a.checked_add(b),
            Op::Sub => a.checked_sub(b),
            Op::Mul => a.checked_mul(b),
            Op::Div => a.checked_div(b),
            Op::Rem => a.checked_rem(b),
            Op::Shl => a.checked_mul(1i128 << amount()?),
            Op::Shr => Some(a >> amount()?),
            Op::BitAnd => Some(a & b),
            Op::BitOr => Some(a | b),
            Op::BitXor => Some(a ^ b),
        }
    }
}

/// The atoms multiplied together in a term; none for a constant.
type Product = Box<[Atom]>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Value {
    terms: Box<[(Product, i128)]>,
}

/// An operation with no result, on the values it was given.
#[derive(Clone, Debug)]
pub struct Failed {
    pub op: Op,
    pub lhs: Value,
    pub rhs: Value,
    pub at: Place,
}

impl Value {
    pub fn constant(value: i128) -> Value {
        Value::sum(vec![(Box::from([]), value)]).unwrap_or_else(|| unreachable!("one term adds up"))
    }

    pub fn param(param: GenericId) -> Value {
        Value {
            terms: Box::from([(Box::from([Atom::Param(param)]) as Product, 1)]),
        }
    }

    pub fn data(data: DataId) -> Value {
        Value {
            terms: Box::from([(Box::from([Atom::Data(data)]) as Product, 1)]),
        }
    }

    pub fn call(call: Call) -> Value {
        Value {
            terms: Box::from([(Box::from([Atom::Call(call)]) as Product, 1)]),
        }
    }

    /// The unknown value `var`.
    pub fn var(var: u32) -> Value {
        Value {
            terms: Box::from([(Box::from([Atom::Var(var)]) as Product, 1)]),
        }
    }

    /// The unknown, when the value is one alone.
    pub fn as_var(&self) -> Option<u32> {
        match &*self.terms {
            [(product, 1)] => match &**product {
                [Atom::Var(var)] => Some(*var),
                _ => None,
            },
            _ => None,
        }
    }

    /// The value, when it names no parameter.
    pub fn as_constant(&self) -> Option<i128> {
        match &*self.terms {
            [] => Some(0),
            [(product, value)] if product.is_empty() => Some(*value),
            _ => None,
        }
    }

    pub fn as_data(&self) -> Option<DataId> {
        match &*self.terms {
            [(product, 1)] => match &**product {
                [Atom::Data(data)] => Some(*data),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether there is nothing in it that is not known.
    pub fn is_known(&self) -> bool {
        self.as_constant().is_some() || self.as_data().is_some()
    }

    /// The parameter, when the value is one alone.
    pub fn as_param(&self) -> Option<GenericId> {
        match &*self.terms {
            [(product, 1)] => match &**product {
                [Atom::Param(param)] => Some(*param),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn terms(&self) -> &[(Product, i128)] {
        &self.terms
    }

    /// `lhs op rhs`, written at `at`.
    pub fn op(op: Op, lhs: &Value, rhs: &Value, at: Place) -> Result<Value, Failed> {
        let result = match (op, lhs.as_constant(), rhs.as_constant()) {
            (_, Some(a), Some(b)) => op.apply(a, b).map(Value::constant),
            (Op::Add, ..) => Value::sum(lhs.terms.iter().chain(&rhs.terms).cloned().collect()),
            (Op::Sub, ..) => {
                let negated = rhs
                    .terms
                    .iter()
                    .map(|(product, by)| Some((product.clone(), by.checked_neg()?)));
                let terms = lhs
                    .terms
                    .iter()
                    .cloned()
                    .map(Some)
                    .chain(negated)
                    .collect::<Option<Vec<_>>>();
                terms.and_then(Value::sum)
            }
            (Op::Mul, ..) => Value::product(lhs, rhs),
            _ => {
                let term = OpTerm { op, lhs: lhs.clone(), rhs: rhs.clone(), at };
                Some(Value {
                    terms: Box::from([(Box::from([Atom::Op(Rc::new(term))]) as Product, 1)]),
                })
            }
        };
        result.ok_or_else(|| Failed { op, lhs: lhs.clone(), rhs: rhs.clone(), at })
    }

    fn product(lhs: &Value, rhs: &Value) -> Option<Value> {
        let mut terms = Vec::with_capacity(lhs.terms.len() * rhs.terms.len());
        for (left, a) in &lhs.terms {
            for (right, b) in &rhs.terms {
                let mut product: Vec<Atom> = left.iter().chain(right).cloned().collect();
                product.sort();
                terms.push((product.into(), a.checked_mul(*b)?));
            }
        }
        Value::sum(terms)
    }

    /// The sum of `terms`, in its one form.
    fn sum(mut terms: Vec<(Product, i128)>) -> Option<Value> {
        terms.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut out: Vec<(Product, i128)> = Vec::with_capacity(terms.len());
        for (product, by) in terms {
            match out.last_mut() {
                Some((last, total)) if *last == product => *total = total.checked_add(by)?,
                _ => out.push((product, by)),
            }
        }
        out.retain(|&(_, by)| by != 0);
        Some(Value { terms: out.into() })
    }

    /// The value with each parameter, unknown, and call replaced by what `replace`
    /// gives for it, if anything, worked out again.
    pub fn map(&self, at: Place, replace: &mut impl FnMut(&Atom) -> Option<Value>) -> Result<Value, Failed> {
        let mut total = Value::constant(0);
        for (product, by) in &self.terms {
            let mut term = Value::constant(*by);
            for atom in product {
                let atom = match atom {
                    Atom::Param(param) => replace(atom).unwrap_or_else(|| Value::param(*param)),
                    Atom::Var(var) => replace(atom).unwrap_or_else(|| Value::var(*var)),
                    Atom::Call(call) => replace(atom).unwrap_or_else(|| Value::call(*call)),
                    Atom::Data(data) => Value::data(*data),
                    Atom::Op(op) => {
                        let (lhs, rhs) = (op.lhs.map(at, replace)?, op.rhs.map(at, replace)?);
                        Value::op(op.op, &lhs, &rhs, op.at)?
                    }
                };
                term = Value::op(Op::Mul, &term, &atom, at)?;
            }
            total = Value::op(Op::Add, &total, &term, at)?;
        }
        Ok(total)
    }

    /// Calls `f` with each atom but the operations, whose operands it goes into. It does
    /// not go into the arguments of a call.
    pub fn each_atom(&self, f: &mut impl FnMut(&Atom)) {
        for atom in self.terms.iter().flat_map(|(product, _)| product) {
            match atom {
                Atom::Op(op) => {
                    op.lhs.each_atom(f);
                    op.rhs.each_atom(f);
                }
                atom => f(atom),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::resolve::DefId;

    fn param(index: u32) -> Value {
        Value::param(GenericId { owner: DefId::new(0), index })
    }

    fn at() -> Place {
        Place(hex_syntax::index::Idx::from_index(0), Span::default())
    }

    fn op(op: Op, a: &Value, b: &Value) -> Value {
        Value::op(op, a, b, at()).expect("a result")
    }

    // rule: 5.4.2
    #[test]
    fn equal_sums_are_one_value() {
        let (n, m, two) = (param(0), param(1), Value::constant(2));
        assert_eq!(op(Op::Add, &n, &m), op(Op::Add, &m, &n));
        assert_eq!(op(Op::Mul, &two, &op(Op::Add, &n, &m)), {
            let twice = op(Op::Add, &n, &n);
            op(Op::Add, &op(Op::Mul, &m, &two), &twice)
        });
        assert_eq!(op(Op::Sub, &n, &n).as_constant(), Some(0));
        assert_ne!(op(Op::Mul, &n, &m), op(Op::Add, &n, &m));
    }

    // rule: 5.4.3
    #[test]
    fn other_operations_are_equal_as_written() {
        let (n, two, four) = (param(0), Value::constant(2), Value::constant(4));
        let half = op(Op::Div, &n, &two);
        assert_eq!(half, op(Op::Div, &n, &two));
        assert_ne!(half, op(Op::Div, &op(Op::Mul, &n, &two), &four));
        let mut eight = |_: &Atom| Some(Value::constant(8));
        assert_eq!(half.map(at(), &mut eight).expect("a result").as_constant(), Some(4));
        let by_n = op(Op::Rem, &two, &n);
        let failed = by_n
            .map(at(), &mut |_: &Atom| Some(Value::constant(0)))
            .expect_err("no result");
        assert_eq!((failed.op, failed.rhs.as_constant()), (Op::Rem, Some(0)));
    }

    #[test]
    fn results_out_of_range_fail() {
        let most = Value::constant(i128::MAX);
        assert!(Value::op(Op::Add, &most, &most, at()).is_err());
        assert!(Value::op(Op::Shl, &Value::constant(1), &Value::constant(64), at()).is_err());
        assert!(Value::op(Op::Div, &most, &Value::constant(0), at()).is_err());
    }
}
