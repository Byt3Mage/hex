//! Which core trait method each overloadable operator calls.
//!
//! `a + b` is `Add::add(a, b)`: the left operand's type must implement
//! `Add(R)` where `R` is the right operand's type, and the result is the
//! trait's `Output`. Comparisons pass both operands by reference and give
//! `bool`: `a == b` is `Eq::eq(&a, &b)`, `a != b` is its negation, and
//! `a < b` asks `Ord::cmp(&a, &b)` for `Less`.
//!
//! Operators with one fixed meaning are not here; the body checker applies
//! them directly. They are `and`, `or`, and `not` on `bool`, `or` as the
//! optional default, `++` on arrays, postfix `!` and `?.` on optionals,
//! and `*`, `&`, and `&mut`. Compound assignment such as `+=` uses the row
//! of its operator, through the parser's `COMPOUND` table, and also needs
//! `Output` to be the type of the place assigned to.
//!
//! # How to add an operator
//!
//! Give the operator its `BinOp` or `UnOp` in the parser, declare its trait
//! in `core/ops.hxl` and bind it in `core.hxl`, and add a row here naming
//! the trait, its method, and its form. If primitives should support it,
//! add a row for the trait to `tables/auto.rs`, and teach MIR lowering the
//! instruction it becomes.

use crate::{
    lang::OpTrait,
    syntax::ast::{BinOp, UnOp},
};

/// How an operator passes its operands and what it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Operands by value; the result is the trait's `Output`.
    Value,
    /// Operands by reference; the result is `bool`.
    Compare,
}

/// The trait method behind one operator: the trait, whose method and
/// `Output` the database knows (`LangItems::operator`), and its form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operator {
    pub op: OpTrait,
    pub form: Form,
}

/// What a binary operator means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    /// A call of a core trait's method.
    Trait(Operator),
    /// `and`, on `bool`.
    And,
    /// `or`: on `bool`, or the optional default.
    Or,
    /// `++`, array concatenation.
    Concat,
}

const fn row(op: OpTrait, form: Form) -> Operator {
    Operator { op, form }
}

use Form::{Compare, Value};

/// What the binary operator `op` means. Every operator is listed, so a new
/// one cannot be added without saying what it calls.
pub fn binary(op: BinOp) -> Binary {
    Binary::Trait(match op {
        BinOp::Add => row(OpTrait::Add, Value),
        BinOp::Sub => row(OpTrait::Sub, Value),
        BinOp::Mul => row(OpTrait::Mul, Value),
        BinOp::Div => row(OpTrait::Div, Value),
        BinOp::Rem => row(OpTrait::Rem, Value),
        BinOp::BitAnd => row(OpTrait::BitAnd, Value),
        BinOp::BitOr => row(OpTrait::BitOr, Value),
        BinOp::BitXor => row(OpTrait::BitXor, Value),
        BinOp::Shl => row(OpTrait::Shl, Value),
        BinOp::Shr => row(OpTrait::Shr, Value),
        BinOp::Eq | BinOp::Ne => row(OpTrait::Eq, Compare),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => row(OpTrait::Ord, Compare),
        BinOp::And => return Binary::And,
        BinOp::Or => return Binary::Or,
        BinOp::Concat => return Binary::Concat,
    })
}

/// A unary operator that calls a core trait's method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraitUnOp {
    /// `-x`
    Neg,
    /// `~x`
    BitNot,
}

impl TraitUnOp {
    /// The operator as the parser writes it.
    pub fn op(self) -> UnOp {
        match self {
            TraitUnOp::Neg => UnOp::Neg,
            TraitUnOp::BitNot => UnOp::BitNot,
        }
    }

    /// The trait method behind the operator.
    pub fn operator(self) -> Operator {
        match self {
            TraitUnOp::Neg => row(OpTrait::Neg, Value),
            TraitUnOp::BitNot => row(OpTrait::BitNot, Value),
        }
    }
}

/// The unary operator `op` when it calls a core trait's method, and
/// `None` for the operators with a fixed meaning. Every operator is
/// listed, so a new one cannot be added without saying which it is.
pub fn unary(op: UnOp) -> Option<TraitUnOp> {
    match op {
        UnOp::Neg => Some(TraitUnOp::Neg),
        UnOp::BitNot => Some(TraitUnOp::BitNot),
        UnOp::Not
        | UnOp::Deref
        | UnOp::RawPtr
        | UnOp::Optional
        | UnOp::Ref
        | UnOp::RefMut
        | UnOp::Try
        | UnOp::Comptime => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_name_core_traits() {
        assert_eq!(binary(BinOp::Ne), Binary::Trait(row(OpTrait::Eq, Compare)));
        assert_eq!(binary(BinOp::And), Binary::And);
        assert_eq!(binary(BinOp::Concat), Binary::Concat);
        assert_eq!(unary(UnOp::Neg).map(|o| o.operator().op.names().0), Some("Neg"));
        assert_eq!(unary(UnOp::Not), None);
    }
}
