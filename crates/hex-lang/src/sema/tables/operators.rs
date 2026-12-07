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

use crate::syntax::ast::{BinOp, UnOp};

/// How an operator passes its operands and what it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Operands by value; the result is the trait's `Output`.
    Value,
    /// Operands by reference; the result is `bool`.
    Compare,
}

/// The trait method behind one operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operator {
    /// The trait's name at the root of `core`.
    pub trait_name: &'static str,
    pub method: &'static str,
    pub form: Form,
}

const fn row(trait_name: &'static str, method: &'static str, form: Form) -> Operator {
    Operator { trait_name, method, form }
}

use Form::{Compare, Value};

#[rustfmt::skip]
const BINARY: &[(BinOp, Operator)] = &[
    (BinOp::Add,    row("Add",    "add",     Value)),
    (BinOp::Sub,    row("Sub",    "sub",     Value)),
    (BinOp::Mul,    row("Mul",    "mul",     Value)),
    (BinOp::Div,    row("Div",    "div",     Value)),
    (BinOp::Rem,    row("Rem",    "rem",     Value)),
    (BinOp::BitAnd, row("BitAnd", "bit_and", Value)),
    (BinOp::BitOr,  row("BitOr",  "bit_or",  Value)),
    (BinOp::BitXor, row("BitXor", "bit_xor", Value)),
    (BinOp::Shl,    row("Shl",    "shl",     Value)),
    (BinOp::Shr,    row("Shr",    "shr",     Value)),
    (BinOp::Eq,     row("Eq",     "eq",      Compare)),
    (BinOp::Ne,     row("Eq",     "eq",      Compare)),
    (BinOp::Lt,     row("Ord",    "cmp",     Compare)),
    (BinOp::Le,     row("Ord",    "cmp",     Compare)),
    (BinOp::Gt,     row("Ord",    "cmp",     Compare)),
    (BinOp::Ge,     row("Ord",    "cmp",     Compare)),
];

#[rustfmt::skip]
const UNARY: &[(UnOp, Operator)] = &[
    (UnOp::Neg,    row("Neg",    "neg",     Value)),
    (UnOp::BitNot, row("BitNot", "bit_not", Value)),
];

/// The trait method behind a binary operator, or `None` for operators
/// with a fixed meaning.
pub fn binary(op: BinOp) -> Option<Operator> {
    BINARY.iter().find(|(o, _)| *o == op).map(|&(_, operator)| operator)
}

/// The trait method behind a unary operator, or `None` for operators
/// with a fixed meaning.
pub fn unary(op: UnOp) -> Option<Operator> {
    UNARY.iter().find(|(o, _)| *o == op).map(|&(_, operator)| operator)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_name_core_traits() {
        assert_eq!(binary(BinOp::Ne), Some(row("Eq", "eq", Compare)));
        assert_eq!(binary(BinOp::Shl).map(|o| o.form), Some(Value));
        assert_eq!(binary(BinOp::And), None);
        assert_eq!(binary(BinOp::Concat), None);
        assert_eq!(unary(UnOp::Neg).map(|o| o.trait_name), Some("Neg"));
        assert_eq!(unary(UnOp::Not), None);
    }

    #[test]
    fn every_trait_and_method_is_declared_in_core() {
        use crate::{db::Db, resolve::DefKind, sema::items, source::MemoryFileSystem};
        let mut db = Db::new(Box::new(MemoryFileSystem::new()));
        for operator in BINARY.iter().map(|(_, o)| o).chain(UNARY.iter().map(|(_, o)| o)) {
            let trait_def = db.core_item(operator.trait_name).expect("core declares the trait");
            let method = db.interner.intern(operator.method);
            let found = items::child_named(&mut db, trait_def, method, DefKind::Fn);
            assert!(found.is_some(), "{}::{}", operator.trait_name, operator.method);
        }
    }
}
