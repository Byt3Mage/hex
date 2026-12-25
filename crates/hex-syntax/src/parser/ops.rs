//! Operator tables for the parser: the operator each token is, found by one
//! index (`dispatch`), so `exprs` never names one.
//!
//! The binary levels run from `LOOSEST` (`|`) to the tightest (`* / %`), one
//! for each rule from `bitor_expr` to `mul_expr` in section 3.3 of the
//! language definition. Every level is left-associative.
//!
//! `PREFIX` lists the prefix operators the same way, but for `&`, which may
//! take an origin and so has a rule of its own, `Parser::ref_expr`.
//!
//! # How to add a binary operator
//!
//! 1. Add the token to `TokenKind`, the `tt!` macro and `describe` in
//!    `token.rs`, and lex it in `Lexer::lex_punct`.
//! 2. Add a `BinOp` variant in `ast.rs`.
//! 3. Add a row to `BINARY` with the operator's level; a new level between
//!    two existing ones means renumbering the rows after it.
//! 4. If it has a compound form such as `+=`, add that token and a row to
//!    `COMPOUND`.
//!
//! Which trait method an operator calls is decided by semantic analysis,
//! not here.

use super::dispatch::{self, Table};
use crate::{
    ast::{BinOp, UnOp},
    tt,
};

/// The level of `|`, the loosest binary operator.
pub(super) const LOOSEST: u8 = 1;

/// The level and the operator of each binary token.
#[rustfmt::skip]
pub(super) const BINARY: Table<(u8, BinOp)> = dispatch::table(&[
    (tt![|],   (1, BinOp::BitOr)),
    (tt![^],   (2, BinOp::BitXor)),
    (tt![&],   (3, BinOp::BitAnd)),
    (tt![<<],  (4, BinOp::Shl)),
    (tt![>>],  (4, BinOp::Shr)),
    (tt![<<|], (4, BinOp::ShlSat)),
    (tt![+],   (5, BinOp::Add)),
    (tt![-],   (5, BinOp::Sub)),
    (tt![++],  (5, BinOp::Concat)),
    (tt![+%],  (5, BinOp::AddWrap)),
    (tt![-%],  (5, BinOp::SubWrap)),
    (tt![+|],  (5, BinOp::AddSat)),
    (tt![-|],  (5, BinOp::SubSat)),
    (tt![*],   (6, BinOp::Mul)),
    (tt![/],   (6, BinOp::Div)),
    (tt![%],   (6, BinOp::Rem)),
    (tt![*%],  (6, BinOp::MulWrap)),
    (tt![*|],  (6, BinOp::MulSat)),
]);

/// What a comparison token builds: a binary comparison, or `is`.
#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Bin(BinOp),
    Is,
}

#[rustfmt::skip]
pub(super) const COMPARISON: Table<Comparison> = dispatch::table(&[
    (tt![==], Comparison::Bin(BinOp::Eq)),
    (tt![!=], Comparison::Bin(BinOp::Ne)),
    (tt![<],  Comparison::Bin(BinOp::Lt)),
    (tt![<=], Comparison::Bin(BinOp::Le)),
    (tt![>],  Comparison::Bin(BinOp::Gt)),
    (tt![>=], Comparison::Bin(BinOp::Ge)),
    (tt![is], Comparison::Is),
]);

/// The operator each compound assignment `lhs op= rhs` applies.
#[rustfmt::skip]
pub(super) const COMPOUND: Table<BinOp> = dispatch::table(&[
    (tt![+=],   BinOp::Add),
    (tt![-=],   BinOp::Sub),
    (tt![*=],   BinOp::Mul),
    (tt![/=],   BinOp::Div),
    (tt![%=],   BinOp::Rem),
    (tt![&=],   BinOp::BitAnd),
    (tt![|=],   BinOp::BitOr),
    (tt![^=],   BinOp::BitXor),
    (tt![<<=],  BinOp::Shl),
    (tt![>>=],  BinOp::Shr),
    (tt![+%=],  BinOp::AddWrap),
    (tt![-%=],  BinOp::SubWrap),
    (tt![*%=],  BinOp::MulWrap),
    (tt![+|=],  BinOp::AddSat),
    (tt![-|=],  BinOp::SubSat),
    (tt![*|=],  BinOp::MulSat),
    (tt![<<|=], BinOp::ShlSat),
]);

/// The prefix operators of `prefix_expr`. A `*` followed by `mut` or `own` is
/// a pointer type's, which `prefix_expr` sees to. `not` is not here: it binds
/// looser, at `not_expr`.
#[rustfmt::skip]
pub(super) const PREFIX: Table<UnOp> = dispatch::table(&[
    (tt![-],        UnOp::Neg),
    (tt![~],        UnOp::BitNot),
    (tt![?],        UnOp::Optional),
    (tt![*],        UnOp::Deref),
    (tt![try],      UnOp::Try),
    (tt![comptime], UnOp::Comptime),
]);

/// What a range token says of the range it makes.
#[derive(Clone, Copy)]
pub(super) struct Range {
    pub inclusive: bool,
    /// The end is a count added to the start.
    pub is_count: bool,
}

#[rustfmt::skip]
pub(super) const RANGE: Table<Range> = dispatch::table(&[
    (tt![..],   Range { inclusive: false, is_count: false }),
    (tt![..=],  Range { inclusive: true,  is_count: false }),
    (tt![..+],  Range { inclusive: false, is_count: true }),
    (tt![..+=], Range { inclusive: true,  is_count: true }),
]);
