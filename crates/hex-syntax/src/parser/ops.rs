//! Operator tables for the parser. Each table maps a token to the AST
//! operator it produces, so the precedence climbing in `exprs` never names a
//! binary, comparison or compound-assignment operator itself.
//!
//! The binary levels run from `FIRST_BINARY_LEVEL` (loosest, `|`) to
//! `LAST_BINARY_LEVEL` (tightest, `* / %`), one for each rule from `bitor_expr`
//! to `mul_expr` in section 3.3 of the language definition. Every level is left-associative.
//!
//! A row marked `closes_angle` is skipped inside `<...>`, where its token may
//! instead end the list (`>`, `>=`, `>>`, `>>=`).
//!
//! `PREFIX` lists the prefix operators the same way, but for `&`, which may
//! take an origin and so has a rule of its own, `Parser::ref_expr`.
//!
//! `RANGE` lists the range operators.
//!
//! # How to add a binary operator
//!
//! 1. Add the token to `TokenKind`, the `tt!` macro and `describe` in
//!    `token.rs`, and lex it in `Lexer::lex_punct`.
//! 2. Add a `BinOp` variant in `ast.rs`.
//! 3. Add a row to `BINARY` with the operator's level; a new level between
//!    two existing ones means renumbering the rows after it and moving
//!    `LAST_BINARY_LEVEL`.
//! 4. If it has a compound form such as `+=`, add that token and a row to
//!    `COMPOUND`.
//!
//! Which trait method an operator calls is decided by semantic analysis,
//! not here.

use crate::{
    ast::{BinOp, UnOp},
    token::TokenKind,
    tt,
};

pub(super) const FIRST_BINARY_LEVEL: u8 = 7;
pub(super) const LAST_BINARY_LEVEL: u8 = 12;

/// One binary operator at one precedence level.
pub(super) struct BinaryRow {
    pub token: TokenKind,
    pub level: u8,
    pub op: BinOp,
    pub closes_angle: bool,
}

#[rustfmt::skip]
pub(super) const BINARY: &[BinaryRow] = &[
    BinaryRow { token: tt![|], level: 7, op: BinOp::BitOr, closes_angle: false },
    BinaryRow { token: tt![^], level: 8, op: BinOp::BitXor, closes_angle: false },
    BinaryRow { token: tt![&], level: 9, op: BinOp::BitAnd, closes_angle: false },
    BinaryRow { token: tt![<<], level: 10, op: BinOp::Shl, closes_angle: false },
    BinaryRow { token: tt![>>], level: 10, op: BinOp::Shr, closes_angle: true },
    BinaryRow { token: tt![<<|], level: 10, op: BinOp::ShlSat, closes_angle: false },
    BinaryRow { token: tt![+], level: 11, op: BinOp::Add, closes_angle: false },
    BinaryRow { token: tt![-], level: 11, op: BinOp::Sub, closes_angle: false },
    BinaryRow { token: tt![++], level: 11, op: BinOp::Concat, closes_angle: false },
    BinaryRow { token: tt![+%], level: 11, op: BinOp::AddWrap, closes_angle: false },
    BinaryRow { token: tt![-%], level: 11, op: BinOp::SubWrap, closes_angle: false },
    BinaryRow { token: tt![+|], level: 11, op: BinOp::AddSat, closes_angle: false },
    BinaryRow { token: tt![-|], level: 11, op: BinOp::SubSat, closes_angle: false },
    BinaryRow { token: tt![*], level: 12, op: BinOp::Mul, closes_angle: false },
    BinaryRow { token: tt![/], level: 12, op: BinOp::Div, closes_angle: false },
    BinaryRow { token: tt![%], level: 12, op: BinOp::Rem, closes_angle: false },
    BinaryRow { token: tt![*%], level: 12, op: BinOp::MulWrap, closes_angle: false },
    BinaryRow { token: tt![*|], level: 12, op: BinOp::MulSat, closes_angle: false },
];

/// What a comparison-level token builds: a binary comparison, or `is`.
#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Bin(BinOp),
    Is,
}

/// One non-chaining comparison operator.
pub(super) struct ComparisonRow {
    pub token: TokenKind,
    pub op: Comparison,
    pub closes_angle: bool,
}

#[rustfmt::skip]
pub(super) const COMPARISON: &[ComparisonRow] = &[
    ComparisonRow { token: tt![==], op: Comparison::Bin(BinOp::Eq), closes_angle: false },
    ComparisonRow { token: tt![!=], op: Comparison::Bin(BinOp::Ne), closes_angle: false },
    ComparisonRow { token: tt![<], op: Comparison::Bin(BinOp::Lt), closes_angle: false },
    ComparisonRow { token: tt![<=], op: Comparison::Bin(BinOp::Le), closes_angle: false },
    ComparisonRow { token: tt![>], op: Comparison::Bin(BinOp::Gt), closes_angle: true },
    ComparisonRow { token: tt![>=], op: Comparison::Bin(BinOp::Ge), closes_angle: true },
    ComparisonRow { token: tt![is], op: Comparison::Is, closes_angle: false },
];

/// One compound assignment `lhs op= rhs`, which applies `op`.
pub(super) struct CompoundRow {
    pub token: TokenKind,
    pub op: BinOp,
    pub closes_angle: bool,
}

#[rustfmt::skip]
pub(super) const COMPOUND: &[CompoundRow] = &[
    CompoundRow { token: tt![+=], op: BinOp::Add, closes_angle: false },
    CompoundRow { token: tt![-=], op: BinOp::Sub, closes_angle: false },
    CompoundRow { token: tt![*=], op: BinOp::Mul, closes_angle: false },
    CompoundRow { token: tt![/=], op: BinOp::Div, closes_angle: false },
    CompoundRow { token: tt![%=], op: BinOp::Rem, closes_angle: false },
    CompoundRow { token: tt![&=], op: BinOp::BitAnd, closes_angle: false },
    CompoundRow { token: tt![|=], op: BinOp::BitOr, closes_angle: false },
    CompoundRow { token: tt![^=], op: BinOp::BitXor, closes_angle: false },
    CompoundRow { token: tt![<<=], op: BinOp::Shl, closes_angle: false },
    CompoundRow { token: tt![>>=], op: BinOp::Shr, closes_angle: true },
    CompoundRow { token: tt![+%=], op: BinOp::AddWrap, closes_angle: false },
    CompoundRow { token: tt![-%=], op: BinOp::SubWrap, closes_angle: false },
    CompoundRow { token: tt![*%=], op: BinOp::MulWrap, closes_angle: false },
    CompoundRow { token: tt![+|=], op: BinOp::AddSat, closes_angle: false },
    CompoundRow { token: tt![-|=], op: BinOp::SubSat, closes_angle: false },
    CompoundRow { token: tt![*|=], op: BinOp::MulSat, closes_angle: false },
    CompoundRow { token: tt![<<|=], op: BinOp::ShlSat, closes_angle: false },
];

/// One prefix operator: its token, the token after it when it takes two
/// (as `*mut` does), and the operator it builds.
pub(super) struct PrefixRow {
    pub token: TokenKind,
    pub then: Option<TokenKind>,
    pub op: UnOp,
}

/// The prefix operators of `prefix_expr`. A two-token row comes before the
/// one-token row it extends, so it is found first. `not` is not here: it
/// binds looser, at `not_expr`.
#[rustfmt::skip]
pub(super) const PREFIX: &[PrefixRow] = &[
    PrefixRow { token: tt![-],        then: None,          op: UnOp::Neg },
    PrefixRow { token: tt![~],        then: None,          op: UnOp::BitNot },
    PrefixRow { token: tt![?],        then: None,          op: UnOp::Optional },
    PrefixRow { token: tt![*],        then: Some(tt![mut]), op: UnOp::RawMut },
    PrefixRow { token: tt![*],        then: None,          op: UnOp::Deref },
    PrefixRow { token: tt![try],      then: None,          op: UnOp::Try },
    PrefixRow { token: tt![comptime], then: None,          op: UnOp::Comptime },
];

pub(super) struct RangeRow {
    pub token: TokenKind,
    pub inclusive: bool,
    pub count: bool,
}

#[rustfmt::skip]
pub(super) const RANGE: &[RangeRow] = & [
    RangeRow { token: tt![..],   inclusive: false, count: false },
    RangeRow { token: tt![..=],  inclusive: true,  count: false },
    RangeRow { token: tt![..+],  inclusive: false, count: true },
    RangeRow { token: tt![..+=], inclusive: true,  count: true },
];

/// The prefix operator `token` followed by `next` starts, and how many
/// tokens it takes.
pub(super) fn prefix(token: TokenKind, next: TokenKind) -> Option<(UnOp, usize)> {
    PREFIX
        .iter()
        .find(|row| (row.token == token) && row.then.is_none_or(|then| then == next))
        .map(|row| (row.op, if row.then.is_some() { 2 } else { 1 }))
}

pub(super) fn range_op(token: TokenKind) -> Option<(bool, bool)> {
    RANGE
        .iter()
        .find(|row| row.token == token)
        .map(|r| (r.inclusive, r.count))
}

/// Whether `token` starts a prefix operator. `**` is two `*` there.
pub(super) fn is_prefix(token: TokenKind) -> bool {
    (token == tt![**]) || PREFIX.iter().any(|row| row.token == token)
}

/// The binary operator `token` builds at `level`, if any. `in_angles` is
/// true inside `<...>`, where angle-closing tokens are not operators.
pub(super) fn binary(token: TokenKind, level: u8, in_angles: bool) -> Option<BinOp> {
    BINARY
        .iter()
        .find(|row| (row.token == token) && (row.level == level) && !(row.closes_angle && in_angles))
        .map(|row| row.op)
}

/// The comparison `token` builds, if any.
pub(super) fn comparison(token: TokenKind, in_angles: bool) -> Option<Comparison> {
    COMPARISON
        .iter()
        .find(|row| (row.token == token) && !(row.closes_angle && in_angles))
        .map(|row| row.op)
}

/// The operator a compound assignment `token` applies, if any.
pub(super) fn compound(token: TokenKind, in_angles: bool) -> Option<BinOp> {
    COMPOUND
        .iter()
        .find(|row| (row.token == token) && !(row.closes_angle && in_angles))
        .map(|row| row.op)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every binary row sits inside the level range, and no token appears
    /// twice at one level.
    #[test]
    fn binary_rows_are_consistent() {
        for (i, row) in BINARY.iter().enumerate() {
            assert!((FIRST_BINARY_LEVEL..=LAST_BINARY_LEVEL).contains(&row.level));
            for other in &BINARY[(i + 1)..] {
                assert!(!((other.token == row.token) && (other.level == row.level)));
            }
        }
    }

    #[test]
    fn angle_closing_tokens_are_not_operators_inside_angles() {
        assert_eq!(binary(tt![>>], 10, true), None);
        assert_eq!(binary(tt![>>], 10, false), Some(BinOp::Shr));
        assert!(comparison(tt![>], true).is_none());
        assert!(comparison(tt![>=], false).is_some());
        assert_eq!(compound(tt![>>=], true), None);
        assert_eq!(compound(tt![<<=], true), Some(BinOp::Shl));
    }
}
