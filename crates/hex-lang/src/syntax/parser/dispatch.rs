//! Tables keyed by the kind of the token a construct starts with. A table
//! is an array with one slot per `TokenKind`, built at compile time from a
//! list of rows, so finding the rule for the token at the cursor is one
//! index. Two rows for one token stop the build.
//!
//! The tables themselves live with the rules they lead to: `PRIMARY` and
//! `POSTFIX` in `primary`, `ITEMS` in `items`.

use crate::syntax::token::TokenKind;

/// How many token kinds there are at most; `TokenKind` is a `u8`.
const SLOTS: usize = 256;

/// The rule for each token kind, if one starts there.
pub(super) type Table<F> = [Option<F>; SLOTS];

/// The table holding `rows`.
pub(super) const fn table<F: Copy>(rows: &[(TokenKind, F)]) -> Table<F> {
    let mut table = [None; SLOTS];
    let mut index = 0;
    while index < rows.len() {
        let (token, rule) = rows[index];
        assert!(table[token as usize].is_none(), "two rows for one token");
        table[token as usize] = Some(rule);
        index += 1;
    }
    table
}

/// The rule `table` holds for `token`.
#[inline]
pub(super) fn rule<F: Copy>(table: &Table<F>, token: TokenKind) -> Option<F> {
    table[token as usize]
}
