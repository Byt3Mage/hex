//! What holds tokens together that a macro put beside others.
//!
//! The code of a macro is a run of tokens, and a run that is put into another must not
//! fall apart there: `1 + 2` put before `* 3` is still one value. No bracket is written
//! around it, so the parser is given the ranges beside the tokens. A range counts only where
//! what it holds could start, and nothing else sees that it is there.

use super::{ParseErrorKind, Parser};
use crate::{span::Span, tt};

/// The tokens from the one numbered `start` to the one before `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Group {
    pub start: u32,
    pub end: u32,
    pub holds: Holds,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    /// An expression or a type
    Expr,
    Pattern,
    /// Statements or declarations, as they are around it
    List,
}

/// The groups of one run of tokens, and the one that the parser is in.
#[derive(Default)]
pub(super) struct Groups {
    /// By where they start, and an outer one before those in it
    all: Vec<Group>,
    /// Where the innermost one that is entered starts and ends
    inside: Option<(usize, usize)>,
}

impl Groups {
    pub fn new(mut all: Vec<Group>) -> Groups {
        all.sort_by_key(|group| (group.start, std::cmp::Reverse(group.end)));
        Groups { all, inside: None }
    }

    /// The number of the token that nothing in the group goes past.
    #[inline]
    pub fn limit(&self) -> usize {
        self.inside.map_or(usize::MAX, |(_, end)| end)
    }

    /// Where the outermost group that starts at `pos`, holds `holds`, and is not entered
    /// ends.
    #[inline]
    fn starting(&self, pos: usize, holds: Holds) -> Option<usize> {
        if self.all.is_empty() {
            return None;
        }
        let first = self.all.partition_point(|group| (group.start as usize) < pos);
        self.all[first..]
            .iter()
            .take_while(|group| group.start as usize == pos)
            .filter(|group| group.holds == holds)
            .map(|group| group.end as usize)
            .find(|&end| self.inside.is_none_or(|(start, limit)| (start != pos) || (end < limit)))
    }
}

impl Parser<'_> {
    /// Where the group that holds `holds` ends, when one starts at the cursor.
    #[inline]
    pub(super) fn group(&self, holds: Holds) -> Option<usize> {
        self.groups.starting(self.pos, holds)
    }

    /// Runs `read` on what the group at the cursor holds, which ends at `end`. It must read
    /// all of it.
    pub(super) fn in_group<T>(&mut self, end: usize, read: impl FnOnce(&mut Self) -> T) -> T {
        let around = self.groups.inside.replace((self.pos, end));
        let found = read(self);
        if self.pos != end {
            let token = self.token();
            let expected = "the end of what the macro gives";
            self.error(ParseErrorKind::Expected { expected, found: token.kind }, token.span);
            self.pos = end;
            self.last_end = self.tokens[end - 1].span.end;
        }
        self.groups.inside = around;
        found
    }

    /// Where the bracket at the cursor is closed: the number of the token that does. A bracket
    /// that is never closed, or not by its own kind, is reported.
    pub(super) fn bracketed(&mut self) -> Option<usize> {
        let mut open: Vec<(crate::token::TokenKind, Span)> = Vec::new();
        let last = self.groups.limit().min(self.tokens.len() - 1);
        for at in self.pos..last {
            let token = self.tokens[at];
            let close = match token.kind {
                tt!['('] => tt![')'],
                tt!['['] => tt![']'],
                tt!['{'] => tt!['}'],
                tt![')'] | tt![']'] | tt!['}'] => {
                    let (wanted, _) = open.pop()?;
                    if wanted != token.kind {
                        let kind = ParseErrorKind::Expected { expected: wanted.describe(), found: token.kind };
                        self.error(kind, token.span);
                        return None;
                    }
                    if open.is_empty() {
                        return Some(at);
                    }
                    continue;
                }
                _ => continue,
            };
            open.push((close, token.span));
        }
        let span = open.last().map_or(self.token().span, |&(_, span)| span);
        self.error(ParseErrorKind::NeverClosed, span);
        None
    }

    /// Goes past every token up to the one numbered `end`. The doc comments of these are not
    /// misplaced.
    pub(super) fn skip_to(&mut self, end: usize) {
        let inside = self.docs.iter().map(|doc| doc.token);
        let mut tokens: Vec<u32> = inside
            .filter(|&token| (token as usize >= self.pos) && ((token as usize) <= end))
            .filter(|token| self.documented.binary_search(token).is_err())
            .collect();
        tokens.dedup();
        self.documented.extend(tokens);
        while self.pos < end {
            self.advance();
        }
    }
}
