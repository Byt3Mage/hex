//! The sets of pattern types (spec 5.10): `u8 is 0..10 | 20` is a `u8` that is one of the
//! values in the set after the `is`.
//!
//! A range in a set goes from its first value up to, and not including, its end, both kept
//! as values in types are, so that an end may name a parameter. A set has one form, which
//! makes types with the same values one type: first the ranges that are known, in order,
//! with no value in two of them and none that touch, and then those that are not.

use hex_syntax::list::List;

use super::{
    TypeErrorKind,
    layout::Unused,
    ty::{TyId, TyKind, Types, ValueId},
    value::Value,
};
use crate::db::Db;

/// From the first value up to the second, which is not in it.
pub type Range = (ValueId, ValueId);

/// The code points that are no `char`.
const SURROGATES: Known = (0xD800, 0xE000);
const LAST_CHAR: i128 = char::MAX as i128;

/// A range that names no parameter.
pub type Known = (i128, i128);

impl Types {
    /// The pattern type with the values of `base` that are in `ranges`.
    pub fn pattern(&mut self, base: TyId, ranges: &[Range]) -> TyKind {
        let mut known: Vec<Known> = Vec::with_capacity(ranges.len());
        let mut open: Vec<Range> = Vec::new();
        for &(start, end) in ranges {
            match (self.value(start).as_constant(), self.value(end).as_constant()) {
                (Some(start), Some(end)) => known.push((start, end)),
                _ => open.push((start, end)),
            }
        }
        if self.kind(base) == TyKind::Char {
            known = without(&known, SURROGATES);
        }
        let mut set: Vec<Range> = Vec::with_capacity(ranges.len());
        for (start, end) in joined(known) {
            set.push((
                self.intern_value(Value::constant(start)),
                self.intern_value(Value::constant(end)),
            ));
        }
        open.sort_by(|a, b| (self.value(a.0), self.value(a.1)).cmp(&(self.value(b.0), self.value(b.1))));
        open.dedup();
        set.extend(open);
        TyKind::Pattern { base, set: self.list_of(&set) }
    }

    /// The type that a pattern type is on, and any other type itself.
    pub fn base(&self, ty: TyId) -> TyId {
        match self.kind(ty) {
            TyKind::Pattern { base, .. } => base,
            _ => ty,
        }
    }

    /// The ranges of `set`. `None` when one names something that is not known.
    pub fn known_set(&self, set: List<Range>) -> Option<Vec<Known>> {
        let value = |id| self.value(id).as_constant();
        self.list(set)
            .iter()
            .map(|&(start, end)| Some((value(start)?, value(end)?)))
            .collect()
    }

    /// Whether `value` is in `set`. `None` when that depends on a parameter.
    pub fn holds(&self, set: List<Range>, value: i128) -> Option<bool> {
        let mut answer = Some(false);
        for &(start, end) in self.list(set) {
            match (self.value(start).as_constant(), self.value(end).as_constant()) {
                (Some(start), Some(end)) if (start..end).contains(&value) => return Some(true),
                (Some(_), Some(_)) => {}
                _ => answer = None,
            }
        }
        answer
    }

    /// Whether each value of the pattern type or integer type `from` is one of the pattern
    /// type `to`, both on one type and with known sets.
    pub fn is_within(&self, from: TyId, to: TyId) -> bool {
        let (TyKind::Pattern { base: a, set: from }, TyKind::Pattern { base: b, set: to }) =
            (self.kind(from), self.kind(to))
        else {
            return false;
        };
        let (Some(from), Some(to)) = (self.known_set(from), self.known_set(to)) else { return false };
        let is_in = |&(start, end): &Known| to.iter().any(|&(first, past)| (first <= start) && (end <= past));
        (a == b) && from.iter().all(is_in)
    }
}

/// `ranges` in order, each two that touch as one, and no empty ones.
fn joined(mut ranges: Vec<Known>) -> Vec<Known> {
    ranges.retain(|&(start, end)| start < end);
    ranges.sort_unstable();
    let mut out: Vec<Known> = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        match out.last_mut() {
            Some((_, last)) if start <= *last => *last = (*last).max(end),
            _ => out.push((start, end)),
        }
    }
    out
}

/// `ranges` without the values of `hole`.
fn without(ranges: &[Known], hole: Known) -> Vec<Known> {
    let parts = |&(start, end): &Known| [(start, end.min(hole.0)), (start.max(hole.1), end)];
    ranges.iter().flat_map(parts).collect()
}

/// The first value of an integer type or `char`, and the one past its last.
pub fn limits(db: &Db, base: TyId) -> Option<Known> {
    let (signed, bits) = match db.types.kind(base) {
        TyKind::Int { signed, bits } => (signed, u32::from(bits)),
        TyKind::Size { signed } => (signed, db.target().word_bits()),
        TyKind::Char => return Some((0, LAST_CHAR + 1)),
        _ => return None,
    };
    Some(match signed {
        true => (-(1i128 << (bits - 1)), 1i128 << (bits - 1)),
        false => (0, 1i128 << bits),
    })
}

/// The ranges of all values of `ty`, an integer type, `char`, or a pattern type whose set
/// is known.
pub fn ranges(db: &Db, ty: TyId) -> Option<Vec<Known>> {
    match db.types.kind(ty) {
        TyKind::Pattern { set, .. } => db.types.known_set(set),
        TyKind::Char => Some(without(&[limits(db, ty)?], SURROGATES)),
        _ => Some(vec![limits(db, ty)?]),
    }
}

/// The error for a known range of `set` that goes past what `base` has.
pub fn misplaced(db: &Db, base: TyId, set: List<Range>) -> Option<TypeErrorKind> {
    let (least, past) = limits(db, base)?;
    let bounds = |&(start, end): &Range| {
        let value = |id| db.types.value(id).as_constant();
        let start = value(start).filter(|&start| (start < least) || (start >= past));
        start.or_else(|| value(end).filter(|&end| end > past).map(|end| end - 1))
    };
    let value = db.types.list(set).iter().find_map(bounds)?;
    Some(TypeErrorKind::NotAValueOf { value: value.to_string(), ty: db.show(base) })
}

/// The values that a type of `bytes` bytes, whose values are in `ranges`, never stores: those
/// from 0 on when there are any, and otherwise the longest run.
pub fn unused(ranges: &[Known], bytes: u64) -> Option<Unused> {
    let count = 1i128 << (bytes * 8);
    // As they are stored: a negative value is one near the largest.
    let mut used: Vec<Known> = Vec::with_capacity(ranges.len() + 1);
    for &(start, end) in ranges {
        used.push((start.max(0), end));
        used.push((start + count, end.min(0) + count));
    }
    let mut free: Vec<Known> = Vec::with_capacity(used.len() + 1);
    let mut next = 0;
    for (start, end) in joined(used) {
        free.push((next, start));
        next = end;
    }
    free.push((next, count));
    free.retain(|&(start, end)| start < end);
    let from_zero = free.first().copied().filter(|&(start, _)| start == 0);
    let (start, end) = from_zero.or_else(|| free.into_iter().max_by_key(|&(start, end)| (end - start, -start)))?;
    Some(Unused {
        offset: 0,
        bytes,
        first: start as u64,
        // A type with no value leaves more than a `u64` counts.
        count: u64::try_from(end - start).unwrap_or(u64::MAX),
    })
}

/// `set` as it could be written after `T is`, where `T` is `base`.
pub fn show(db: &Db, base: TyId, set: List<Range>) -> String {
    let is_char = db.types.kind(base) == TyKind::Char;
    let (least, past) = limits(db, base).unwrap_or((0, 0));
    let value = |value: i128| match u32::try_from(value).ok().and_then(char::from_u32) {
        Some(value) if is_char => format!("{value:?}"),
        _ => value.to_string(),
    };
    let mut parts: Vec<String> = Vec::with_capacity(set.len().max(1));
    let mut known: Vec<Known> = Vec::new();
    for &(start, end) in db.types.list(set) {
        match (db.types.value(start).as_constant(), db.types.value(end).as_constant()) {
            // What is left out between two ranges of a `char` is nothing.
            (Some(start), Some(end)) => match known.last_mut() {
                Some((_, last)) if is_char && (*last, start) == SURROGATES => *last = end,
                _ => known.push((start, end)),
            },
            (Some(start), None) if (start == least) && (least < 0) => {
                parts.push(format!("..{}", db.show_value(end)));
            }
            (None, Some(end)) if end == past => parts.push(format!("{}..", db.show_value(start))),
            _ => parts.push(format!("{}..{}", db.show_value(start), db.show_value(end))),
        }
    }
    let known = known.into_iter().map(|(start, end)| match (start, end) {
        _ if end == past => format!("{}..", value(start)),
        _ if end == (start + 1) => value(start),
        _ if (start == least) && (least < 0) => format!("..{}", value(end)),
        _ if is_char => format!("{}..={}", value(start), value(end - 1)),
        _ => format!("{}..{}", value(start), value(end)),
    });
    parts.splice(0..0, known);
    match parts.is_empty() {
        true => format!("{0}..{0}", value(0)),
        false => parts.join(" | "),
    }
}
