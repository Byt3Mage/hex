//! The core traits that the compiler implements for built-in types, as a table
//! (spec 6.5). No impl could write these: there are too many integer types,
//! and anonymous types have any number of parts.
//!
//! The traits that depend on what a type is made of, such as `Copy` and
//! `Send`, are rules instead (`kinds`).
//!
//! # How to add a row
//!
//! Add the trait's name in `core`, what its argument is, and a test for the
//! types that have it. An impl written for one of them is then an error.

use super::{ty::TyKind, values};
use crate::db::Db;

/// How the types of a row implement its trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Row {
    /// The trait has no parameters.
    Plain,
    /// The trait's argument is the type itself, and so is its `Output` if it
    /// has one.
    Same,
    /// The trait's argument is any integer type. Its `Output`, if it has one,
    /// is the type.
    AnyInt,
    /// A type implements the trait when each type in it does.
    Parts,
}

type Test = fn(&Db, TyKind) -> bool;

fn is_int(_: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Int { .. } | TyKind::Size { .. })
}

fn is_float(_: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Float { .. })
}

fn is_number(db: &Db, kind: TyKind) -> bool {
    is_int(db, kind) || is_float(db, kind)
}

fn is_signed(db: &Db, kind: TyKind) -> bool {
    is_float(db, kind) || matches!(kind, TyKind::Int { signed: true, .. } | TyKind::Size { signed: true })
}

fn is_int_or_bool(db: &Db, kind: TyKind) -> bool {
    is_int(db, kind) || (kind == TyKind::Bool)
}

fn is_lane(db: &Db, kind: TyKind) -> bool {
    match kind {
        TyKind::Int { bits, .. } => matches!(bits, 8 | 16 | 32 | 64),
        _ => is_number(db, kind),
    }
}

fn is_scalar(db: &Db, kind: TyKind) -> bool {
    is_number(db, kind)
        || matches!(kind, TyKind::Bool | TyKind::Char | TyKind::Void | TyKind::Never)
        || is_tag(db, kind)
}

/// A declared union that is only its tag, and so is compared, hashed, and
/// copied as one (spec 5.3.2). An anonymous one has these by its parts.
fn is_tag(db: &Db, kind: TyKind) -> bool {
    match kind {
        TyKind::Named { def, .. } => values::is_plain_tag(db, def),
        _ => false,
    }
}

fn is_raw(_: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Raw { .. })
}

/// The types with a default whatever they are made of (spec 6.5.6).
fn has_plain_default(db: &Db, kind: TyKind) -> bool {
    is_number(db, kind) || matches!(kind, TyKind::Bool | TyKind::Char | TyKind::Void | TyKind::Optional(_))
}

fn is_defaulted_by_parts(_: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Array(..) | TyKind::Record { union: false, .. })
}

fn is_compared_by_parts(db: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Slice(_)) || is_cloned_by_parts(db, kind)
}

/// The types whose clone is a copy, whatever they are made of.
fn is_cloned_whole(db: &Db, kind: TyKind) -> bool {
    let is_pointer = matches!(
        kind,
        TyKind::Ref { mutable: false, .. } | TyKind::Raw { .. } | TyKind::Fn { .. }
    );
    is_scalar(db, kind) || is_pointer || matches!(kind, TyKind::Simd(..))
}

fn is_cloned_by_parts(_: &Db, kind: TyKind) -> bool {
    matches!(kind, TyKind::Optional(_) | TyKind::Array(..) | TyKind::Record { .. })
}

#[rustfmt::skip]
const ROWS: &[(&str, Row, Test)] = &[
    ("Int",    Row::Plain,  is_int),
    ("Float",  Row::Plain,  is_float),
    ("Lane",   Row::Plain,  is_lane),
    ("Eq",     Row::Plain,  is_scalar),
    ("Eq",     Row::Plain,  is_raw),
    ("Eq",     Row::Parts,  is_compared_by_parts),
    ("Ord",    Row::Plain,  is_scalar),
    ("Ord",    Row::Parts,  is_compared_by_parts),
    ("Hash",   Row::Plain,  is_scalar),
    ("Hash",   Row::Parts,  is_compared_by_parts),
    ("Clone",  Row::Plain,  is_cloned_whole),
    ("Clone",  Row::Parts,  is_cloned_by_parts),
    ("Default", Row::Plain, has_plain_default),
    ("Default", Row::Parts, is_defaulted_by_parts),
    ("Add",    Row::Same,   is_number),
    ("Sub",    Row::Same,   is_number),
    ("Mul",    Row::Same,   is_number),
    ("Div",    Row::Same,   is_number),
    ("Rem",    Row::Same,   is_number),
    ("AddAssign",    Row::Same,   is_number),
    ("SubAssign",    Row::Same,   is_number),
    ("MulAssign",    Row::Same,   is_number),
    ("DivAssign",    Row::Same,   is_number),
    ("RemAssign",    Row::Same,   is_number),
    ("BitAndAssign", Row::Same,   is_int_or_bool),
    ("BitOrAssign",  Row::Same,   is_int_or_bool),
    ("BitXorAssign", Row::Same,   is_int_or_bool),
    ("ShlAssign",    Row::AnyInt, is_int),
    ("ShrAssign",    Row::AnyInt, is_int),
    ("Neg",    Row::Plain,  is_signed),
    ("BitAnd", Row::Same,   is_int_or_bool),
    ("BitOr",  Row::Same,   is_int_or_bool),
    ("BitXor", Row::Same,   is_int_or_bool),
    ("BitNot", Row::Plain,  is_int),
    ("Shl",    Row::AnyInt, is_int),
    ("Shr",    Row::AnyInt, is_int),
];

/// How a type of the kind `kind` implements the core trait `name`, when the
/// table has it.
pub fn row(name: &str, db: &Db, kind: TyKind) -> Option<Row> {
    let found = ROWS.iter().find(|(row, _, test)| (*row == name) && test(db, kind));
    found.map(|&(_, row, _)| row)
}
