//! The core traits that the compiler implements for built-in types, as a table
//! (spec 6.5). No impl could write these: there are 130 integer types, and
//! anonymous types have any number of parts. Every other built-in type has
//! its impls in `core`.
//!
//! The traits that depend on what a type is made of, such as `Copy` and
//! `Send`, are rules instead (`kinds`).
//!
//! # How to add a row
//!
//! Add the trait's name in `core`, what its argument is, and a test for the
//! types that have it. An impl written for one of them is then an error.

use super::ty::TyKind;

/// How the types of a row implement its trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Row {
    /// The trait has no parameters.
    Plain,
    /// The trait's argument is the type itself, and so is its `Output`.
    Same,
    /// The trait's argument is any integer type. Its `Output` is the type.
    AnyInt,
    /// A type implements the trait when each type in it does.
    Parts,
}

type Test = fn(TyKind) -> bool;

fn is_int(kind: TyKind) -> bool {
    matches!(kind, TyKind::Int { .. } | TyKind::Size { .. })
}

fn is_float(kind: TyKind) -> bool {
    matches!(kind, TyKind::Float { .. })
}

fn is_signed(kind: TyKind) -> bool {
    matches!(kind, TyKind::Int { signed: true, .. } | TyKind::Size { signed: true })
}

fn is_lane(kind: TyKind) -> bool {
    match kind {
        TyKind::Int { bits, .. } => matches!(bits, 8 | 16 | 32 | 64),
        _ => is_int(kind) || is_float(kind),
    }
}

fn is_word(kind: TyKind) -> bool {
    is_lane(kind) && is_int(kind)
}

fn is_record(kind: TyKind) -> bool {
    matches!(kind, TyKind::Record { .. })
}

/// An anonymous union has no default (spec 6.5.6).
fn is_struct(kind: TyKind) -> bool {
    matches!(kind, TyKind::Record { union: false, .. })
}

fn is_fn(kind: TyKind) -> bool {
    matches!(kind, TyKind::Fn { .. } | TyKind::FnDef { .. })
}

fn is_closure(kind: TyKind) -> bool {
    matches!(kind, TyKind::Closure { .. })
}

#[rustfmt::skip]
const ROWS: &[(&str, Row, Test)] = &[
    ("Int",     Row::Plain,  is_int),
    ("Float",   Row::Plain,  is_float),
    ("Lane",    Row::Plain,  is_lane),
    ("Step",    Row::Plain,  is_int),
    ("Word",    Row::Plain,  is_word),
    ("Eq",      Row::Plain,  is_int),
    ("Eq",      Row::Parts,  is_record),
    ("Ord",     Row::Plain,  is_int),
    ("Ord",     Row::Parts,  is_record),
    ("Hash",    Row::Plain,  is_int),
    ("Hash",    Row::Parts,  is_record),
    ("Clone",   Row::Plain,  is_int),
    ("Clone",   Row::Plain,  is_fn),
    ("Clone",   Row::Parts,  is_record),
    ("Debug",   Row::Plain,  is_int),
    ("Debug",   Row::Plain,  is_fn),
    ("Debug",   Row::Plain,  is_closure),
    ("Debug",   Row::Parts,  is_record),
    ("Format",  Row::Plain,  is_int),
    ("Default", Row::Plain,  is_int),
    ("Default", Row::Parts,  is_struct),
    ("Add",     Row::Same,   is_int),
    ("Sub",     Row::Same,   is_int),
    ("Mul",     Row::Same,   is_int),
    ("Div",     Row::Same,   is_int),
    ("Rem",     Row::Same,   is_int),
    ("Neg",     Row::Plain,  is_signed),
    ("BitAnd",  Row::Same,   is_int),
    ("BitOr",   Row::Same,   is_int),
    ("BitXor",  Row::Same,   is_int),
    ("BitNot",  Row::Plain,  is_int),
    ("Shl",     Row::AnyInt, is_int),
    ("Shr",     Row::AnyInt, is_int),
];

/// How a type of the kind `kind` implements the core trait `name`, when the
/// table has it.
pub fn row(name: &str, kind: TyKind) -> Option<Row> {
    let found = ROWS.iter().find(|(row, _, test)| (*row == name) && test(kind));
    found.map(|&(_, row, _)| row)
}
