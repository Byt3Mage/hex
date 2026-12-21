//! Values in types: an array's length, and the arguments of value
//! parameters, as the `4` of `[int; 4]` or the `N + 1` of `S(N + 1)`
//! (spec 5.4.5). Such a value is computed exactly (see `poly`), and the
//! result must be a value of the type where it is used: a length is a
//! non-negative `int`, and an argument a value of its parameter's type.
//! This module says which values a type has, so every place that makes a
//! value in a type checks it the same way: type lowering where it is
//! written, and substitution when generic parameters are given values.
//! An enum's variants are values of its backing type in the same way
//! (spec 5.3.2).

use super::{
    display,
    items::AdtKind,
    ty::{Prim, TyId, TyKind},
};
use crate::db::Db;

/// What kind of value a value parameter's type holds. Values of each
/// kind are kept as integers: `bool` as 0 or 1, `char` as its scalar
/// value, an enum as its variant's value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Class {
    /// An integer type, with its range.
    Int {
        min: i128,
        max: i128,
    },
    Bool,
    Char,
    /// A plain enum: the value is one of its variants' values.
    Enum(Box<[i128]>),
    /// Any other type, whose values are computed whole and compared by
    /// what they hold (see `poly`), not kept as integers.
    Other,
}

/// The inclusive range of an integer primitive, or `None` for other
/// types.
pub fn int_range(prim: Prim) -> Option<(i128, i128)> {
    Some(match prim {
        Prim::I8 => (i128::from(i8::MIN), i128::from(i8::MAX)),
        Prim::I16 => (i128::from(i16::MIN), i128::from(i16::MAX)),
        Prim::I32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        Prim::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
        Prim::U8 => (0, i128::from(u8::MAX)),
        Prim::U16 => (0, i128::from(u16::MAX)),
        Prim::U32 => (0, i128::from(u32::MAX)),
        Prim::U64 => (0, i128::from(u64::MAX)),
        Prim::Bool | Prim::Char | Prim::Void | Prim::Never | Prim::F32 | Prim::F64 | Prim::Str | Prim::Module => {
            return None;
        }
    })
}

/// The class of the type `ty`.
pub fn class(db: &mut Db, ty: TyId) -> Class {
    match db.types.kind(ty) {
        TyKind::Prim(Prim::Bool) => Class::Bool,
        TyKind::Prim(Prim::Char) => Class::Char,
        TyKind::Prim(prim) => match int_range(prim) {
            Some((min, max)) => Class::Int { min, max },
            None => Class::Other,
        },
        TyKind::Enum { variants, .. } => Class::Enum(db.types.list(variants).iter().map(|&(_, value)| value).collect()),
        TyKind::Named { def, .. } => match &db.adt(def).kind {
            AdtKind::Enum { variants, .. } => Class::Enum(variants.iter().map(|&(_, value)| value).collect()),
            _ => Class::Other,
        },
        _ => Class::Other,
    }
}

impl Class {
    /// Whether `value` is a value of the type. A type of class `Other`
    /// holds no values kept as integers, so it has none.
    pub fn holds(&self, value: i128) -> bool {
        match self {
            Class::Int { min, max } => (*min..=*max).contains(&value),
            Class::Bool => matches!(value, 0 | 1),
            Class::Char => u32::try_from(value).ok().and_then(char::from_u32).is_some(),
            Class::Enum(values) => values.contains(&value),
            Class::Other => false,
        }
    }
}

/// `None` when `value` is a value of `ty`, and otherwise the message's
/// text for it: the value, and the type.
pub fn mismatch(db: &mut Db, value: i128, ty: TyId) -> Option<(String, String)> {
    match class(db, ty).holds(value) {
        true => None,
        false => Some((value.to_string(), display::show(db, ty))),
    }
}

/// The values an array's length may have: a non-negative `int`.
pub const LENGTH: Class = Class::Int { min: 0, max: i64::MAX as i128 };
