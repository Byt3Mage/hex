//! The intrinsics: functions whose behaviour the compiler
//! supplies. Each is declared in `core` with `#[intrinsic(name)]`, so it
//! is type-checked like any other declaration; this table maps the name in
//! the attribute to the `Intrinsic` value that later passes act on.
//!
//! # How to add an intrinsic
//!
//! 1. Declare it in its module of `core` (`core/*.hxl`) with
//!    `#[intrinsic(my_name)]` and its full signature, and no body, and bind
//!    it in `core.hxl`.
//! 2. Add a variant to `Intrinsic` and a row `("my_name", Intrinsic::MyName)`
//!    to `INTRINSICS`.
//! 3. Build. Each later stage matches on every intrinsic with no catch-all,
//!    so the compiler lists the places that need an arm:
//!    `mir::tables::intrinsic_ops` (an operation or a constant, or kept),
//!    `mir::tables::intrinsic_stores` (arguments kept past the call), and,
//!    for a kept one, `comptime::tables::intrinsics` and
//!    `codegen::tables::intrinsics`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Intrinsic {
    // Builtins called as `@name(...)`.
    Alloc,
    Copy,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingNeg,
    TypeInfo,
    TypeName,
    SizeOf,
    AlignOf,
    AnyTypeInfo,
    AnyRef,
    AnyMut,

    // What `List`, `String`, `str` and the iterators are built on,
    // private to `core`.
    AllocN,
    Read,
    Bitcast,
    Overflow,
    OutOfBounds,
    CharBoundary,
    MissingKey,

    // The length of a slice, which MIR reads directly.
    SliceLen,

    // An element of a slice without the bounds check, which MIR borrows
    // directly. Private to `core`.
    GetUnchecked,
    GetUncheckedMut,
}

pub const INTRINSICS: &[(&str, Intrinsic)] = &[
    ("alloc", Intrinsic::Alloc),
    ("copy", Intrinsic::Copy),
    ("wrapping_add", Intrinsic::WrappingAdd),
    ("wrapping_sub", Intrinsic::WrappingSub),
    ("wrapping_mul", Intrinsic::WrappingMul),
    ("wrapping_neg", Intrinsic::WrappingNeg),
    ("typeinfo", Intrinsic::TypeInfo),
    ("typename", Intrinsic::TypeName),
    ("sizeof", Intrinsic::SizeOf),
    ("alignof", Intrinsic::AlignOf),
    ("any_type_info", Intrinsic::AnyTypeInfo),
    ("any_ref", Intrinsic::AnyRef),
    ("any_mut", Intrinsic::AnyMut),
    ("allocn", Intrinsic::AllocN),
    ("read", Intrinsic::Read),
    ("bitcast", Intrinsic::Bitcast),
    ("overflow", Intrinsic::Overflow),
    ("out_of_bounds", Intrinsic::OutOfBounds),
    ("char_boundary", Intrinsic::CharBoundary),
    ("missing_key", Intrinsic::MissingKey),
    ("slice_len", Intrinsic::SliceLen),
    ("get_unchecked", Intrinsic::GetUnchecked),
    ("get_unchecked_mut", Intrinsic::GetUncheckedMut),
];

/// The name `which` has in `#[intrinsic(name)]` attributes.
pub fn name(which: Intrinsic) -> &'static str {
    INTRINSICS
        .iter()
        .find(|(_, i)| *i == which)
        .map(|(n, _)| *n)
        .expect("every intrinsic has a row in INTRINSICS")
}

/// The intrinsic named `name` in an `#[intrinsic(name)]` attribute.
pub fn intrinsic(name: &str) -> Option<Intrinsic> {
    INTRINSICS.iter().find(|(n, _)| *n == name).map(|(_, i)| *i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_and_intrinsics_are_unique() {
        for (i, (name, value)) in INTRINSICS.iter().enumerate() {
            for (other_name, other_value) in &INTRINSICS[(i + 1)..] {
                assert_ne!(name, other_name);
                assert_ne!(value, other_value);
            }
        }
        assert_eq!(intrinsic("bitcast"), Some(Intrinsic::Bitcast));
        assert_eq!(intrinsic("nope"), None);
    }
}
