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
//! 2. Add a variant to `Intrinsic`, its arm `Intrinsic::MyName =>
//!    "my_name"` to `name`, and the variant to `ALL`.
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
    Reify,
    Layout,
    TypeId,
    TypeName,
    SizeOf,
    AlignOf,
    AnyTypeId,
    AnyRef,
    AnyMut,
    Same,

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

/// Every intrinsic, for looking one up by its name.
pub const ALL: &[Intrinsic] = &[
    Intrinsic::Alloc,
    Intrinsic::Copy,
    Intrinsic::WrappingAdd,
    Intrinsic::WrappingSub,
    Intrinsic::WrappingMul,
    Intrinsic::WrappingNeg,
    Intrinsic::TypeInfo,
    Intrinsic::Reify,
    Intrinsic::Layout,
    Intrinsic::TypeId,
    Intrinsic::TypeName,
    Intrinsic::SizeOf,
    Intrinsic::AlignOf,
    Intrinsic::AnyTypeId,
    Intrinsic::AnyRef,
    Intrinsic::AnyMut,
    Intrinsic::Same,
    Intrinsic::AllocN,
    Intrinsic::Read,
    Intrinsic::Bitcast,
    Intrinsic::Overflow,
    Intrinsic::OutOfBounds,
    Intrinsic::CharBoundary,
    Intrinsic::MissingKey,
    Intrinsic::SliceLen,
    Intrinsic::GetUnchecked,
    Intrinsic::GetUncheckedMut,
];

/// The name `which` has in `#[intrinsic(name)]` attributes.
/// Every intrinsic is listed, so a new one cannot be added without its
/// name.
pub fn name(which: Intrinsic) -> &'static str {
    match which {
        Intrinsic::Alloc => "alloc",
        Intrinsic::Copy => "copy",
        Intrinsic::WrappingAdd => "wrapping_add",
        Intrinsic::WrappingSub => "wrapping_sub",
        Intrinsic::WrappingMul => "wrapping_mul",
        Intrinsic::WrappingNeg => "wrapping_neg",
        Intrinsic::TypeInfo => "typeinfo",
        Intrinsic::Reify => "reify",
        Intrinsic::Layout => "layout",
        Intrinsic::TypeId => "typeid",
        Intrinsic::TypeName => "typename",
        Intrinsic::SizeOf => "sizeof",
        Intrinsic::AlignOf => "alignof",
        Intrinsic::AnyTypeId => "any_typeid",
        Intrinsic::AnyRef => "any_ref",
        Intrinsic::AnyMut => "any_mut",
        Intrinsic::Same => "same",
        Intrinsic::AllocN => "allocn",
        Intrinsic::Read => "read",
        Intrinsic::Bitcast => "bitcast",
        Intrinsic::Overflow => "overflow",
        Intrinsic::OutOfBounds => "out_of_bounds",
        Intrinsic::CharBoundary => "char_boundary",
        Intrinsic::MissingKey => "missing_key",
        Intrinsic::SliceLen => "slice_len",
        Intrinsic::GetUnchecked => "get_unchecked",
        Intrinsic::GetUncheckedMut => "get_unchecked_mut",
    }
}

/// The intrinsic named `name` in an `#[intrinsic(name)]` attribute.
pub fn intrinsic(name: &str) -> Option<Intrinsic> {
    ALL.iter().copied().find(|&which| self::name(which) == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_and_intrinsics_are_unique() {
        for (i, &value) in ALL.iter().enumerate() {
            assert_eq!(intrinsic(name(value)), Some(value));
            for &other in &ALL[(i + 1)..] {
                assert_ne!(name(value), name(other));
                assert_ne!(value, other);
            }
        }
        assert_eq!(intrinsic("bitcast"), Some(Intrinsic::Bitcast));
        assert_eq!(intrinsic("nope"), None);
    }
}
