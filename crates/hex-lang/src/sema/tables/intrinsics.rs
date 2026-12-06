//! The intrinsics: functions and types whose behaviour the compiler
//! supplies. Each is declared in `core.hxl` with `#[intrinsic(name)]`, so it
//! is type-checked like any other declaration; this table maps the name in
//! the attribute to the `Intrinsic` value that later passes act on.
//!
//! # How to add an intrinsic
//!
//! 1. Declare it in `core.hxl` with `#[intrinsic(my_name)]` and its full
//!    signature, and no body.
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
    // Types.
    Vec,
    String,

    // Builtins called as `@name(...)`.
    Alloc,
    Replace,
    Swap,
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

    // What `vec`, `string` and `str` are built on, private to `core`.
    AllocN,
    Read,
    StrUnchecked,
    OutOfBounds,
    CharBoundary,

    // Lengths and views, each a load or less.
    SliceLen,
    VecLen,
    VecCapacity,
    VecIsEmpty,
    StringLen,
    StrLen,
    StrAsBytes,

    // Primitive conversions.
    F32ToBits,
    F64ToBits,
    CharFromU32,

    // Output, private to `core`.
    Write,
    FloatText,
}

pub const INTRINSICS: &[(&str, Intrinsic)] = &[
    ("vec", Intrinsic::Vec),
    ("string", Intrinsic::String),
    ("alloc", Intrinsic::Alloc),
    ("replace", Intrinsic::Replace),
    ("swap", Intrinsic::Swap),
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
    ("str_unchecked", Intrinsic::StrUnchecked),
    ("out_of_bounds", Intrinsic::OutOfBounds),
    ("char_boundary", Intrinsic::CharBoundary),
    ("slice_len", Intrinsic::SliceLen),
    ("vec_len", Intrinsic::VecLen),
    ("vec_capacity", Intrinsic::VecCapacity),
    ("vec_is_empty", Intrinsic::VecIsEmpty),
    ("string_len", Intrinsic::StringLen),
    ("str_len", Intrinsic::StrLen),
    ("str_as_bytes", Intrinsic::StrAsBytes),
    ("f32_to_bits", Intrinsic::F32ToBits),
    ("f64_to_bits", Intrinsic::F64ToBits),
    ("char_from_u32", Intrinsic::CharFromU32),
    ("write", Intrinsic::Write),
    ("float_text", Intrinsic::FloatText),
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
        assert_eq!(intrinsic("vec_len"), Some(Intrinsic::VecLen));
        assert_eq!(intrinsic("nope"), None);
    }
}
