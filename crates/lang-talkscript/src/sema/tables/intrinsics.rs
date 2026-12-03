//! The intrinsics: functions and types whose behaviour the compiler
//! supplies. Each is declared in `core.tks` with `#[intrinsic(name)]`, so it
//! is type-checked like any other declaration; this table maps the name in
//! the attribute to the `Intrinsic` value that later passes act on.
//!
//! # How to add an intrinsic
//!
//! 1. Declare it in `core.tks` with `#[intrinsic(my_name)]` and its full
//!    signature, and no body.
//! 2. Add a variant to `Intrinsic` and a row `("my_name", Intrinsic::MyName)`
//!    to `INTRINSICS`.
//! 3. Give the variant its meaning where it is lowered.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Intrinsic {
    // Types.
    Vec,
    String,

    // Builtins called as `@name(...)`.
    Alloc,
    Replace,
    Swap,
    Take,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingNeg,

    // `Vec(T)` methods.
    VecNew,
    VecWithCapacity,
    VecLen,
    VecCapacity,
    VecIsEmpty,
    VecPush,
    VecPop,
    VecInsert,
    VecRemove,
    VecSwapRemove,
    VecTruncate,
    VecClear,
    VecAppend,
    VecExtend,
    VecReserve,
    VecShrinkToFit,

    // `String` methods.
    StringNew,
    StringFrom,
    StringFromUtf8,
    StringLen,
    StringAsStr,
    StringAsBytes,
    StringIntoBytes,
    StringPush,
    StringPushStr,
    StringClear,
    StringTruncate,

    // `str` methods and comparisons.
    StrLen,
    StrAsBytes,
    StrFromUtf8,
    StrEq,
    StrCmp,
}

pub const INTRINSICS: &[(&str, Intrinsic)] = &[
    ("vec", Intrinsic::Vec),
    ("string", Intrinsic::String),
    ("alloc", Intrinsic::Alloc),
    ("replace", Intrinsic::Replace),
    ("swap", Intrinsic::Swap),
    ("take", Intrinsic::Take),
    ("wrapping_add", Intrinsic::WrappingAdd),
    ("wrapping_sub", Intrinsic::WrappingSub),
    ("wrapping_mul", Intrinsic::WrappingMul),
    ("wrapping_neg", Intrinsic::WrappingNeg),
    ("vec_new", Intrinsic::VecNew),
    ("vec_with_capacity", Intrinsic::VecWithCapacity),
    ("vec_len", Intrinsic::VecLen),
    ("vec_capacity", Intrinsic::VecCapacity),
    ("vec_is_empty", Intrinsic::VecIsEmpty),
    ("vec_push", Intrinsic::VecPush),
    ("vec_pop", Intrinsic::VecPop),
    ("vec_insert", Intrinsic::VecInsert),
    ("vec_remove", Intrinsic::VecRemove),
    ("vec_swap_remove", Intrinsic::VecSwapRemove),
    ("vec_truncate", Intrinsic::VecTruncate),
    ("vec_clear", Intrinsic::VecClear),
    ("vec_append", Intrinsic::VecAppend),
    ("vec_extend", Intrinsic::VecExtend),
    ("vec_reserve", Intrinsic::VecReserve),
    ("vec_shrink_to_fit", Intrinsic::VecShrinkToFit),
    ("string_new", Intrinsic::StringNew),
    ("string_from", Intrinsic::StringFrom),
    ("string_from_utf8", Intrinsic::StringFromUtf8),
    ("string_len", Intrinsic::StringLen),
    ("string_as_str", Intrinsic::StringAsStr),
    ("string_as_bytes", Intrinsic::StringAsBytes),
    ("string_into_bytes", Intrinsic::StringIntoBytes),
    ("string_push", Intrinsic::StringPush),
    ("string_push_str", Intrinsic::StringPushStr),
    ("string_clear", Intrinsic::StringClear),
    ("string_truncate", Intrinsic::StringTruncate),
    ("str_len", Intrinsic::StrLen),
    ("str_as_bytes", Intrinsic::StrAsBytes),
    ("str_from_utf8", Intrinsic::StrFromUtf8),
    ("str_eq", Intrinsic::StrEq),
    ("str_cmp", Intrinsic::StrCmp),
];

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
        assert_eq!(intrinsic("vec_push"), Some(Intrinsic::VecPush));
        assert_eq!(intrinsic("nope"), None);
    }
}
