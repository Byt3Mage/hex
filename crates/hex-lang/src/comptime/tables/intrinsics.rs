//! The function that runs each intrinsic at compile time. An intrinsic
//! without a row cannot run at compile time: calling it is an error that
//! names it.
//!
//! Intrinsics that lower to MIR operations or constants
//! (`mir::tables::intrinsic_ops`) never reach the interpreter, and the
//! type intrinsics `vec` and `string` are never called; none of them has a
//! row.
//!
//! # How to add a row
//!
//! Write a function `fn(&mut Machine, Call) -> Result<Vec<u8>, ComptimeError>`
//! that gives the bytes of the result, in `comptime::intrinsics` or, for
//! `Vec`, `String` and `str`, in `comptime::vec`, and add a row naming the
//! intrinsic and the function.

use crate::{
    comptime::{Machine, errors::ComptimeError, intrinsics as misc, vec},
    sema::{tables::intrinsics::Intrinsic, ty::TyId},
};

/// One call of an intrinsic: the bytes of each argument, their types, and
/// the type of the result.
pub struct Call {
    pub args: Vec<Vec<u8>>,
    pub tys: Vec<TyId>,
    pub ret: TyId,
}

pub type Run = fn(&mut Machine, Call) -> Result<Vec<u8>, ComptimeError>;

#[rustfmt::skip]
const RUNS: &[(Intrinsic, Run)] = &[
    (Intrinsic::Alloc,           misc::alloc),
    (Intrinsic::Replace,         misc::replace),
    (Intrinsic::Swap,            misc::swap),
    (Intrinsic::AnyTypeInfo,     misc::any_type_info),
    (Intrinsic::F32ToBits,       misc::to_bits),
    (Intrinsic::F64ToBits,       misc::to_bits),
    (Intrinsic::CharFromU32,     misc::char_from_u32),
    (Intrinsic::VecNew,          vec::vec_new),
    (Intrinsic::VecWithCapacity, vec::vec_with_capacity),
    (Intrinsic::VecLen,          vec::vec_len),
    (Intrinsic::VecCapacity,     vec::vec_capacity),
    (Intrinsic::VecIsEmpty,      vec::vec_is_empty),
    (Intrinsic::VecPush,         vec::vec_push),
    (Intrinsic::VecPop,          vec::vec_pop),
    (Intrinsic::VecInsert,       vec::vec_insert),
    (Intrinsic::VecRemove,       vec::vec_remove),
    (Intrinsic::VecSwapRemove,   vec::vec_swap_remove),
    (Intrinsic::VecTruncate,     vec::vec_truncate),
    (Intrinsic::VecClear,        vec::vec_clear),
    (Intrinsic::VecAppend,       vec::vec_append),
    (Intrinsic::VecExtend,       vec::vec_extend),
    (Intrinsic::VecReserve,      vec::vec_reserve),
    (Intrinsic::VecShrinkToFit,  vec::vec_shrink_to_fit),
    (Intrinsic::StringNew,       vec::vec_new),
    (Intrinsic::StringFrom,      vec::string_from),
    (Intrinsic::StringFromUtf8,  vec::string_from_utf8),
    (Intrinsic::StringLen,       vec::vec_len),
    (Intrinsic::StringAsStr,     vec::string_view),
    (Intrinsic::StringAsBytes,   vec::string_view),
    (Intrinsic::StringIntoBytes, vec::string_into_bytes),
    (Intrinsic::StringPush,      vec::string_push),
    (Intrinsic::StringPushStr,   vec::string_push_str),
    (Intrinsic::StringClear,     vec::vec_clear),
    (Intrinsic::StringTruncate,  vec::string_truncate),
    (Intrinsic::StrLen,          vec::str_len),
    (Intrinsic::StrAsBytes,      vec::str_as_bytes),
    (Intrinsic::StrFromUtf8,     vec::str_from_utf8),
    (Intrinsic::StrEq,           vec::str_eq),
    (Intrinsic::StrCmp,          vec::str_cmp),
];

/// The function that runs `which`, if it can run at compile time.
pub fn run(which: Intrinsic) -> Option<Run> {
    RUNS.iter().find(|(i, _)| *i == which).map(|(_, run)| *run)
}
