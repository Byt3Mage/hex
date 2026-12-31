//! What is done with the lanes of vectors (spec 5.9).
//!
//! The operators of the language are a `Value` of the MIR, as those of numbers are, and the
//! functions of `core::vector` are intrinsics. Each back end does both in one place, by this.
//! A `Mask` holds one vector, each lane of which has all of its bits set or none.

use super::{BinOp, Mode, UnOp};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lanes {
    /// With each lane, or each pair of them. The operators of bits are for lanes of any type.
    /// What a comparison gives is a `Mask`.
    Unary(UnOp),
    Binary(BinOp),
    /// `as`
    Convert,
    /// A vector whose lanes all have the one value
    Splat,
    /// Each lane of the second or of the third, as the first, a mask, says
    Select,
    /// The lesser, or the greater, of two lanes, as the methods of numbers have it
    Least,
    Greatest,
    /// Lanes of the last two vectors, one after the other, by the indexes that the function has
    /// as an argument that is known at compile time
    Shuffle,
    /// Lanes of the first by those of the second, and 0 for an index that it does not have
    Lookup,
    /// A mask for lanes of another type
    CastMask,
    /// Whether any, or all, lanes of a mask are set
    Any,
    All,
    /// A `u64` with a bit for each lane of a mask, the lowest for the first, and back
    ToBits,
    FromBits,
    /// All lanes to one value: each of the first half with its like in the second, and so on
    /// until one is left.
    Reduce(Reduce),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reduce {
    By(BinOp),
    Least,
    Greatest,
}

impl Lanes {
    /// What `#[intrinsic(name)]` stands for.
    pub fn named(name: &str) -> Option<Lanes> {
        const CHECKED: Mode = Mode::Checked;
        const WRAPPING: Mode = Mode::Wrapping;
        Some(match name {
            "lanes_neg" => Lanes::Unary(UnOp::Neg(CHECKED)),
            "lanes_not" => Lanes::Unary(UnOp::Not),
            "lanes_add" => Lanes::Binary(BinOp::Add(CHECKED)),
            "lanes_sub" => Lanes::Binary(BinOp::Sub(CHECKED)),
            "lanes_mul" => Lanes::Binary(BinOp::Mul(CHECKED)),
            "lanes_div" => Lanes::Binary(BinOp::Div(CHECKED)),
            "lanes_rem" => Lanes::Binary(BinOp::Rem(CHECKED)),
            "lanes_shl" => Lanes::Binary(BinOp::Shl(CHECKED)),
            "lanes_shr" => Lanes::Binary(BinOp::Shr(CHECKED)),
            "lanes_and" => Lanes::Binary(BinOp::BitAnd),
            "lanes_or" => Lanes::Binary(BinOp::BitOr),
            "lanes_xor" => Lanes::Binary(BinOp::BitXor),
            "lanes_splat" => Lanes::Splat,
            "lanes_select" => Lanes::Select,
            "lanes_min" => Lanes::Least,
            "lanes_max" => Lanes::Greatest,
            "lanes_shuffle" => Lanes::Shuffle,
            "lanes_lookup" => Lanes::Lookup,
            "lanes_cast_mask" => Lanes::CastMask,
            "lanes_any" => Lanes::Any,
            "lanes_all" => Lanes::All,
            "lanes_to_bits" => Lanes::ToBits,
            "lanes_from_bits" => Lanes::FromBits,
            "reduce_add" => Lanes::Reduce(Reduce::By(BinOp::Add(CHECKED))),
            "reduce_wrapping_add" => Lanes::Reduce(Reduce::By(BinOp::Add(WRAPPING))),
            "reduce_mul" => Lanes::Reduce(Reduce::By(BinOp::Mul(CHECKED))),
            "reduce_wrapping_mul" => Lanes::Reduce(Reduce::By(BinOp::Mul(WRAPPING))),
            "reduce_min" => Lanes::Reduce(Reduce::Least),
            "reduce_max" => Lanes::Reduce(Reduce::Greatest),
            "reduce_and" => Lanes::Reduce(Reduce::By(BinOp::BitAnd)),
            "reduce_or" => Lanes::Reduce(Reduce::By(BinOp::BitOr)),
            "reduce_xor" => Lanes::Reduce(Reduce::By(BinOp::BitXor)),
            _ => return None,
        })
    }
}
