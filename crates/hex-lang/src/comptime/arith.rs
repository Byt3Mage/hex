//! The operations on numbers: binary and unary operations, overflow tests
//! and `as` casts, on values held as their bits zero-extended to 64.
//!
//! Integer results are cut to their type's width, which is how a 64-bit
//! machine running narrower types wraps. Floats follow IEEE 754, as the
//! VM's do; a float converted to an integer saturates, and NaN gives 0.

use crate::{
    layout::{LayoutKind, Scalar},
    mir::stmt::{BinOp, UnOp},
    sema::tables::casts::Cast,
};

/// How a value's bits are read, from its layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Num {
    Int {
        bytes: u64,
        signed: bool,
    },
    Float {
        bytes: u64,
    },
    /// `bool`, `char`, an address or a function: compared by its bits.
    Bits {
        bytes: u64,
    },
}

impl Num {
    pub fn of(kind: &LayoutKind, size: u64) -> Num {
        match kind {
            LayoutKind::Scalar(Scalar::Int { bytes, signed }) => Num::Int { bytes: u64::from(*bytes), signed: *signed },
            LayoutKind::Scalar(Scalar::Float { bytes }) => Num::Float { bytes: u64::from(*bytes) },
            _ => Num::Bits { bytes: size },
        }
    }

    fn bytes(self) -> u64 {
        match self {
            Num::Int { bytes, .. } | Num::Float { bytes } | Num::Bits { bytes } => bytes,
        }
    }
}

/// `value` cut to `bytes` bytes.
pub(super) fn truncate(value: u64, bytes: u64) -> u64 {
    match bytes {
        8 => value,
        _ => value & ((1u64 << (bytes * 8)) - 1),
    }
}

/// The `bytes`-byte two's complement value `value`, sign-extended.
pub(super) fn sign_extend(value: u64, bytes: u64) -> i64 {
    let shift = 64 - (bytes * 8);
    ((value << shift) as i64) >> shift
}

/// The value as a signed or unsigned integer, widened exactly.
fn wide(value: u64, num: Num) -> i128 {
    match num {
        Num::Int { bytes, signed: true } => i128::from(sign_extend(value, bytes)),
        _ => i128::from(value),
    }
}

fn float(value: u64, bytes: u64) -> f64 {
    match bytes {
        4 => f64::from(f32::from_bits(value as u32)),
        _ => f64::from_bits(value),
    }
}

fn float_bits(value: f64, bytes: u64) -> u64 {
    match bytes {
        4 => u64::from((value as f32).to_bits()),
        _ => value.to_bits(),
    }
}

/// `a op b` with wrapping integer arithmetic. `None` for an integer
/// division by zero, which the VM traps on itself.
pub(super) fn binary(op: BinOp, num: Num, a: u64, rhs: Num, b: u64) -> Option<u64> {
    if op.is_comparison() {
        return Some(u64::from(compare(op, num, a, b)));
    }
    let bytes = num.bytes();
    let result = match num {
        Num::Float { bytes: 4 } => return Some(u64::from(f32_op(op, a as u32, b as u32).to_bits())),
        Num::Float { .. } => return Some(f64_op(op, f64::from_bits(a), f64::from_bits(b)).to_bits()),
        Num::Int { signed, .. } => match op {
            BinOp::Add => a.wrapping_add(b),
            BinOp::Sub => a.wrapping_sub(b),
            BinOp::Mul => a.wrapping_mul(b),
            BinOp::Div | BinOp::Rem if truncate(b, bytes) == 0 => return None,
            BinOp::Div if signed => sign_extend(a, bytes).wrapping_div(sign_extend(b, bytes)) as u64,
            BinOp::Rem if signed => sign_extend(a, bytes).wrapping_rem(sign_extend(b, bytes)) as u64,
            BinOp::Div => a / b,
            BinOp::Rem => a % b,
            BinOp::BitAnd => a & b,
            BinOp::BitOr => a | b,
            BinOp::BitXor => a ^ b,
            BinOp::Shl => a << (shift_amount(rhs, b) & 63),
            BinOp::Shr if signed => (sign_extend(a, bytes) >> (shift_amount(rhs, b) & 63)) as u64,
            BinOp::Shr => a >> (shift_amount(rhs, b) & 63),
            other => unreachable!("`{other:?}` is a comparison"),
        },
        Num::Bits { .. } => match op {
            BinOp::BitAnd => a & b,
            BinOp::BitOr => a | b,
            BinOp::BitXor => a ^ b,
            other => unreachable!("`{other:?}` is not an operation on `bool`"),
        },
    };
    Some(truncate(result, bytes))
}

/// An `f32` operation, rounded to `f32` as the VM's is.
fn f32_op(op: BinOp, x: u32, y: u32) -> f32 {
    let (x, y) = (f32::from_bits(x), f32::from_bits(y));
    match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x * y,
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        other => unreachable!("`{other:?}` is not a float operation"),
    }
}

fn f64_op(op: BinOp, x: f64, y: f64) -> f64 {
    match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x * y,
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        other => unreachable!("`{other:?}` is not a float operation"),
    }
}

/// A shift amount, which may be of any integer type. A negative one is
/// treated as huge, as its bits are.
fn shift_amount(num: Num, value: u64) -> u64 {
    match num {
        Num::Int { bytes, signed: true } => sign_extend(value, bytes) as u64,
        _ => value,
    }
}

fn compare(op: BinOp, num: Num, a: u64, b: u64) -> bool {
    let order = match num {
        Num::Float { bytes } => match float(a, bytes).partial_cmp(&float(b, bytes)) {
            Some(order) => order,
            // Every comparison with NaN is false, except `!=`.
            None => return op == BinOp::Ne,
        },
        _ => wide(a, num).cmp(&wide(b, num)),
    };
    match op {
        BinOp::Eq => order.is_eq(),
        BinOp::Ne => order.is_ne(),
        BinOp::Lt => order.is_lt(),
        BinOp::Le => order.is_le(),
        BinOp::Gt => order.is_gt(),
        BinOp::Ge => order.is_ge(),
        other => unreachable!("`{other:?}` is not a comparison"),
    }
}

/// Whether the integer operation `a op b` leaves its type's range: see
/// `BinOp::can_overflow`.
pub(super) fn overflows(op: BinOp, num: Num, a: u64, rhs: Num, b: u64) -> bool {
    let Num::Int { bytes, signed } = num else { unreachable!("only integer operations overflow") };
    let bits = (bytes * 8) as u32;
    let (min, max) = match signed {
        true => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
        false => (0, (1i128 << bits) - 1),
    };
    let (x, y) = (wide(a, num), wide(b, num));
    match op {
        BinOp::Add => !(min..=max).contains(&(x + y)),
        BinOp::Sub => !(min..=max).contains(&(x - y)),
        BinOp::Mul => !(min..=max).contains(&(x * y)),
        BinOp::Div => signed && (x == min) && (y == -1),
        BinOp::Shl | BinOp::Shr => {
            let amount = wide(b, rhs);
            (amount < 0) || (amount >= i128::from(bits))
        }
        other => unreachable!("`{other:?}` cannot overflow"),
    }
}

pub(super) fn unary(op: UnOp, num: Num, a: u64) -> u64 {
    match (op, num) {
        (UnOp::Neg, Num::Float { bytes }) => a ^ (1u64 << ((bytes * 8) - 1)),
        (UnOp::Neg, num) => truncate(0u64.wrapping_sub(a), num.bytes()),
        (UnOp::BitNot, num) => truncate(!a, num.bytes()),
        (UnOp::Not, _) => a ^ 1,
    }
}

/// `a as T`, from a value read as `from` to one written as `to`. Casts
/// involving raw pointers never get here.
pub(super) fn cast(cast: Cast, from: Num, a: u64, to: Num) -> u64 {
    match cast {
        Cast::Identity => a,
        Cast::IntToInt | Cast::EnumToInt | Cast::CharToInt | Cast::BoolToInt => {
            truncate(wide(a, from) as u64, to.bytes())
        }
        Cast::ByteToChar => a,
        Cast::IntToFloat => {
            let value = match from {
                Num::Int { bytes, signed: true } => sign_extend(a, bytes) as f64,
                _ => a as f64,
            };
            float_bits(value, to.bytes())
        }
        Cast::FloatToFloat => float_bits(float(a, from.bytes()), to.bytes()),
        Cast::FloatToInt => {
            let value = float(a, from.bytes());
            let Num::Int { bytes, signed } = to else { unreachable!("a float converts to an integer") };
            let bits = (bytes * 8) as i32;
            let out = match (signed, bytes) {
                (true, 8) => (value as i64) as u64,
                (false, 8) => value as u64,
                (true, _) => {
                    let limit = 2f64.powi(bits - 1);
                    (value.clamp(-limit, limit - 1.0) as i64) as u64
                }
                (false, _) => value.clamp(0.0, 2f64.powi(bits) - 1.0) as u64,
            };
            // NaN gives 0: `as` on NaN already does, and `clamp` keeps it.
            truncate(if value.is_nan() { 0 } else { out }, bytes)
        }
        Cast::RefToRaw | Cast::RawToRaw => unreachable!("raw pointer casts are refused before they run"),
    }
}
