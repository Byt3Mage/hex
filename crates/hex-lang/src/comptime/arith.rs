//! The operations on numbers: binary and unary operations, overflow tests
//! and `as` casts, on values held as their bits zero-extended to 64.
//!
//! Integer results are cut to their type's width, which is how a 64-bit
//! machine running narrower types wraps. Floats follow IEEE 754, as the
//! VM's do; a float converted to an integer saturates, and NaN gives 0.
//!
//! The interpreter and the MIR optimizer (`mir::optimize`) both compute
//! with these, so a value folded at compile time is the value running the
//! code gives.
//!
//! Each function is total. An operation applied to numbers it does not take,
//! such as a shift of a float, gives `Undefined::Mismatched` or `None`:
//! a body that holds one breaks an invariant `mir::verify` checks, so the
//! interpreter stops with an internal error and the optimizer leaves the
//! operation as it is.

use crate::{
    layout::{LayoutKind, Scalar},
    mir::stmt::{BinOp, UnOp},
    sema::tables::casts::Cast,
};

/// How a value's bits are read, from its layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Num {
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

/// `value` cut to `bytes` bytes; a width of 8 or more keeps every bit.
pub(crate) fn truncate(value: u64, bytes: u64) -> u64 {
    match bytes {
        0 => 0,
        1..=7 => value & ((1u64 << (bytes * 8)) - 1),
        _ => value,
    }
}

/// The `bytes`-byte two's complement value `value`, sign-extended; a width
/// of 8 or more is the whole word, and a width of 0 holds only 0.
pub(crate) fn sign_extend(value: u64, bytes: u64) -> i64 {
    match bytes {
        0 => 0,
        1..=7 => {
            let shift = 64 - (bytes * 8);
            ((value << shift) as i64) >> shift
        }
        _ => value as i64,
    }
}

/// Why an operation gives no value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Undefined {
    /// An integer division by zero, which traps.
    DivideByZero,
    /// The operation does not apply to these numbers (see the module
    /// documentation).
    Mismatched,
}

/// The value as a signed or unsigned integer, widened exactly.
pub(crate) fn wide(value: u64, num: Num) -> i128 {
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

/// `a op b` with wrapping integer arithmetic, or `None` when it has no
/// value (see `undefined`).
pub(crate) fn binary(op: BinOp, num: Num, a: u64, rhs: Num, b: u64) -> Option<u64> {
    checked_binary(op, num, a, rhs, b).ok()
}

/// `binary`, saying why there is no value: an integer division by zero,
/// which the VM traps on itself, or numbers the operation does not take.
pub(crate) fn checked_binary(op: BinOp, num: Num, a: u64, rhs: Num, b: u64) -> Result<u64, Undefined> {
    if op.is_comparison() {
        return compare(op, num, a, b).map(u64::from).ok_or(Undefined::Mismatched);
    }
    let bytes = num.bytes();
    let result = match num {
        Num::Float { bytes: 4 } => {
            let value = f32_op(op, a as u32, b as u32).ok_or(Undefined::Mismatched)?;
            return Ok(u64::from(value.to_bits()));
        }
        Num::Float { .. } => {
            let value = f64_op(op, f64::from_bits(a), f64::from_bits(b)).ok_or(Undefined::Mismatched)?;
            return Ok(value.to_bits());
        }
        Num::Int { signed, .. } => match op {
            BinOp::Add => a.wrapping_add(b),
            BinOp::Sub => a.wrapping_sub(b),
            BinOp::Mul => a.wrapping_mul(b),
            BinOp::Div | BinOp::Rem if truncate(b, bytes) == 0 => return Err(Undefined::DivideByZero),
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
            _ => return Err(Undefined::Mismatched),
        },
        Num::Bits { .. } => match op {
            BinOp::BitAnd => a & b,
            BinOp::BitOr => a | b,
            BinOp::BitXor => a ^ b,
            _ => return Err(Undefined::Mismatched),
        },
    };
    Ok(truncate(result, bytes))
}

/// An `f32` operation, rounded to `f32` as the VM's is; `None` for one
/// that is not a float operation.
fn f32_op(op: BinOp, x: u32, y: u32) -> Option<f32> {
    let (x, y) = (f32::from_bits(x), f32::from_bits(y));
    Some(match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x * y,
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        _ => return None,
    })
}

fn f64_op(op: BinOp, x: f64, y: f64) -> Option<f64> {
    Some(match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x * y,
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        _ => return None,
    })
}

/// A shift amount, which may be of any integer type. A negative one is
/// treated as huge, as its bits are.
fn shift_amount(num: Num, value: u64) -> u64 {
    match num {
        Num::Int { bytes, signed: true } => sign_extend(value, bytes) as u64,
        _ => value,
    }
}

/// `a op b` for a comparison `op`; `None` for any other operation.
fn compare(op: BinOp, num: Num, a: u64, b: u64) -> Option<bool> {
    let order = match num {
        Num::Float { bytes } => match float(a, bytes).partial_cmp(&float(b, bytes)) {
            Some(order) => order,
            // Every comparison with NaN is false, except `!=`.
            None => return op.is_comparison().then_some(op == BinOp::Ne),
        },
        _ => wide(a, num).cmp(&wide(b, num)),
    };
    Some(match op {
        BinOp::Eq => order.is_eq(),
        BinOp::Ne => order.is_ne(),
        BinOp::Lt => order.is_lt(),
        BinOp::Le => order.is_le(),
        BinOp::Gt => order.is_gt(),
        BinOp::Ge => order.is_ge(),
        _ => return None,
    })
}

/// Whether the integer operation `a op b` leaves its type's range: see
/// `BinOp::can_overflow`. `None` for an operation that cannot overflow, or
/// numbers that are not integers of 1 to 8 bytes.
pub(crate) fn overflows(op: BinOp, num: Num, a: u64, rhs: Num, b: u64) -> Option<bool> {
    let Num::Int { bytes: bytes @ 1..=8, signed } = num else { return None };
    let bits = (bytes * 8) as u32;
    let (min, max) = match signed {
        true => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
        false => (0, (1i128 << bits) - 1),
    };
    let (x, y) = (wide(a, num), wide(b, num));
    Some(match op {
        BinOp::Add => !(min..=max).contains(&(x + y)),
        BinOp::Sub => !(min..=max).contains(&(x - y)),
        BinOp::Mul => !(min..=max).contains(&(x * y)),
        BinOp::Div => signed && (x == min) && (y == -1),
        BinOp::Shl | BinOp::Shr => {
            let amount = wide(b, rhs);
            (amount < 0) || (amount >= i128::from(bits))
        }
        _ => return None,
    })
}

pub(crate) fn unary(op: UnOp, num: Num, a: u64) -> u64 {
    match (op, num) {
        (UnOp::Neg, Num::Float { bytes }) => a ^ (1u64 << ((bytes * 8) - 1)),
        (UnOp::Neg, num) => truncate(0u64.wrapping_sub(a), num.bytes()),
        (UnOp::BitNot, num) => truncate(!a, num.bytes()),
        (UnOp::Not, _) => a ^ 1,
    }
}

/// `a as T`, from a value read as `from` to one written as `to`; `None`
/// for a raw pointer cast, which runs only on the VM, or a float cast to
/// something that is not an integer.
pub(crate) fn cast(cast: Cast, from: Num, a: u64, to: Num) -> Option<u64> {
    Some(match cast {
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
            let Num::Int { bytes, signed } = to else { return None };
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
        Cast::RefToRaw | Cast::RawToRaw => return None,
    })
}
