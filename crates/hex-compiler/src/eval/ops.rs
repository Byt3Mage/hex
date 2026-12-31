//! Arithmetic, comparisons, and conversions (spec 9.3, 9.5, 13.2) of what registers hold.

use std::cmp::Ordering;

use super::{Pointer, Run, Stop, Undefined, Why, code::Kind};
use crate::mir::{BinOp, Compare, Mode, UnOp};

/// A float of either size. What it computes is rounded to that size.
#[derive(Clone, Copy)]
pub enum Float {
    F32(f32),
    F64(f64),
}

/// Runs `$body` with `$x` as the `f32` or `f64` that it is, and gives a `Float`
/// of the same size.
macro_rules! each_float {
    ($value:expr, |$x:ident| $body:expr) => {
        match $value {
            Float::F32($x) => Float::F32($body),
            Float::F64($x) => Float::F64($body),
        }
    };
}
pub(super) use each_float;

impl Float {
    pub fn of(bits: u64, size: u64) -> Float {
        match size {
            4 => Float::F32(f32::from_bits(bits as u32)),
            _ => Float::F64(f64::from_bits(bits)),
        }
    }

    pub fn bits(self) -> u64 {
        match self {
            Float::F32(x) => x.to_bits().into(),
            Float::F64(x) => x.to_bits(),
        }
    }

    fn wide(self) -> f64 {
        match self {
            Float::F32(x) => x.into(),
            Float::F64(x) => x,
        }
    }

    /// The two as `f64`s, which hold every `f32`.
    fn compare(self, other: Float) -> Option<std::cmp::Ordering> {
        self.wide().partial_cmp(&other.wide())
    }

    /// `(self * by) + more`, rounded once. All are of one size.
    pub fn mul_add(self, by: Float, more: Float) -> Float {
        match (self, by, more) {
            (Float::F32(x), Float::F32(by), Float::F32(more)) => Float::F32(x.mul_add(by, more)),
            (Float::F64(x), Float::F64(by), Float::F64(more)) => Float::F64(x.mul_add(by, more)),
            (x, ..) => x,
        }
    }

    fn arithmetic(self, op: BinOp, other: Float) -> Option<Float> {
        macro_rules! apply {
            ($a:expr, $b:expr) => {
                match op {
                    BinOp::Add(_) => $a + $b,
                    BinOp::Sub(_) => $a - $b,
                    BinOp::Mul(_) => $a * $b,
                    BinOp::Div(_) => $a / $b,
                    BinOp::Rem(_) => $a % $b,
                    _ => return None,
                }
            };
        }
        Some(match (self, other) {
            (Float::F32(a), Float::F32(b)) => Float::F32(apply!(a, b)),
            (a, b) => Float::F64(apply!(a.wide(), b.wide())),
        })
    }
}

pub fn holds(how: Compare, order: Option<Ordering>) -> bool {
    match how {
        Compare::Eq => order.is_some_and(|order| order.is_eq()),
        Compare::Ne => !order.is_some_and(|order| order.is_eq()),
        Compare::Lt => order.is_some_and(|order| order.is_lt()),
        Compare::Le => order.is_some_and(|order| order.is_le()),
        Compare::Gt => order.is_some_and(|order| order.is_gt()),
        Compare::Ge => order.is_some_and(|order| order.is_ge()),
    }
}

/// `value`, which is `None` when it has more than 128 bits, as an integer of the kind.
/// `wrapped` has its lowest bits.
fn fit(value: Option<i128>, wrapped: i128, mode: Mode, kind: Kind) -> Run<u64> {
    let found = kind.widen(wrapped as u64);
    if value == Some(kind.value(found)) {
        return Ok(found);
    }
    match mode {
        Mode::Checked => Err(Why::Overflow.into()),
        Mode::Unchecked => Err(Undefined::Unchecked.into()),
        Mode::Wrapping => Ok(found),
        // Only a positive number has more bits.
        Mode::Saturating => Ok(match value.is_some_and(|value| value < 0) {
            true if kind.is_signed() => kind.widen(1 << (kind.bits() - 1)),
            true => 0,
            // An `i1` has no bit but its sign.
            false => ((1_u128 << (kind.bits() - u32::from(kind.is_signed()))) - 1) as u64,
        }),
    }
}

pub fn unary(op: UnOp, kind: Kind, value: u64) -> Run<u64> {
    match op {
        UnOp::Neg(_) if kind.is_float() => Ok(each_float!(Float::of(value, kind.size() as u64), |x| -x).bits()),
        UnOp::Neg(mode) => {
            let negated = -kind.value(value);
            fit(Some(negated), negated, mode, kind)
        }
        UnOp::Not => Ok(kind.widen(!value)),
    }
}

/// `a op b`, of numbers of the kind. In a shift, `b` may be of another.
pub fn binary(op: BinOp, kind: Kind, a: u64, b: u64) -> Run<u64> {
    if kind.is_float() {
        let [a, b] = [a, b].map(|bits| Float::of(bits, kind.size() as u64));
        return match op {
            BinOp::Compare(how) => Ok(holds(how, a.compare(b)).into()),
            _ => Ok(a.arithmetic(op, b).ok_or(Stop::Failed)?.bits()),
        };
    }
    let fails = |mode: Mode, why: Why| match mode {
        Mode::Unchecked => Stop::from(Undefined::Unchecked),
        _ => Stop::from(why),
    };
    let (by, bits) = (b, kind.bits());
    let (a, b) = (kind.value(a), kind.value(b));
    let (value, wrapped, mode) = match op {
        BinOp::Compare(how) => return Ok(holds(how, Some(a.cmp(&b))).into()),
        BinOp::Add(mode) => (Some(a + b), a + b, mode),
        BinOp::Sub(mode) => (Some(a - b), a - b, mode),
        BinOp::Mul(mode) => (a.checked_mul(b), a.wrapping_mul(b), mode),
        BinOp::Div(mode) | BinOp::Rem(mode) if b == 0 => return Err(fails(mode, Why::DivideByZero)),
        BinOp::Div(mode) => (Some(a / b), a / b, mode),
        BinOp::Rem(mode) => (Some(a % b), a % b, mode),
        BinOp::Shl(Mode::Saturating) => {
            // Past the width, every bit but those of 0 is lost.
            let times = 1_i128 << by.min(bits.into());
            (a.checked_mul(times), a.wrapping_mul(times), Mode::Saturating)
        }
        // A negative number of places is one that is too large in 64 bits.
        BinOp::Shl(mode) | BinOp::Shr(mode) if by >= bits.into() => return Err(fails(mode, Why::Overflow)),
        // Bits that are shifted out are lost.
        BinOp::Shl(_) => (Some(a << by), a << by, Mode::Wrapping),
        BinOp::Shr(mode) => (Some(a >> by), a >> by, mode),
        BinOp::BitAnd => (Some(a & b), a & b, Mode::Checked),
        BinOp::BitOr => (Some(a | b), a | b, Mode::Checked),
        BinOp::BitXor => (Some(a ^ b), a ^ b, Mode::Checked),
        BinOp::Concat => return Err(Stop::Failed),
    };
    fit(value, wrapped, mode, kind)
}

/// `a` or `b`, whichever is first by `how`, one of `<` and `>`. As for the methods of floats
/// (spec 11.8.9), a NaN counts only beside another, and `-0.0` is before `0.0`.
pub fn least(kind: Kind, a: u64, b: u64, how: Compare) -> u64 {
    let is_first = if kind.is_float() {
        let [x, y] = [a, b].map(|bits| Float::of(bits, kind.size() as u64).wide());
        match (x.is_nan(), y.is_nan()) {
            (true, _) => false,
            (_, true) => true,
            _ => holds(how, Some(x.total_cmp(&y))),
        }
    } else {
        holds(how, Some(kind.value(a).cmp(&kind.value(b))))
    };
    if is_first { a } else { b }
}

pub fn compare_pointers(how: Compare, a: Pointer, b: Pointer) -> Run<bool> {
    let order = match a.base == b.base {
        true => a.at.cmp(&b.at),
        // They differ, and nothing says which one is lower.
        false if matches!(how, Compare::Eq | Compare::Ne) => Ordering::Less,
        false => return Err(Why::PointerOrder.into()),
    };
    Ok(holds(how, Some(order)))
}

/// `value`, a number of the kind `from`, as one of the kind `to`, as `as` does it.
pub fn convert(from: Kind, to: Kind, value: u64) -> u64 {
    if from.is_float() {
        let own = Float::of(value, from.size() as u64);
        return match (to, own) {
            (Kind::F32, Float::F32(x)) => x.to_bits().into(),
            (Kind::F32, Float::F64(x)) => (x as f32).to_bits().into(),
            (Kind::F64, _) => own.wide().to_bits(),
            // `as` gives 0 for a NaN, and an `i128` holds every `i64` and `u64`.
            _ => {
                let whole = own.wide() as i128;
                fit(Some(whole), whole, Mode::Saturating, to).unwrap_or(0)
            }
        };
    }
    let own = from.value(value);
    match to {
        Kind::F32 => (own as f32).to_bits().into(),
        Kind::F64 => (own as f64).to_bits(),
        _ => to.widen(value),
    }
}
