//! Arithmetic, comparisons, and conversions (spec 9.3, 9.5, 13.2).

use super::{
    Pointer, Run, Stop, Undefined, Why,
    info::{Form, Info, Tags},
    run::Machine,
    values::{Given, Meta, cut, widen},
};
use crate::{
    mir::{BinOp, Compare, Convert, Mode, UnOp},
    types::{kinds, ty::TyKind},
};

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

fn number(value: u64) -> Given {
    Given::One(Pointer::number(value))
}

fn holds(how: Compare, order: Option<std::cmp::Ordering>) -> bool {
    match how {
        Compare::Eq => order.is_some_and(|order| order.is_eq()),
        Compare::Ne => !order.is_some_and(|order| order.is_eq()),
        Compare::Lt => order.is_some_and(|order| order.is_lt()),
        Compare::Le => order.is_some_and(|order| order.is_le()),
        Compare::Gt => order.is_some_and(|order| order.is_gt()),
        Compare::Ge => order.is_some_and(|order| order.is_ge()),
    }
}

/// `value`, which is `None` when it has more than 128 bits, as an integer of
/// the type `info`. `wrapped` has its lowest bits.
fn fit(value: Option<i128>, wrapped: i128, mode: Mode, (signed, bits): (bool, u32), size: u64) -> Run<u64> {
    let found = widen(wrapped as u64, bits, signed);
    let is_exact = value == Some(found);
    let found = match mode {
        _ if is_exact => found,
        Mode::Checked => return Err(Why::Overflow.into()),
        Mode::Unchecked => return Err(Undefined::Unchecked.into()),
        Mode::Wrapping => found,
        // Only a positive number has more bits.
        Mode::Saturating => match value.is_some_and(|value| value < 0) {
            true => widen(1 << (bits - 1), bits, signed) * i128::from(signed),
            // An `i1` has no bit but its sign.
            false => (1 << (bits - u32::from(signed))) - 1,
        },
    };
    Ok(cut(found as u64, size))
}

impl Machine<'_> {
    pub fn unary(&mut self, op: UnOp, value: Given, info: &Info) -> Run<Given> {
        let own = self.as_number(value, info)?;
        Ok(number(match (op, &info.form) {
            (UnOp::Neg(_), Form::Float) => each_float!(Float::of(own, info.size), |x| -x).bits(),
            (UnOp::Neg(mode), &Form::Int { signed, bits }) => {
                let negated = -widen(own, bits, signed);
                fit(Some(negated), negated, mode, (signed, bits), info.size)?
            }
            (UnOp::Not, Form::Bool) => own ^ 1,
            (UnOp::Not, &Form::Int { signed, bits }) => cut(widen(!own, bits, signed) as u64, info.size),
            _ => return Err(Why::NotYet(self.db.show(info.ty)).into()),
        }))
    }

    pub fn binary(&mut self, op: BinOp, (lhs, info): (Given, &Info), (rhs, other): (Given, &Info)) -> Run<Given> {
        if let BinOp::Compare(how) = op {
            return Ok(number(self.compare(how, lhs, rhs, info)?.into()));
        }
        let (a, b) = (self.as_number(lhs, info)?, self.as_number(rhs, other)?);
        let own = match info.form {
            Form::Int { signed, bits } => (signed, bits),
            Form::Bool => (false, 1),
            Form::Float => {
                let done = Float::of(a, info.size).arithmetic(op, Float::of(b, info.size));
                let done = done.ok_or(Stop::Failed)?;
                return Ok(number(done.bits()));
            }
            _ => return Err(Why::NotYet(self.db.show(info.ty)).into()),
        };
        let a = widen(a, own.1, own.0);
        let b = match other.form {
            Form::Int { signed, bits } => widen(b, bits, signed),
            _ => b.into(),
        };
        let fails = |mode: Mode, why: Why| match mode {
            Mode::Unchecked => Stop::from(Undefined::Unchecked),
            _ => Stop::from(why),
        };
        let (value, wrapped, mode) = match op {
            BinOp::Add(mode) => (Some(a + b), a + b, mode),
            BinOp::Sub(mode) => (Some(a - b), a - b, mode),
            BinOp::Mul(mode) => (a.checked_mul(b), a.wrapping_mul(b), mode),
            BinOp::Div(mode) | BinOp::Rem(mode) if b == 0 => return Err(fails(mode, Why::DivideByZero)),
            BinOp::Div(mode) => (Some(a / b), a / b, mode),
            BinOp::Rem(mode) => (Some(a % b), a % b, mode),
            BinOp::Shl(Mode::Saturating) => {
                // Past the width, every bit but those of 0 is lost.
                let by = b.min(i128::from(own.1)) as u32;
                let times = 1_i128 << by;
                (a.checked_mul(times), a.wrapping_mul(times), Mode::Saturating)
            }
            BinOp::Shl(mode) | BinOp::Shr(mode) if !(0..i128::from(own.1)).contains(&b) => {
                return Err(fails(mode, Why::Overflow));
            }
            // Bits that are shifted out are lost.
            BinOp::Shl(_) => (Some(a << b), a << b, Mode::Wrapping),
            BinOp::Shr(mode) => (Some(a >> b), a >> b, mode),
            BinOp::BitAnd => (Some(a & b), a & b, Mode::Checked),
            BinOp::BitOr => (Some(a | b), a | b, Mode::Checked),
            BinOp::BitXor => (Some(a ^ b), a ^ b, Mode::Checked),
            BinOp::Compare(_) | BinOp::Concat => return Err(Stop::Failed),
        };
        Ok(number(fit(value, wrapped, mode, own, info.size)?))
    }

    fn compare(&mut self, how: Compare, lhs: Given, rhs: Given, info: &Info) -> Run<bool> {
        match (lhs, rhs) {
            (Given::Two(a, a_meta), Given::Two(b, b_meta)) => match how {
                Compare::Eq => Ok((a == b) && (a_meta == b_meta)),
                Compare::Ne => Ok((a != b) || (a_meta != b_meta)),
                _ => Err(Why::PointerOrder.into()),
            },
            (Given::One(a), Given::One(b)) if !(a.base.is_none() && b.base.is_none()) => {
                let order = match a.base == b.base {
                    true => a.at.cmp(&b.at),
                    // They differ, and nothing says which one is lower.
                    false if matches!(how, Compare::Eq | Compare::Ne) => std::cmp::Ordering::Less,
                    false => return Err(Why::PointerOrder.into()),
                };
                Ok(holds(how, Some(order)))
            }
            _ => {
                let (a, b) = (self.as_number(lhs, info)?, self.as_number(rhs, info)?);
                Ok(holds(
                    how,
                    match info.form {
                        Form::Float => Float::of(a, info.size).compare(Float::of(b, info.size)),
                        Form::Int { signed, bits } => Some(widen(a, bits, signed).cmp(&widen(b, bits, signed))),
                        _ => Some(a.cmp(&b)),
                    },
                ))
            }
        }
    }

    pub fn convert(&mut self, how: Convert, value: Given, from: &Info, to: &Info) -> Run<Given> {
        match how {
            Convert::Number => self.convert_number(value, from, to),
            Convert::Pointer => Ok(match (value, &to.form) {
                (Given::Two(pointer, _), Form::Thin(_)) => Given::One(pointer),
                _ => value,
            }),
            Convert::Expose => Err(Why::Address.into()),
            Convert::Slice => {
                let (Given::One(pointer), &Form::Thin(array)) = (value, &from.form) else {
                    return Err(Stop::Failed);
                };
                match self.info(array)?.form {
                    Form::Array { len, .. } => Ok(Given::Two(pointer, Meta::Len(len))),
                    _ => Err(Stop::Failed),
                }
            }
            Convert::Object => match (value, &from.form) {
                (Given::One(pointer), &Form::Thin(ty)) => Ok(Given::Two(pointer, Meta::Object(ty))),
                _ => Err(Stop::Failed),
            },
            Convert::Upcast => Ok(value),
        }
    }

    fn convert_number(&mut self, value: Given, from: &Info, to: &Info) -> Run<Given> {
        // A union is made from the number of its tag.
        let target = match to.form {
            Form::Union(Tags { signed, bits, .. }) => Form::Int { signed, bits },
            ref form => form.clone(),
        };
        if let Form::Float = from.form {
            let own = Float::of(self.as_number(value, from)?, from.size);
            return Ok(number(match target {
                Form::Float if to.size == 4 => match own {
                    Float::F32(x) => x.to_bits().into(),
                    Float::F64(x) => (x as f32).to_bits().into(),
                },
                Form::Float => own.wide().to_bits(),
                // `as` gives 0 for a NaN, and an `i128` holds every `i64` and
                // `u64`.
                Form::Int { signed, bits } => {
                    let whole = own.wide() as i128;
                    fit(Some(whole), whole, Mode::Saturating, (signed, bits), to.size)?
                }
                _ => return Err(Stop::Failed),
            }));
        }
        let own = self.number_in(value, from)?;
        Ok(number(match target {
            Form::Float if to.size == 4 => (own as f32).to_bits().into(),
            Form::Float => (own as f64).to_bits(),
            Form::Int { signed, bits } => cut(widen(own as u64, bits, signed) as u64, to.size),
            Form::Char => own as u64,
            _ => return Err(Why::NotYet(self.db.show(to.ty)).into()),
        }))
    }

    /// Whether the type may change behind a shared reference.
    pub fn changes(&mut self, info: &Info) -> bool {
        !matches!(self.db.types.kind(info.ty), TyKind::Fn { .. }) && kinds::holds_cell(self.db, None, info.ty)
    }
}
