//! Arithmetic, comparisons, and `as` (spec 9.3, 9.5).
//!
//! An integer of less than 32 bits is kept in 32, and one of up to 64 in 64, with its sign. What is
//! computed is cut back to its width.

use super::{Lower, Lowering, Pointer, Root, Spot};
use crate::{
    eval::info::Form,
    mir::{BinOp, Compare, Convert, Mode, Operand, PlaceId, Trap, UnOp},
    spirv::{
        Checks,
        module::{Id, Ty, op},
        shape::{Int, Kind},
    },
    types::{sets, ty::TyId},
};

/// A number, and what it is
pub(super) type Number = (Id, Kind);

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // Instructions on numbers, which are done here when both are known

    /// `a op b` of integers without a sign. Shifts are by less than they have bits.
    pub(super) fn int(&mut self, op: u32, ty: Ty, a: Id, b: Id) -> Id {
        let (x, y) = (self.module.known(a), self.module.known(b));
        let known = match (op, x, y) {
            (op::I_ADD | op::I_SUB | op::BITWISE_OR | op::BITWISE_XOR, _, Some(0)) => return a,
            (op::I_ADD | op::BITWISE_OR | op::BITWISE_XOR, Some(0), _) => return b,
            (op::I_MUL | op::U_DIV, _, Some(1)) => return a,
            (op::I_MUL, Some(1), _) => return b,
            (op::SHIFT_LEFT_LOGICAL | op::SHIFT_RIGHT_LOGICAL | op::SHIFT_RIGHT_ARITHMETIC, _, Some(0)) => return a,
            (op::I_MUL | op::BITWISE_AND, Some(0), _) | (op::I_MUL | op::BITWISE_AND, _, Some(0)) => Some(0),
            (_, Some(x), Some(y)) => match op {
                op::I_ADD => Some(x.wrapping_add(y)),
                op::I_SUB => Some(x.wrapping_sub(y)),
                op::I_MUL => Some(x.wrapping_mul(y)),
                op::BITWISE_AND => Some(x & y),
                op::BITWISE_OR => Some(x | y),
                op::BITWISE_XOR => Some(x ^ y),
                op::SHIFT_LEFT_LOGICAL => Some(x << y),
                op::SHIFT_RIGHT_LOGICAL => Some(x >> y),
                op::SHIFT_RIGHT_ARITHMETIC => Some((signed(ty, x) >> y) as u64),
                op::U_DIV if y != 0 => Some(x / y),
                op::U_MOD if y != 0 => Some(x % y),
                op::S_DIV => signed(ty, x).checked_div(signed(ty, y)).map(|made| made as u64),
                op::S_REM => signed(ty, x).checked_rem(signed(ty, y)).map(|made| made as u64),
                _ => None,
            },
            _ => None,
        };
        match known {
            Some(known) => self.module.number(ty, known),
            None => self.make(op, ty, &[a, b]),
        }
    }

    /// Whether `a op b` holds for two numbers of the type `ty`
    pub(super) fn compare_int(&mut self, op: u32, ty: Ty, a: Id, b: Id) -> Id {
        if let (Some(x), Some(y)) = (self.module.known(a), self.module.known(b)) {
            let (i, j) = (signed(ty, x), signed(ty, y));
            let holds = match op {
                op::I_EQUAL => x == y,
                op::I_NOT_EQUAL => x != y,
                op::U_LESS => x < y,
                op::U_LESS_EQUAL => x <= y,
                op::U_GREATER => x > y,
                op::U_GREATER_EQUAL => x >= y,
                op::S_LESS => i < j,
                op::S_LESS_EQUAL => i <= j,
                op::S_GREATER => i > j,
                _ => i >= j,
            };
            return self.module.number(Ty::Bool, holds.into());
        }
        if a == b {
            let holds = matches!(
                op,
                op::I_EQUAL | op::U_LESS_EQUAL | op::U_GREATER_EQUAL | op::S_LESS_EQUAL | op::S_GREATER_EQUAL
            );
            return self.module.number(Ty::Bool, holds.into());
        }
        // No number without a sign is less than 0.
        match (op, self.module.known(a), self.module.known(b)) {
            (op::U_LESS, _, Some(0)) | (op::U_GREATER, Some(0), _) => self.module.number(Ty::Bool, 0),
            (op::U_GREATER_EQUAL, _, Some(0)) | (op::U_LESS_EQUAL, Some(0), _) => self.module.number(Ty::Bool, 1),
            _ => self.make(op, Ty::Bool, &[a, b]),
        }
    }

    pub(super) fn either(&mut self, a: Id, b: Id) -> Id {
        match (self.module.known(a), self.module.known(b)) {
            (Some(0), _) | (_, Some(1)) => b,
            (_, Some(0)) | (Some(1), _) => a,
            _ => self.make(op::LOGICAL_OR, Ty::Bool, &[a, b]),
        }
    }

    pub(super) fn both(&mut self, a: Id, b: Id) -> Id {
        match (self.module.known(a), self.module.known(b)) {
            (Some(1), _) | (_, Some(0)) => b,
            (_, Some(1)) | (Some(0), _) => a,
            _ => self.make(op::LOGICAL_AND, Ty::Bool, &[a, b]),
        }
    }

    /// `yes` if `test` holds, and otherwise `no`
    pub(super) fn select(&mut self, test: Id, ty: Ty, yes: Id, no: Id) -> Id {
        match self.module.known(test) {
            Some(0) => no,
            Some(_) => yes,
            None if yes == no => yes,
            None => self.make(op::SELECT, ty, &[test, yes, no]),
        }
    }

    pub(super) fn math(&mut self, number: u32, ty: Ty, args: &[Id]) -> Id {
        let set = self.module.math();
        let own = self.module.ty(ty);
        let id = self.module.id();
        let mut words = vec![own.0, id.0, set.0, number];
        words.extend(args.iter().map(|arg| arg.0));
        self.act(op::EXT_INST, &words);
        id
    }

    /// An integer of 32 bits as one of 64
    pub(super) fn widen(&mut self, value: Id, has_sign: bool) -> Id {
        match self.module.known(value) {
            Some(known) if has_sign => self.module.number(Ty::U64, i64::from(known as u32 as i32) as u64),
            Some(known) => self.module.number(Ty::U64, known),
            None => self.make(if has_sign { op::S_CONVERT } else { op::U_CONVERT }, Ty::U64, &[value]),
        }
    }

    pub(super) fn low_word(&mut self, value: Id) -> Id {
        match self.module.known(value) {
            Some(known) => self.module.number(Ty::U32, known),
            None => self.make(op::U_CONVERT, Ty::U32, &[value]),
        }
    }

    /// The lower and the upper half of 64 bits
    pub(super) fn split_words(&mut self, value: Id) -> (Id, Id) {
        if let Some(known) = self.module.known(value) {
            return (self.u32(known as u32), self.u32((known >> 32) as u32));
        }
        let pair = self.module.vector(Ty::U32, 2);
        let pair = self.make_of(op::BITCAST, pair, &[value]);
        let word = self.module.ty(Ty::U32);
        let [low, high] = [0, 1].map(|index| {
            let id = self.module.id();
            self.act(op::COMPOSITE_EXTRACT, &[word.0, id.0, pair.0, index]);
            id
        });
        (low, high)
    }

    pub(super) fn join_words(&mut self, low: Id, high: Id) -> Id {
        if let (Some(low), Some(high)) = (self.module.known(low), self.module.known(high)) {
            return self.module.number(Ty::U64, low | (high << 32));
        }
        // Drivers know what this does, and not that a shift and an `or` do the same.
        let pair = self.module.vector(Ty::U32, 2);
        let pair = self.make_of(op::COMPOSITE_CONSTRUCT, pair, &[low, high]);
        self.make(op::BITCAST, Ty::U64, &[pair])
    }

    /// The lowest bits of `value` as a number of the type `int`, with its sign
    pub(super) fn cut(&mut self, int: Int, value: Id) -> Id {
        if int.is_whole() {
            return value;
        }
        let ty = int.ty();
        if let Some(known) = self.module.known(value) {
            return self.module.number(ty, int.kept(known));
        }
        if int.signed {
            let up = self.module.number(ty, u64::from((8 * ty.bytes()) - int.bits));
            let value = self.int(op::SHIFT_LEFT_LOGICAL, ty, value, up);
            return self.int(op::SHIFT_RIGHT_ARITHMETIC, ty, value, up);
        }
        let mask = self.module.number(ty, u64::MAX >> (64 - int.bits));
        self.int(op::BITWISE_AND, ty, value, mask)
    }

    /// The bits of `value` without those of its sign above its width
    pub(super) fn bare(&mut self, int: Int, value: Id) -> Id {
        self.cut(Int { signed: false, ..int }, value)
    }

    /// The lowest `width` bits of `value`, of the type `ty`, as a field of this kind
    pub(super) fn field_of(&mut self, value: Id, ty: Ty, kind: Kind, width: u32) -> Id {
        let value = match kind {
            Kind::Int(int) if int.ty() == ty => value,
            _ if ty == Ty::U64 => self.low_word(value),
            _ => value,
        };
        match kind {
            Kind::Int(int) => self.cut(Int { bits: width, ..int }, value),
            _ => {
                let (one, zero) = (self.u32(1), self.u32(0));
                let value = self.int(op::BITWISE_AND, Ty::U32, value, one);
                self.compare_int(op::I_NOT_EQUAL, Ty::U32, value, zero)
            }
        }
    }

    /// The `width` bits of a field of this kind, in a number of the type `ty`
    pub(super) fn field_bits(&mut self, value: Id, kind: Kind, ty: Ty, width: u32) -> Id {
        let value = match kind {
            Kind::Bool => {
                let (one, zero) = (self.module.number(ty, 1), self.module.number(ty, 0));
                return self.select(value, ty, one, zero);
            }
            Kind::Int(int) if (int.ty() == Ty::U32) && (ty == Ty::U64) => self.widen(value, false),
            _ => value,
        };
        let mask = self.module.number(ty, u64::MAX >> (64 - width.clamp(1, 64)));
        self.int(op::BITWISE_AND, ty, value, mask)
    }

    // ---------------------------------------------------------------------
    // Operators

    pub(super) fn unary(&mut self, op: UnOp, (a, kind): Number) -> Lowering<Number> {
        let made = match (op, kind) {
            (UnOp::Neg(_), Kind::Float(ty)) => self.make(op::F_NEGATE, ty, &[a]),
            (UnOp::Neg(mode), Kind::Int(int)) => {
                let zero = self.module.number(int.ty(), 0);
                return self.binary(BinOp::Sub(mode), (zero, kind), (a, kind));
            }
            (UnOp::Not, Kind::Bool) => match self.module.known(a) {
                Some(known) => self.module.number(Ty::Bool, 1 - known),
                None => self.make(op::LOGICAL_NOT, Ty::Bool, &[a]),
            },
            (UnOp::Not, Kind::Int(int)) => {
                let ones = self.module.number(int.ty(), u64::MAX);
                let made = self.int(op::BITWISE_XOR, int.ty(), a, ones);
                self.cut(int, made)
            }
            _ => return self.mistake("an operator on what is no number"),
        };
        Ok((made, kind))
    }

    pub(super) fn binary(&mut self, op: BinOp, (a, kind): Number, (b, by): Number) -> Lowering<Number> {
        if let BinOp::Compare(how) = op {
            return Ok((self.compare(how, kind, a, b), Kind::Bool));
        }
        let int = match kind {
            Kind::Int(int) => int,
            Kind::Float(ty) => {
                let op = match op {
                    BinOp::Add(_) => op::F_ADD,
                    BinOp::Sub(_) => op::F_SUB,
                    BinOp::Mul(_) => op::F_MUL,
                    BinOp::Div(_) => op::F_DIV,
                    BinOp::Rem(_) => op::F_REM,
                    _ => return self.mistake("an operator of integers on a float"),
                };
                return Ok((self.make(op, ty, &[a, b]), kind));
            }
            Kind::Bool => {
                let made = match op {
                    BinOp::BitAnd => self.both(a, b),
                    BinOp::BitOr => self.either(a, b),
                    BinOp::BitXor => self.make(op::LOGICAL_NOT_EQUAL, Ty::Bool, &[a, b]),
                    _ => return self.mistake("an operator of numbers on a `bool`"),
                };
                return Ok((made, kind));
            }
            Kind::Pointer => return self.mistake("an operator on a pointer"),
        };
        let ty = int.ty();
        let made = match op {
            BinOp::Add(mode) | BinOp::Sub(mode) | BinOp::Mul(mode) => {
                let own = match op {
                    BinOp::Add(_) => op::I_ADD,
                    BinOp::Sub(_) => op::I_SUB,
                    _ => op::I_MUL,
                };
                match mode {
                    Mode::Wrapping | Mode::Unchecked => {
                        let made = self.int(own, ty, a, b);
                        self.cut(int, made)
                    }
                    Mode::Checked if self.checks == Checks::None => {
                        let made = self.int(own, ty, a, b);
                        self.cut(int, made)
                    }
                    Mode::Checked => {
                        let (made, over) = self.overflowing(own, int, a, b);
                        self.check(over, Trap::Overflow);
                        made
                    }
                    Mode::Saturating => {
                        let (made, over) = self.overflowing(own, int, a, b);
                        let low = self.goes_low(own, int, a, b);
                        let (least, most) = self.limits(int);
                        let end = self.select(low, ty, least, most);
                        self.select(over, ty, end, made)
                    }
                }
            }
            BinOp::Div(mode) | BinOp::Rem(mode) => {
                let is_div = matches!(op, BinOp::Div(_));
                self.divide(is_div, mode, int, a, b)
            }
            BinOp::Shl(mode) | BinOp::Shr(mode) => {
                let Kind::Int(by) = by else { return self.mistake("a shift by what is no integer") };
                self.shift(matches!(op, BinOp::Shl(_)), mode, int, a, (b, by))
            }
            BinOp::BitAnd => self.int(op::BITWISE_AND, ty, a, b),
            BinOp::BitOr => self.int(op::BITWISE_OR, ty, a, b),
            BinOp::BitXor => self.int(op::BITWISE_XOR, ty, a, b),
            BinOp::Compare(_) | BinOp::Concat => return self.mistake("an operator of its own"),
        };
        Ok((made, kind))
    }

    fn limits(&mut self, int: Int) -> (Id, Id) {
        let ty = int.ty();
        (
            self.module.number(ty, int.least() as u64),
            self.module.number(ty, int.most() as u64),
        )
    }

    /// Whether what is out of range is below it
    fn goes_low(&mut self, own: u32, int: Int, a: Id, b: Id) -> Id {
        let ty = int.ty();
        let zero = self.module.number(ty, 0);
        match (int.signed, own) {
            (false, _) => self.module.number(Ty::Bool, (own == op::I_SUB).into()),
            (true, op::I_ADD) => self.compare_int(op::S_LESS, ty, b, zero),
            (true, op::I_SUB) => self.compare_int(op::S_GREATER, ty, b, zero),
            (true, _) => {
                let signs = self.int(op::BITWISE_XOR, ty, a, b);
                self.compare_int(op::S_LESS, ty, signs, zero)
            }
        }
    }

    /// The sum, the difference, or the product, cut to its width, and whether it is out of range
    pub(super) fn overflowing(&mut self, own: u32, int: Int, a: Id, b: Id) -> (Id, Id) {
        let ty = int.ty();
        let zero = self.module.number(ty, 0);
        // What fits in the bits that it is kept in, whatever `a` and `b` are
        let fits = !int.is_whole() && ((own != op::I_MUL) || ((2 * int.bits) <= (8 * ty.bytes())));
        if fits {
            let made = self.int(own, ty, a, b);
            let cut = self.cut(int, made);
            return (cut, self.compare_int(op::I_NOT_EQUAL, ty, cut, made));
        }
        match own {
            op::I_ADD | op::I_SUB => {
                let made = self.int(own, ty, a, b);
                let over = match (int.signed, own) {
                    (false, op::I_ADD) => self.compare_int(op::U_LESS, ty, made, a),
                    (false, _) => self.compare_int(op::U_LESS, ty, a, b),
                    (true, _) => {
                        // The sign of what is made is not that of `a`, though it had to be: `b` has
                        // the same as `a` in a sum, and the other in a difference.
                        let x = self.int(op::BITWISE_XOR, ty, a, made);
                        let y = self.int(op::BITWISE_XOR, ty, b, if own == op::I_ADD { made } else { a });
                        let signs = self.int(op::BITWISE_AND, ty, x, y);
                        self.compare_int(op::S_LESS, ty, signs, zero)
                    }
                };
                (made, over)
            }
            _ => {
                let (low, high) = self.whole_product(int, a, b);
                let cut = self.cut(int, low);
                let above = match int.signed {
                    true => {
                        let last = self.module.number(ty, u64::from((8 * ty.bytes()) - 1));
                        self.int(op::SHIFT_RIGHT_ARITHMETIC, ty, low, last)
                    }
                    false => zero,
                };
                let over = self.compare_int(op::I_NOT_EQUAL, ty, high, above);
                let lost = self.compare_int(op::I_NOT_EQUAL, ty, cut, low);
                (cut, self.either(over, lost))
            }
        }
    }

    /// The lower and the upper half of a product of numbers of 32 or 64 bits
    pub(super) fn whole_product(&mut self, int: Int, a: Id, b: Id) -> (Id, Id) {
        let ty = int.ty();
        if let (Some(x), Some(y)) = (self.module.known(a), self.module.known(b)) {
            let bits = 8 * ty.bytes();
            let whole = match int.signed {
                true => (i128::from(signed(ty, x)) * i128::from(signed(ty, y))) as u128,
                false => u128::from(x) * u128::from(y),
            };
            return (
                self.module.number(ty, whole as u64),
                self.module.number(ty, (whole >> bits) as u64),
            );
        }
        let pair = self.module.pair(ty);
        let op = if int.signed { op::S_MUL_EXTENDED } else { op::U_MUL_EXTENDED };
        let both = self.make_of(op, pair, &[a, b]);
        let own = self.module.ty(ty);
        let half = |this: &mut Self, index: u32| {
            let id = this.module.id();
            this.act(op::COMPOSITE_EXTRACT, &[own.0, id.0, both.0, index]);
            id
        };
        (half(self, 0), half(self, 1))
    }

    fn divide(&mut self, is_div: bool, mode: Mode, int: Int, a: Id, b: Id) -> Id {
        let ty = int.ty();
        let (zero, one) = (self.module.number(ty, 0), self.module.number(ty, 1));
        let mut by = b;
        if (mode != Mode::Unchecked) && (self.checks != Checks::None) {
            let is_zero = self.compare_int(op::I_EQUAL, ty, b, zero);
            self.check(is_zero, Trap::DivideByZero);
            by = self.select(is_zero, ty, one, b);
        }
        let op = match (is_div, int.signed) {
            (true, false) => op::U_DIV,
            (true, true) => op::S_DIV,
            (false, false) => op::U_MOD,
            (false, true) => op::S_REM,
        };
        if !int.signed {
            return self.int(op, ty, a, by);
        }
        // The one quotient that is out of range is that of the least number and -1, which SPIR-V
        // says nothing of. 0 - a is a / -1.
        let minus_one = self.module.number(ty, u64::MAX);
        let is_minus_one = self.compare_int(op::I_EQUAL, ty, by, minus_one);
        if ((mode == Mode::Unchecked) && is_div) || (self.module.known(is_minus_one) == Some(0)) {
            return self.int(op, ty, a, by);
        }
        let safe = self.select(is_minus_one, ty, one, by);
        let made = self.int(op, ty, a, safe);
        if !is_div {
            return self.select(is_minus_one, ty, zero, made);
        }
        let turned = self.int(op::I_SUB, ty, zero, a);
        let turned = self.cut(int, turned);
        let (least, most) = self.limits(int);
        let is_least = self.compare_int(op::I_EQUAL, ty, a, least);
        let special = match mode {
            Mode::Checked => {
                let over = self.both(is_minus_one, is_least);
                self.check(over, Trap::Overflow);
                turned
            }
            Mode::Saturating => self.select(is_least, ty, most, turned),
            _ => turned,
        };
        self.select(is_minus_one, ty, special, made)
    }

    fn shift(&mut self, is_left: bool, mode: Mode, int: Int, a: Id, (b, by): (Id, Int)) -> Id {
        let ty = int.ty();
        // A number of bits below 64 fits in either type, and a larger one, or one below 0, is found
        // before it is cut.
        let bits = self.module.number(by.ty(), int.bits.into());
        let is_past = self.compare_int(op::U_GREATER_EQUAL, by.ty(), b, bits);
        let count = match (by.ty(), ty) {
            (Ty::U64, Ty::U32) => self.low_word(b),
            (Ty::U32, Ty::U64) => self.widen(b, false),
            _ => b,
        };
        let mask = self.module.number(ty, u64::from(8 * ty.bytes()) - 1);
        let masked = match self.module.known(is_past) {
            Some(0) => count,
            _ => self.int(op::BITWISE_AND, ty, count, mask),
        };
        let left = |this: &mut Self, by: Id| {
            let made = this.int(op::SHIFT_LEFT_LOGICAL, ty, a, by);
            this.cut(int, made)
        };
        let right = if int.signed { op::SHIFT_RIGHT_ARITHMETIC } else { op::SHIFT_RIGHT_LOGICAL };
        if (mode == Mode::Saturating) && is_left {
            let zero = self.module.number(ty, 0);
            let made = left(self, masked);
            let back = self.int(right, ty, made, masked);
            let lost = self.compare_int(op::I_NOT_EQUAL, ty, back, a);
            let over = self.either(is_past, lost);
            let is_zero = self.compare_int(op::I_EQUAL, ty, a, zero);
            let (least, most) = self.limits(int);
            let end = match int.signed {
                true => {
                    let is_low = self.compare_int(op::S_LESS, ty, a, zero);
                    self.select(is_low, ty, least, most)
                }
                false => most,
            };
            let made = self.select(over, ty, end, made);
            return self.select(is_zero, ty, zero, made);
        }
        if mode == Mode::Unchecked {
            return if is_left { left(self, count) } else { self.int(right, ty, a, count) };
        }
        self.check(is_past, Trap::Overflow);
        if is_left { left(self, masked) } else { self.int(right, ty, a, masked) }
    }

    // ---------------------------------------------------------------------
    // Comparisons

    pub(super) fn compare(&mut self, how: Compare, kind: Kind, a: Id, b: Id) -> Id {
        let op = match kind {
            Kind::Float(_) => {
                let op = match how {
                    Compare::Eq => op::F_EQUAL,
                    Compare::Ne => op::F_UNORD_NOT_EQUAL,
                    Compare::Lt => op::F_LESS,
                    Compare::Le => op::F_LESS_EQUAL,
                    Compare::Gt => op::F_GREATER,
                    Compare::Ge => op::F_GREATER_EQUAL,
                };
                return self.make(op, Ty::Bool, &[a, b]);
            }
            Kind::Bool => {
                let (one, zero) = (self.u32(1), self.u32(0));
                let (x, y) = match how {
                    Compare::Eq | Compare::Ne => {
                        if let (Some(x), Some(y)) = (self.module.known(a), self.module.known(b)) {
                            return self.module.number(Ty::Bool, ((x == y) == (how == Compare::Eq)).into());
                        }
                        let op = if how == Compare::Eq { op::LOGICAL_EQUAL } else { op::LOGICAL_NOT_EQUAL };
                        return self.make(op, Ty::Bool, &[a, b]);
                    }
                    _ => (self.select(a, Ty::U32, one, zero), self.select(b, Ty::U32, one, zero)),
                };
                return self.compare(how, Kind::Int(Int::U32), x, y);
            }
            Kind::Int(Int { signed: true, .. }) => match how {
                Compare::Eq => op::I_EQUAL,
                Compare::Ne => op::I_NOT_EQUAL,
                Compare::Lt => op::S_LESS,
                Compare::Le => op::S_LESS_EQUAL,
                Compare::Gt => op::S_GREATER,
                Compare::Ge => op::S_GREATER_EQUAL,
            },
            Kind::Int(_) | Kind::Pointer => match how {
                Compare::Eq => op::I_EQUAL,
                Compare::Ne => op::I_NOT_EQUAL,
                Compare::Lt => op::U_LESS,
                Compare::Le => op::U_LESS_EQUAL,
                Compare::Gt => op::U_GREATER,
                Compare::Ge => op::U_GREATER_EQUAL,
            },
        };
        if let (Some(&(x, y, int)), Some(tag)) = (self.orders.get(&a), self.module.known(b)) {
            // `cmp(x, y) < .equal` is `x < y`, and so on.
            let how = match (how, tag) {
                (Compare::Lt, 1) | (Compare::Le | Compare::Eq, 0) => Some(Compare::Lt),
                (Compare::Ge, 1) | (Compare::Gt | Compare::Ne, 0) => Some(Compare::Ge),
                (Compare::Le, 1) | (Compare::Lt | Compare::Ne, 2) => Some(Compare::Le),
                (Compare::Gt, 1) | (Compare::Ge | Compare::Eq, 2) => Some(Compare::Gt),
                (Compare::Eq, 1) => Some(Compare::Eq),
                (Compare::Ne, 1) => Some(Compare::Ne),
                _ => None,
            };
            if let Some(how) = how {
                return self.compare(how, Kind::Int(int), x, y);
            }
        }
        let ty = self.ty_of(kind);
        self.compare_int(op, ty, a, b)
    }

    /// `Ord::cmp` of the numbers behind two references, as an `Ordering`
    pub(super) fn order_of(&mut self, args: &[Operand], to: PlaceId) -> Lowering<()> {
        let mut given = [(self.u32(0), Int::U32); 2];
        for (&arg, given) in args.iter().zip(&mut given) {
            let own = self.operand_ty(arg);
            let Some(ty) = self.pointee(own) else { return self.mistake("what a reference leads to") };
            let (kind, pointer) = (self.kind(ty)?, self.pointer_of(arg)?);
            let from = self.behind(pointer).spot;
            let value = self.read_number(kind, from)?;
            *given = match kind {
                Kind::Int(int) => (value, int),
                _ => (self.convert_number((value, kind), Kind::Int(Int::U32))?.0, Int::U32),
            };
        }
        let [(a, int), (b, _)] = given;
        let is_less = self.compare(Compare::Lt, Kind::Int(int), a, b);
        let is_same = self.compare(Compare::Eq, Kind::Int(int), a, b);
        let [less, same, more] = [0, 1, 2].map(|tag| self.u32(tag));
        let order = self.select(is_same, Ty::U32, same, more);
        let order = self.select(is_less, Ty::U32, less, order);
        if self.module.known(order).is_none() {
            self.orders.insert(order, (a, b, int));
        }
        self.give(to, order)
    }

    /// Compares the operands if they are pointers.
    pub(super) fn compare_pointers(&mut self, how: Compare, a: Operand, b: Operand) -> Lowering<Option<Id>> {
        let ty = self.operand_ty(a);
        if self.shape(ty)?.kind() != Some(Kind::Pointer) {
            return Ok(None);
        }
        let (a, b) = (self.pointer_of(a)?, self.pointer_of(b)?);
        Ok(Some(self.compare_two(how, a, b)))
    }

    pub(super) fn compare_two(&mut self, how: Compare, a: Pointer, b: Pointer) -> Id {
        let ty = if a.root == Root::Memory { Ty::U64 } else { Ty::U32 };
        if a.root != b.root {
            // They lead to different things, so no order is that of the program.
            return self.module.number(Ty::Bool, (how == Compare::Ne).into());
        }
        let same = match how {
            Compare::Eq | Compare::Ne => self.compare_int(op::I_EQUAL, ty, a.at, b.at),
            Compare::Lt => return self.compare_int(op::U_LESS, ty, a.at, b.at),
            Compare::Le => return self.compare_int(op::U_LESS_EQUAL, ty, a.at, b.at),
            Compare::Gt => return self.compare_int(op::U_GREATER, ty, a.at, b.at),
            Compare::Ge => return self.compare_int(op::U_GREATER_EQUAL, ty, a.at, b.at),
        };
        let same = match (a.len, b.len) {
            (Some(a), Some(b)) => {
                let lens = self.compare_int(op::I_EQUAL, Ty::U32, a, b);
                self.both(same, lens)
            }
            _ => same,
        };
        match (how, self.module.known(same)) {
            (Compare::Eq, _) => same,
            (_, Some(known)) => self.module.number(Ty::Bool, 1 - known),
            _ => self.make(op::LOGICAL_NOT, Ty::Bool, &[same]),
        }
    }

    // ---------------------------------------------------------------------
    // Conversions

    pub(super) fn convert(&mut self, how: Convert, from: Operand, ty: TyId, to: Spot) -> Lowering<()> {
        let own = self.operand_ty(from);
        match how {
            Convert::Number => match self.lanes_of(from)? {
                Some(lanes) => {
                    let result = self.shape(ty)?.leaves[0].kind;
                    self.each_lane(lanes, to, |this, [x, _]| this.convert_number(x, result), from, None)
                }
                None => {
                    let from = self.number_of(from)?;
                    let kind = self.kind(ty)?;
                    let (made, _) = self.convert_number(from, kind)?;
                    self.write_number(to, kind, made)
                }
            },
            Convert::Pointer => {
                let pointer = self.pointer_of(from)?;
                let pointer = self.pointer_to_other(own, ty, pointer)?;
                self.write_pointer(to, pointer)
            }
            Convert::Slice => {
                let pointer = self.pointer_of(from)?;
                let array = self.pointee(own);
                let Some(array) = array else { return self.mistake("what a pointer leads to") };
                let shape = self.shape(array)?;
                let Form::Array { len, .. } = shape.info.form else { return self.mistake("a pointer to an array") };
                let spot = self.behind(pointer).spot;
                let spot = self.first_element(&shape, spot);
                let len = self.u32(len as u32);
                let pointer = self.pointer(spot, Some(len))?;
                self.write_pointer(to, pointer)
            }
            Convert::Expose => self.wrong("a shader cannot have an address as a `usize`, which has 32 bits there"),
            Convert::Object | Convert::Upcast => {
                self.wrong("a shader cannot have an `any(...)`, whose functions are only known as it runs")
            }
        }
    }

    /// `pointer`, of the type `from`, as one of the type `to`
    fn pointer_to_other(&mut self, from: TyId, to: TyId, pointer: Pointer) -> Lowering<Pointer> {
        let elem = |this: &mut Self, ty: TyId| -> Lowering<TyId> {
            let Some(to) = this.pointee(ty) else { return this.mistake("what a pointer leads to") };
            Ok(match this.shape(to)?.info.form {
                Form::Slice(ref elem) => elem.ty,
                Form::Str => this.byte_ty(),
                _ => to,
            })
        };
        let is_wide = matches!(self.shape(to)?.info.form, Form::Wide(_));
        let len = pointer.len.filter(|_| is_wide);
        let (own, other) = (elem(self, from)?, elem(self, to)?);
        let Root::Object(..) = pointer.root else { return Ok(Pointer { len, ..pointer }) };
        if own == other {
            return Ok(Pointer { len, ..pointer });
        }
        // In a variable, a pointer counts values of its type.
        let count = |this: &mut Self, ty: TyId| Ok(this.shape(ty)?.leaves.first().map_or(0, |leaf| leaf.count));
        let (a, b): (u32, u32) = (count(self, own)?, count(self, other)?);
        let at = match (a, b) {
            _ if a == b => pointer.at,
            (_, 0) | (0, _) => return Ok(Pointer { root: Root::Nothing, at: self.u32(0), len }),
            _ if a.is_multiple_of(b) => {
                let by = self.u32(a / b);
                self.int(op::I_MUL, Ty::U32, pointer.at, by)
            }
            _ => {
                let spot = self.behind(pointer).spot;
                match self.as_array(other, spot)? {
                    Spot::Object { at, .. } => at,
                    _ => pointer.at,
                }
            }
        };
        Ok(Pointer { at, len, ..pointer })
    }

    pub(super) fn convert_number(&mut self, (value, from): Number, to: Kind) -> Lowering<Number> {
        let made = match (from, to) {
            _ if from == to => value,
            (Kind::Bool, Kind::Float(ty)) => {
                let one = if ty == Ty::F64 { 1.0_f64.to_bits() } else { 1.0_f32.to_bits().into() };
                let (one, zero) = (self.module.number(ty, one), self.module.number(ty, 0));
                self.select(value, ty, one, zero)
            }
            (Kind::Bool, Kind::Int(int)) => {
                let (one, zero) = (self.number(to, 1), self.module.number(int.ty(), 0));
                self.select(value, int.ty(), one, zero)
            }
            (Kind::Int(int), Kind::Bool) => {
                let zero = self.module.number(int.ty(), 0);
                self.compare_int(op::I_NOT_EQUAL, int.ty(), value, zero)
            }
            (Kind::Int(own), Kind::Int(int)) => {
                let value = match (own.ty(), int.ty()) {
                    (Ty::U32, Ty::U64) => self.widen(value, own.signed),
                    (Ty::U64, Ty::U32) => self.low_word(value),
                    _ => value,
                };
                self.cut(int, value)
            }
            (Kind::Int(own), Kind::Float(ty)) => self.make(
                if own.signed { op::CONVERT_S_TO_F } else { op::CONVERT_U_TO_F },
                ty,
                &[value],
            ),
            (Kind::Float(_), Kind::Float(ty)) => self.make(op::F_CONVERT, ty, &[value]),
            (Kind::Float(own), Kind::Int(int)) => self.float_to_int(value, own, int),
            _ => return self.mistake("a conversion of what is no number"),
        };
        Ok((made, to))
    }

    /// The nearest number of `int` towards 0, the least or the greatest for what is out of range,
    /// and 0 for NaN
    fn float_to_int(&mut self, value: Id, own: Ty, int: Int) -> Id {
        // Both are powers of two, or 0, so they are the same as floats.
        let (least, past) = (int.least() as f64, (int.most() + 1) as f64);
        let float = |this: &mut Self, value: f64| match own {
            Ty::F64 => this.module.number(own, value.to_bits()),
            _ => this.module.number(own, (value as f32).to_bits().into()),
        };
        let (from, past) = (float(self, least), float(self, past));
        let ty = int.ty();
        let made = self.make(
            if int.signed { op::CONVERT_F_TO_S } else { op::CONVERT_F_TO_U },
            ty,
            &[value],
        );
        let (least, most) = self.limits(int);
        let zero = self.module.number(ty, 0);
        // NaN is not above it, so that is 0 for a type without a sign.
        let is_in = self.make(op::F_GREATER, Ty::Bool, &[value, from]);
        let is_past = self.make(op::F_GREATER_EQUAL, Ty::Bool, &[value, past]);
        let made = self.select(is_in, ty, made, least);
        let made = self.select(is_past, ty, most, made);
        if !int.signed {
            return made;
        }
        let is_number = self.make(op::F_EQUAL, Ty::Bool, &[value, value]);
        self.select(is_number, ty, made, zero)
    }

    /// Whether `value` is one of the pattern type `ty`
    pub(super) fn is_in(&mut self, ty: TyId, (value, kind): Number) -> Lowering<Id> {
        let (Kind::Int(int), Some(ranges)) = (kind, sets::ranges(self.db, ty)) else {
            return self.mistake("the numbers of a type");
        };
        let own = int.ty();
        let (above, below) = match int.signed {
            true => (op::S_GREATER_EQUAL, op::S_LESS_EQUAL),
            false => (op::U_GREATER_EQUAL, op::U_LESS_EQUAL),
        };
        let mut found = self.module.number(Ty::Bool, 0);
        for (start, end) in ranges {
            let (from, to) = (
                self.module.number(own, start as u64),
                self.module.number(own, (end - 1) as u64),
            );
            let in_this = match start == (end - 1) {
                true => self.compare_int(op::I_EQUAL, own, value, from),
                false => {
                    let above = self.compare_int(above, own, value, from);
                    let below = self.compare_int(below, own, value, to);
                    self.both(above, below)
                }
            };
            found = self.either(found, in_this);
        }
        Ok(found)
    }
}

/// The bits of a number of 32 or 64 of them, as one with a sign
fn signed(ty: Ty, bits: u64) -> i64 {
    match ty {
        Ty::U64 => bits as i64,
        _ => i64::from(bits as u32 as i32),
    }
}
