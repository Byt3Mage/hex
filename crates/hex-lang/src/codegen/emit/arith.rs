//! Arithmetic on scalars: binary and unary operations, overflow tests and
//! casts. Every result is left normalized (see `repr`).

use hex_vm::{
    Opcode, and, bnot, copy, encode_abc, eq, f32tof64, f64tof32, fneg, ftoi, ftou, ineg, itof, mul, ne, not, sdiv,
    sext8, sext16, sext32, slt, udiv, uge, ugt, ult, utof, xor,
};

use super::FnGen;
use crate::{
    codegen::{
        helpers::Helper,
        tables::binops::{self, Kind},
    },
    layout::{LayoutKind, Scalar},
    mir::{Base, BinOp, Const, Operand, Proj, UnOp, types},
    sema::{tables::casts::Cast, ty::TyId},
};

impl FnGen<'_, '_> {
    /// The scalar a value of `ty` is.
    pub fn scalar_of(&mut self, ty: TyId) -> Scalar {
        match self.g.db.layout(ty).kind.clone() {
            LayoutKind::Scalar(scalar) => scalar,
            other => unreachable!("arithmetic on a scalar, not {other:?}"),
        }
    }

    /// A register holding a one-register operand: the register of the
    /// local, or of the field of a local, it names when that is held in
    /// registers, or else a scratch one it is loaded into.
    pub fn operand_reg(&mut self, operand: &Operand) -> u8 {
        if let Some(place) = operand.place()
            && let Base::Local(_) = place.base
            && self
                .body
                .projs(*place)
                .iter()
                .all(|proj| matches!(proj, Proj::Field(_)))
            && let super::loc::At::Regs(reg) = self.place(place).at
        {
            return reg;
        }
        let ty = types::operand_ty(self.g.db, &self.body, operand).expect("lowered operands are valid");
        let loc = self.value_loc(ty);
        self.operand_to(operand, &loc);
        match loc.at {
            super::loc::At::Regs(reg) => reg,
            _ => unreachable!("a scalar operand is held in a register"),
        }
    }

    pub fn operand_scalar(&mut self, operand: &Operand) -> Scalar {
        let ty = types::operand_ty(self.g.db, &self.body, operand).expect("lowered operands are valid");
        self.scalar_of(ty)
    }

    /// `dst = a op b`.
    pub fn binary(&mut self, op: BinOp, a: &Operand, b: &Operand, dst: u8) {
        if std::mem::take(&mut self.checking) {
            return self.checked(op, a, b, dst);
        }
        let scalar = self.operand_scalar(a);
        if let Some((var, value)) = const_operand(op, scalar, a, b) {
            let reg = self.operand_reg(var);
            let opcode = match op {
                BinOp::Add => Opcode::ADD,
                BinOp::Sub => Opcode::SUB,
                _ => Opcode::MUL,
            };
            self.const_op(opcode, dst, reg, value);
            self.normalize(dst, scalar);
            return;
        }
        let (ra, rb) = (self.operand_reg(a), self.operand_reg(b));
        let kind = kind_of(scalar);
        let row = binops::row(op, kind);
        match scalar {
            Scalar::Float { bytes: 4 } => {
                let (fa, fb) = (self.reg(), self.reg());
                self.asm.op(f32tof64(fa, ra));
                self.asm.op(f32tof64(fb, rb));
                self.asm.op(encode_abc(row.opcode, dst, fa, fb));
                if !op.is_comparison() {
                    self.asm.op(f64tof32(dst, dst));
                }
            }
            _ => {
                self.asm.op(encode_abc(row.opcode, dst, ra, rb));
                if row.wraps {
                    self.normalize(dst, scalar);
                }
            }
        }
    }

    /// `dst = whether a op b overflows its integer type`.
    pub fn overflows(&mut self, op: BinOp, a: &Operand, b: &Operand, dst: u8) {
        let scalar = self.operand_scalar(a);
        let Scalar::Int { bytes, signed } = scalar else {
            unreachable!("only integer operations overflow")
        };
        let (ra, rb) = (self.operand_reg(a), self.operand_reg(b));
        let zero = self.frame.zero;
        let narrow = bytes < 8;
        match op {
            BinOp::Add | BinOp::Sub => {
                let r = self.reg();
                let opcode = if op == BinOp::Add { Opcode::ADD } else { Opcode::SUB };
                self.asm.op(encode_abc(opcode, r, ra, rb));
                match (signed, narrow) {
                    (true, true) => self.differs_when_normalized(dst, r, scalar),
                    (true, false) => {
                        // Overflow when the result's sign differs from both
                        // operands' (add) or from `a`'s while `b`'s differs
                        // from `a`'s (sub).
                        let (x, y) = (self.reg(), self.reg());
                        match op {
                            BinOp::Add => {
                                self.asm.op(xor(x, ra, r));
                                self.asm.op(xor(y, rb, r));
                            }
                            _ => {
                                self.asm.op(xor(x, ra, rb));
                                self.asm.op(xor(y, ra, r));
                            }
                        }
                        self.asm.op(and(x, x, y));
                        self.asm.op(slt(dst, x, zero));
                    }
                    (false, _) if op == BinOp::Sub => self.asm.op(ult(dst, ra, rb)),
                    (false, true) => {
                        let max = self.reg();
                        self.asm.konst(max, max_unsigned(bytes));
                        self.asm.op(ugt(dst, r, max));
                    }
                    (false, false) => self.asm.op(ult(dst, r, ra)),
                }
            }
            BinOp::Mul if bytes <= 4 => {
                // The exact product fits 64 bits.
                let r = self.reg();
                self.asm.op(mul(r, ra, rb));
                match signed {
                    true => self.differs_when_normalized(dst, r, scalar),
                    false => {
                        let max = self.reg();
                        self.asm.konst(max, max_unsigned(bytes));
                        self.asm.op(ugt(dst, r, max));
                    }
                }
            }
            BinOp::Mul => {
                // `a * b` overflows when `a != 0` and dividing the wrapped
                // product by `a` does not give `b` back; for signed values,
                // `a == -1` is tested apart, since `MIN / -1` itself
                // overflows.
                let done = self.asm.label();
                let (r, q) = (self.reg(), self.reg());
                self.asm.op(hex_vm::loadi(dst, 0));
                self.asm.branch(Opcode::JEQ, ra, zero, done);
                if signed {
                    let (minus_one, min) = (self.reg(), self.reg());
                    let general = self.asm.label();
                    self.asm.konst(minus_one, u64::MAX);
                    self.asm.branch(Opcode::JNE, ra, minus_one, general);
                    self.asm.konst(min, i64::MIN as u64);
                    self.asm.op(eq(dst, rb, min));
                    self.asm.jmp(done);
                    self.asm.bind(general);
                    self.asm.op(mul(r, ra, rb));
                    self.asm.op(sdiv(q, r, ra));
                } else {
                    self.asm.op(mul(r, ra, rb));
                    self.asm.op(udiv(q, r, ra));
                }
                self.asm.op(ne(dst, q, rb));
                self.asm.bind(done);
            }
            BinOp::Div => match signed {
                // `MIN / -1`.
                true => {
                    let (min, minus_one, t) = (self.reg(), self.reg(), self.reg());
                    self.asm.konst(min, min_signed(bytes));
                    self.asm.konst(minus_one, u64::MAX);
                    self.asm.op(eq(t, ra, min));
                    self.asm.op(eq(dst, rb, minus_one));
                    self.asm.op(and(dst, dst, t));
                }
                false => self.asm.op(hex_vm::loadi(dst, 0)),
            },
            BinOp::Shl | BinOp::Shr => {
                // The amount, read as unsigned, reaches the width; a
                // negative amount is sign-extended to a huge one.
                let width = self.reg();
                self.asm.konst(width, u64::from(bytes) * 8);
                self.asm.op(uge(dst, rb, width));
            }
            _ => unreachable!("only arithmetic and shifts overflow"),
        }
    }

    /// `dst = whether normalizing r to the width of scalar changes it`.
    fn differs_when_normalized(&mut self, dst: u8, r: u8, scalar: Scalar) {
        let t = self.reg();
        self.asm.op(copy(t, r));
        self.normalize(t, scalar);
        self.asm.op(ne(dst, t, r));
    }

    /// `dst = op a`.
    pub fn unary(&mut self, op: UnOp, a: &Operand, dst: u8) {
        let scalar = self.operand_scalar(a);
        let ra = self.operand_reg(a);
        match (op, scalar) {
            (UnOp::Neg, Scalar::Float { bytes: 8 }) => self.asm.op(fneg(dst, ra)),
            (UnOp::Neg, Scalar::Float { .. }) => {
                let sign = self.reg();
                self.asm.konst(sign, 0x8000_0000);
                self.asm.op(xor(dst, ra, sign));
            }
            (UnOp::Neg, _) => {
                self.asm.op(ineg(dst, ra));
                self.normalize(dst, scalar);
            }
            (UnOp::BitNot, _) => {
                self.asm.op(not(dst, ra));
                self.normalize(dst, scalar);
            }
            (UnOp::Not, _) => self.asm.op(bnot(dst, ra)),
        }
    }

    /// `dst = a as to`, by the rule `cast`.
    pub fn cast(&mut self, cast: Cast, a: &Operand, to: TyId, dst: u8) {
        let from_ty = types::operand_ty(self.g.db, &self.body, a).expect("lowered operands are valid");
        match cast {
            Cast::Identity | Cast::BoolToInt | Cast::ByteToChar | Cast::RefToRaw | Cast::RawToRaw => {
                let width = self.repr(to).width();
                let src = self.value_loc(from_ty);
                self.operand_to(a, &src);
                if let super::loc::At::Regs(first) = src.at {
                    self.copy_regs(dst, first, width);
                }
            }
            Cast::IntToInt | Cast::CharToInt | Cast::EnumToInt => {
                let ra = self.operand_reg(a);
                self.asm.op(copy(dst, ra));
                let target = self.scalar_of(to);
                self.normalize(dst, target);
            }
            Cast::IntToFloat => {
                let from = self.scalar_of(from_ty);
                let target = self.scalar_of(to);
                let ra = self.operand_reg(a);
                let Scalar::Int { bytes, signed } = from else { unreachable!("an integer source") };
                match target {
                    Scalar::Float { bytes: 4 } if bytes == 8 => {
                        // An `f64` holds only 53 bits, so a wide integer is
                        // rounded once, straight to `f32`.
                        let helper = self.g.helper(Helper::IntToF32 { signed });
                        let window = self.regs(1);
                        self.asm.op(copy(window, ra));
                        self.asm.op(hex_vm::call(window, u32::from(helper)));
                        self.reach(window, 1);
                        self.asm.op(copy(dst, window));
                    }
                    Scalar::Float { bytes: float } => {
                        self.asm.op(if signed { itof(dst, ra) } else { utof(dst, ra) });
                        if float == 4 {
                            self.asm.op(f64tof32(dst, dst));
                        }
                    }
                    _ => unreachable!("a float target"),
                }
            }
            Cast::FloatToInt => {
                let from = self.scalar_of(from_ty);
                let target = self.scalar_of(to);
                let ra = self.operand_reg(a);
                let wide = match from {
                    Scalar::Float { bytes: 4 } => {
                        let t = self.reg();
                        self.asm.op(f32tof64(t, ra));
                        t
                    }
                    _ => ra,
                };
                let Scalar::Int { bytes, signed } = target else { unreachable!("an integer target") };
                self.asm.op(if signed { ftoi(dst, wide) } else { ftou(dst, wide) });
                if bytes < 8 {
                    self.clamp(dst, bytes, signed);
                }
            }
            Cast::FloatToFloat => {
                let from = self.scalar_of(from_ty);
                let target = self.scalar_of(to);
                let ra = self.operand_reg(a);
                match (from, target) {
                    (Scalar::Float { bytes: 4 }, Scalar::Float { bytes: 8 }) => self.asm.op(f32tof64(dst, ra)),
                    (Scalar::Float { bytes: 8 }, Scalar::Float { bytes: 4 }) => self.asm.op(f64tof32(dst, ra)),
                    _ => self.asm.op(copy(dst, ra)),
                }
            }
        }
    }

    /// Saturates the 64-bit integer in `reg` to an integer of `bytes`.
    fn clamp(&mut self, reg: u8, bytes: u8, signed: bool) {
        let bound = self.reg();
        let done = self.asm.label();
        match signed {
            true => {
                let above = self.asm.label();
                self.asm.konst(bound, min_signed(bytes));
                self.asm.branch(Opcode::JSGE, reg, bound, above);
                self.asm.op(copy(reg, bound));
                self.asm.jmp(done);
                self.asm.bind(above);
                self.asm
                    .konst(bound, (min_signed(bytes) as i64).wrapping_neg().wrapping_sub(1) as u64);
                self.asm.branch(Opcode::JSLE, reg, bound, done);
                self.asm.op(copy(reg, bound));
            }
            false => {
                self.asm.konst(bound, max_unsigned(bytes));
                self.asm.branch(Opcode::JULE, reg, bound, done);
                self.asm.op(copy(reg, bound));
            }
        }
        self.asm.bind(done);
    }

    /// Brings the integer in `reg` back to the width of `scalar`:
    /// sign-extended for a signed type, zero-extended otherwise.
    pub fn normalize(&mut self, reg: u8, scalar: Scalar) {
        let Scalar::Int { bytes, signed } = scalar else { return };
        match (bytes, signed) {
            (8, _) => {}
            (1, true) => self.asm.op(sext8(reg, reg)),
            (2, true) => self.asm.op(sext16(reg, reg)),
            (4, true) => self.asm.op(sext32(reg, reg)),
            (_, false) => {
                let mask = self.reg();
                self.asm.konst(mask, max_unsigned(bytes));
                self.asm.op(and(reg, reg, mask));
            }
            _ => unreachable!("integers are 1, 2, 4 or 8 bytes"),
        }
    }
}

/// How the VM sees a scalar.
pub fn kind_of(scalar: Scalar) -> Kind {
    match scalar {
        Scalar::Int { signed: true, .. } => Kind::Signed,
        Scalar::Float { .. } => Kind::Float,
        _ => Kind::Unsigned,
    }
}

/// The largest unsigned integer of `bytes`.
pub fn max_unsigned(bytes: u8) -> u64 {
    match bytes {
        8 => u64::MAX,
        _ => (1u64 << (u32::from(bytes) * 8)) - 1,
    }
}

/// The smallest signed integer of `bytes`, sign-extended to 64 bits.
pub fn min_signed(bytes: u8) -> u64 {
    (-(1i128 << ((u32::from(bytes) * 8) - 1))) as i64 as u64
}

/// For an integer sum, difference, or product with a constant: the other
/// operand and the constant, which the instruction's constant forms take.
/// The constant must be the right operand of a difference.
fn const_operand<'o>(op: BinOp, scalar: Scalar, a: &'o Operand, b: &'o Operand) -> Option<(&'o Operand, u64)> {
    if !matches!(scalar, Scalar::Int { .. }) {
        return None;
    }
    let constant = |operand: &Operand| match operand {
        Operand::Const(Const::Scalar { bits, .. }) => Some(*bits),
        _ => None,
    };
    match op {
        BinOp::Add | BinOp::Mul => constant(b)
            .map(|bits| (a, bits))
            .or_else(|| constant(a).map(|bits| (b, bits))),
        BinOp::Sub => constant(b).map(|bits| (a, bits)),
        _ => None,
    }
}
