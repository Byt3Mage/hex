// Fundamental types.
// Change ONLY these two, everything else derives automatically.

use crate::{FunctionId, SyscallId, word};

/// Register type.
pub type Reg = u8;

/// Instruction encoding:
/// - ABC: `[opcode(8)] [a: Reg] [b: Reg] [c: Reg]`
/// - ABx: `[opcode(8)] [a: Reg] [bx: remaining bits]`
/// - Ax:  `[opcode(8)] [ax: remaining bits]`
pub type Instruction = u32;

const REG_BITS: Instruction = Reg::BITS;
const REG_MASK: Instruction = (1 << REG_BITS) - 1;

const CODE_BITS: Instruction = u8::BITS;
const INST_BITS: Instruction = 32;

// Remaining bits after opcode and register fields are set (for ABC format)
const FIELD_A: Instruction = CODE_BITS;
const FIELD_B: Instruction = FIELD_A + REG_BITS;
const FIELD_C: Instruction = FIELD_B + REG_BITS;

// Remaining bits after opcode + one register (for ABx format)
const BX_BITS: Instruction = INST_BITS - FIELD_B;
const BX_MASK: Instruction = (1 << BX_BITS) - 1;

/// The most cases a `JTABLE` holds: its count sits in the `bx` field.
pub const JTABLE_MAX: usize = BX_MASK as usize;

// Remaining bits after opcode (for Ax format)
const AX_BITS: Instruction = INST_BITS - CODE_BITS;
const AX_MASK: Instruction = (1 << AX_BITS) - 1;

#[inline(always)]
const fn encode_reg(reg: Reg) -> Instruction {
    reg as Instruction
}

#[inline(always)]
const fn decode_reg(bits: Instruction) -> Reg {
    bits as Reg
}

macro_rules! count_tts {
    () => { 0usize };
    ($head:ident $(, $tail:ident)*) => {
        1usize + count_tts!($($tail),*)
    };
}

macro_rules! define_opcodes {
    ($($name:ident),*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(transparent)]
        pub struct Opcode(pub u8);

        impl Opcode {
            pub const COUNT: usize = count_tts!($($name),*);
            define_opcodes!(@consts 0u8, $($name),*);
        }

        impl core::fmt::Display for Opcode {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                match *self {
                    $(Self::$name => f.write_str(stringify!($name)),)*
                    other => write!(f, "UNKNOWN({other})"),
                }
            }
        }
    };

    (@consts $idx:expr, $name:ident $(, $rest:ident)*) => {
        pub const $name: Self = Self($idx);
        define_opcodes!(@consts ($idx + 1), $($rest),*);
    };

    (@consts $idx:expr,) => {};
}

define_opcodes! {
    COPY,  // Move ops
    LOADI, // inline immediate load
    LOADW, // single constant (word) load
    ADDK, SUBK, MULK, // int arith with constant-pool operand
    FADDK, FSUBK, FMULK, FDIVK, // float arith with constant-pool operand
    INOT, BNOT, INEG, FNEG, // Unary operations
    ITOF, UTOF, FTOI, FTOU, // int <-> float conversions (float -> int saturates)
    F32TOF64, F64TOF32, // f32 bits <-> f64 conversions
    SEXT8, SEXT16, SEXT32, // sign-extend low bits to 64
    ADD, SUB, MUL, // signed/unsigned int arithmetic
    ADDI, SUBI, MULI, // int arithmetic with small signed immediate
    ADDO, SUBO, MULO, // signed int arithmetic that throws the next word on overflow
    UADDO, USUBO, UMULO, // unsigned int arithmetic that throws the next word on overflow
    SDIV, SREM, // signed int division
    UDIV, UREM, // unsigned int division
    AND, OR, XOR, SHL, LSHR, ASHR, // bitwise / logical
    FADD, FSUB, FMUL, FDIV, FREM, // floating point arithmetic
    EQ, NE, // signed/unsigned int equality
    SLT, SGT, SLE, SGE, // signed int comparison
    ULT, UGT, ULE, UGE, // unsigned int comparison
    FEQ, FNE, FLT, FGT, FLE, FGE, // floating point comparison
    JMP, JMP_T, JMP_F, // Jump ops
    JEQ, JNE, // int equality compare-branch
    JSLT, JSGT, JSLE, JSGE, // signed int compare-branch
    JULT, JUGT, JULE, JUGE, // unsigned int compare-branch
    JFEQ, JFNE, JFLT, JFGT, JFLE, JFGE, // float compare-branch
    JTABLE, // indexed jump table
    LOAD, STORE, // word-sized memory ops
    LOAD8S, LOAD8U, LOAD16S, LOAD16U, LOAD32S, LOAD32U, // narrow loads (sign/zero-extend)
    STORE8, STORE16, STORE32, // narrow stores (truncate)
    MCOPY, MFILL, // bulk memory ops
    MSIZE, // memory size in bytes
    DADDR, // address in the current module's static data
    RET, CALL, TCALL, CALLR, TCALLR, // Return and call ops
    SYSCALL, // call the host through the current module's syscall table
    FREF, // module-qualified function reference
    THROW, // Unwind with a word in register a
    UNREACHABLE, // trap with Trap::Unreachable
    HALT // end program
}

pub const R0: Reg = 0;
const BX_BIAS: i64 = (BX_MASK >> 1) as i64;
const IMM8_BIAS: i64 = 128;

/// A signed immediate that provably fits the 8-bit instruction field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Imm8(u8);

impl Imm8 {
    /// Construct from any integer, returning None if it doesn't fit -128..=127.
    #[inline(always)]
    pub const fn from_int(word: i64) -> Option<Self> {
        if (word >= -128) && (word <= 127) { Some(Self((word + IMM8_BIAS) as u8)) } else { None }
    }

    /// Construct from a signed byte, which always fits.
    #[inline(always)]
    pub const fn from_i8(byte: i8) -> Self {
        // -128..=127 biased by 128 is 0..=255.
        Self(((byte as i16) + (IMM8_BIAS as i16)) as u8)
    }

    /// Try to fit an unsigned constant. Only 0..=127 succeed
    /// (the non-negative half of the i8 range).
    #[inline(always)]
    pub const fn from_uint(v: u64) -> Option<Self> {
        if v <= 127 { Some(Self((v as i64 + IMM8_BIAS) as u8)) } else { None }
    }

    /// Biased bits as they sit in the `c` field.
    #[inline(always)]
    pub const fn bits(self) -> Reg {
        self.0 as Reg
    }
}

pub mod inst {
    use super::*;

    #[inline(always)]
    pub const fn op(inst: Instruction) -> Opcode {
        Opcode((inst & 0xFF) as u8)
    }

    // ABC format
    #[inline(always)]
    pub const fn a(inst: Instruction) -> Reg {
        decode_reg((inst >> FIELD_A) & REG_MASK)
    }

    #[inline(always)]
    pub const fn b(inst: Instruction) -> Reg {
        decode_reg((inst >> FIELD_B) & REG_MASK)
    }

    #[inline(always)]
    pub const fn c(inst: Instruction) -> Reg {
        decode_reg((inst >> FIELD_C) & REG_MASK)
    }

    /// Decode the `c` field as a signed 8-bit immediate.
    #[inline(always)]
    pub const fn imm8(inst: Instruction) -> i64 {
        ((inst >> FIELD_C) & 0xFF) as i64 - IMM8_BIAS
    }

    // ABx Format
    #[inline(always)]
    pub const fn bx(inst: Instruction) -> Instruction {
        (inst >> FIELD_B) & BX_MASK
    }

    /// Decode `bx` as an excess-K signed immediate.
    #[inline(always)]
    pub const fn bx_imm(inst: Instruction) -> i64 {
        bx(inst) as i64 - (BX_MASK >> 1) as i64
    }

    // Ax Format
    #[inline(always)]
    pub const fn ax(inst: Instruction) -> Instruction {
        (inst >> FIELD_A) & AX_MASK
    }
}

#[inline(always)]
pub const fn encode_abc(Opcode(op): Opcode, a: Reg, b: Reg, c: Reg) -> Instruction {
    (op as Instruction) | (encode_reg(a) << FIELD_A) | (encode_reg(b) << FIELD_B) | (encode_reg(c) << FIELD_C)
}

#[inline(always)]
pub const fn encode_abx(Opcode(op): Opcode, a: Reg, bx: Instruction) -> Instruction {
    assert!(bx <= BX_MASK, "bx field overflow");
    (op as Instruction) | (encode_reg(a) << FIELD_A) | (bx << FIELD_B)
}

#[inline(always)]
pub const fn encode_ax(Opcode(op): Opcode, ax: Instruction) -> Instruction {
    assert!(ax <= AX_MASK, "ax field overflow");
    (op as Instruction) | (ax << FIELD_A)
}

#[inline(always)]
const fn encode_cmp_branch(op: Opcode, a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    [encode_abc(op, R0, a, b), target]
}

#[inline(always)]
const fn encode_abi(op: Opcode, dst: Reg, src: Reg, imm: Imm8) -> Instruction {
    encode_abc(op, dst, src, imm.bits())
}

#[inline(always)]
const fn encode_abk(op: Opcode, dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    let lo = konst as u32;
    let hi = (konst >> 32) as u32;
    [encode_abc(op, dst, src, R0), lo, hi]
}

// Move
#[inline(always)]
pub const fn copy(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::COPY, dst, src, R0)
}

#[inline(always)]
pub const fn loadw(dst: Reg, word: word) -> [Instruction; 3] {
    encode_abk(Opcode::LOADW, dst, R0, word)
}

#[inline(always)]
pub const fn loadi(dst: Reg, imm: i64) -> Instruction {
    assert!(imm >= -BX_BIAS && imm <= BX_BIAS, "loadi immediate out of range");
    encode_abx(Opcode::LOADI, dst, (imm + BX_BIAS) as Instruction)
}

// Unary ops
#[inline(always)]
pub const fn not(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::INOT, dst, src, R0)
}

#[inline(always)]
pub const fn bnot(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::BNOT, dst, src, R0)
}

#[inline(always)]
pub const fn ineg(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::INEG, dst, src, R0)
}

#[inline(always)]
pub const fn fneg(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::FNEG, dst, src, R0)
}

// Conversions
/// Signed int to float.
#[inline(always)]
pub const fn itof(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::ITOF, dst, src, R0)
}

/// Unsigned int to float.
#[inline(always)]
pub const fn utof(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::UTOF, dst, src, R0)
}

/// Float to signed int. Saturates at the i64 bounds; NaN becomes 0.
#[inline(always)]
pub const fn ftoi(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::FTOI, dst, src, R0)
}

/// Float to unsigned int. Saturates at the u64 bounds; negatives and NaN become 0.
#[inline(always)]
pub const fn ftou(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::FTOU, dst, src, R0)
}

/// Interpret the low 32 bits of `src` as f32 bits and widen to f64.
#[inline(always)]
pub const fn f32tof64(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::F32TOF64, dst, src, R0)
}

/// Round the f64 in `src` to f32; `dst` receives the f32 bits zero-extended.
#[inline(always)]
pub const fn f64tof32(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::F64TOF32, dst, src, R0)
}

/// Sign-extend the low 8 bits of `src`.
#[inline(always)]
pub const fn sext8(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::SEXT8, dst, src, R0)
}

/// Sign-extend the low 16 bits of `src`.
#[inline(always)]
pub const fn sext16(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::SEXT16, dst, src, R0)
}

/// Sign-extend the low 32 bits of `src`.
#[inline(always)]
pub const fn sext32(dst: Reg, src: Reg) -> Instruction {
    encode_abc(Opcode::SEXT32, dst, src, R0)
}

/// Jump-table header. Must be followed by `count + 1` target words:
/// the default target first, then the `count` case targets in index order.
/// An index `>= count` jumps to the default target.
#[inline(always)]
pub const fn jtable(idx: Reg, count: Instruction) -> Instruction {
    encode_abx(Opcode::JTABLE, idx, count)
}

// Signed/unsigned integer arithmetic
#[inline(always)]
pub const fn add(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::ADD, dst, a, b)
}

#[inline(always)]
pub const fn sub(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SUB, dst, a, b)
}

#[inline(always)]
pub const fn mul(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::MUL, dst, a, b)
}

/// `dst = a op b` for one of the checked opcodes, throwing `thrown` when
/// the result leaves the 64-bit range: the instruction, then `thrown`.
#[inline(always)]
const fn encode_checked(op: Opcode, dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    [encode_abc(op, dst, a, b), thrown]
}

#[inline(always)]
pub const fn addo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::ADDO, dst, a, b, thrown)
}
#[inline(always)]
pub const fn subo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::SUBO, dst, a, b, thrown)
}
#[inline(always)]
pub const fn mulo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::MULO, dst, a, b, thrown)
}
#[inline(always)]
pub const fn uaddo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::UADDO, dst, a, b, thrown)
}
#[inline(always)]
pub const fn usubo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::USUBO, dst, a, b, thrown)
}
#[inline(always)]
pub const fn umulo(dst: Reg, a: Reg, b: Reg, thrown: u32) -> [Instruction; 2] {
    encode_checked(Opcode::UMULO, dst, a, b, thrown)
}

#[inline(always)]
pub const fn addi(dst: Reg, src: Reg, imm: Imm8) -> Instruction {
    encode_abi(Opcode::ADDI, dst, src, imm)
}
#[inline(always)]
pub const fn subi(dst: Reg, src: Reg, imm: Imm8) -> Instruction {
    encode_abi(Opcode::SUBI, dst, src, imm)
}
#[inline(always)]
pub const fn muli(dst: Reg, src: Reg, imm: Imm8) -> Instruction {
    encode_abi(Opcode::MULI, dst, src, imm)
}

#[inline(always)]
pub const fn addk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::ADDK, dst, src, konst)
}

#[inline(always)]
pub const fn subk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::SUBK, dst, src, konst)
}

#[inline(always)]
pub const fn mulk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::MULK, dst, src, konst)
}

#[inline(always)]
pub const fn faddk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::FADDK, dst, src, konst)
}

#[inline(always)]
pub const fn fsubk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::FSUBK, dst, src, konst)
}
#[inline(always)]
pub const fn fmulk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::FMULK, dst, src, konst)
}
#[inline(always)]
pub const fn fdivk(dst: Reg, src: Reg, konst: word) -> [Instruction; 3] {
    encode_abk(Opcode::FDIVK, dst, src, konst)
}

// Signed integer division
#[inline(always)]
pub const fn sdiv(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SDIV, dst, a, b)
}

#[inline(always)]
pub const fn srem(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SREM, dst, a, b)
}

// Unsigned integer division
#[inline(always)]
pub const fn udiv(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::UDIV, dst, a, b)
}

#[inline(always)]
pub const fn urem(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::UREM, dst, a, b)
}

// Bitwise / logical operations
#[inline(always)]
pub const fn and(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::AND, dst, a, b)
}

#[inline(always)]
pub const fn or(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::OR, dst, a, b)
}

#[inline(always)]
pub const fn xor(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::XOR, dst, a, b)
}

/// Shift left. Shift amount is masked to 0..=63 (matches Rust's `wrapping_shl`).
#[inline(always)]
pub const fn shl(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SHL, dst, a, b)
}

/// Logical (zero-fill) shift right. Shift amount masked to 0..=63.
#[inline(always)]
pub const fn lshr(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::LSHR, dst, a, b)
}

/// Arithmetic (sign-extending) shift right. Shift amount masked to 0..=63.
#[inline(always)]
pub const fn ashr(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::ASHR, dst, a, b)
}

// Signed integer comparisons
#[inline(always)]
pub const fn eq(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::EQ, dst, a, b)
}

#[inline(always)]
pub const fn ne(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::NE, dst, a, b)
}

#[inline(always)]
pub const fn slt(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SLT, dst, a, b)
}

#[inline(always)]
pub const fn sgt(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SGT, dst, a, b)
}

#[inline(always)]
pub const fn sle(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SLE, dst, a, b)
}

#[inline(always)]
pub const fn sge(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::SGE, dst, a, b)
}

// Unsigned integer comparisons
#[inline(always)]
pub const fn ult(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::ULT, dst, a, b)
}

#[inline(always)]
pub const fn ugt(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::UGT, dst, a, b)
}

#[inline(always)]
pub const fn ule(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::ULE, dst, a, b)
}

#[inline(always)]
pub const fn uge(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::UGE, dst, a, b)
}

// Floating-point arithmetic
#[inline(always)]
pub const fn fadd(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FADD, dst, a, b)
}

#[inline(always)]
pub const fn fsub(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FSUB, dst, a, b)
}

#[inline(always)]
pub const fn fmul(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FMUL, dst, a, b)
}

#[inline(always)]
pub const fn fdiv(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FDIV, dst, a, b)
}

#[inline(always)]
pub const fn frem(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FREM, dst, a, b)
}

// Floating-point comparisons
#[inline(always)]
pub const fn feq(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FEQ, dst, a, b)
}

#[inline(always)]
pub const fn fne(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FNE, dst, a, b)
}

#[inline(always)]
pub const fn flt(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FLT, dst, a, b)
}

#[inline(always)]
pub const fn fgt(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FGT, dst, a, b)
}

#[inline(always)]
pub const fn fle(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FLE, dst, a, b)
}

#[inline(always)]
pub const fn fge(dst: Reg, a: Reg, b: Reg) -> Instruction {
    encode_abc(Opcode::FGE, dst, a, b)
}

// Jumps
#[inline(always)]
pub const fn jmp(target: Instruction) -> Instruction {
    encode_ax(Opcode::JMP, target)
}

#[inline(always)]
pub const fn jmpt(cond: Reg, target: Instruction) -> Instruction {
    encode_abx(Opcode::JMP_T, cond, target)
}

#[inline(always)]
pub const fn jmpf(cond: Reg, target: Instruction) -> Instruction {
    encode_abx(Opcode::JMP_F, cond, target)
}

#[inline(always)]
pub const fn jeq(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JEQ, a, b, target)
}
#[inline(always)]
pub const fn jne(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JNE, a, b, target)
}
#[inline(always)]
pub const fn jslt(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JSLT, a, b, target)
}
#[inline(always)]
pub const fn jsgt(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JSGT, a, b, target)
}
#[inline(always)]
pub const fn jsle(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JSLE, a, b, target)
}
#[inline(always)]
pub const fn jsge(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JSGE, a, b, target)
}
#[inline(always)]
pub const fn jult(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JULT, a, b, target)
}
#[inline(always)]
pub const fn jugt(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JUGT, a, b, target)
}
#[inline(always)]
pub const fn jule(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JULE, a, b, target)
}
#[inline(always)]
pub const fn juge(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JUGE, a, b, target)
}
#[inline(always)]
pub const fn jfeq(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFEQ, a, b, target)
}
#[inline(always)]
pub const fn jfne(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFNE, a, b, target)
}
#[inline(always)]
pub const fn jflt(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFLT, a, b, target)
}
#[inline(always)]
pub const fn jfgt(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFGT, a, b, target)
}
#[inline(always)]
pub const fn jfle(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFLE, a, b, target)
}
#[inline(always)]
pub const fn jfge(a: Reg, b: Reg, target: Instruction) -> [Instruction; 2] {
    encode_cmp_branch(Opcode::JFGE, a, b, target)
}

// Memory ops. Address = R[ptr] + off, where `off` is an unsigned byte offset.
// Loads:  a = dst,   b = ptr, c = off.
// Stores: a = word, b = ptr, c = off.

/// Load the word at `[ptr + off]`.
#[inline(always)]
pub const fn load(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD, dst, ptr, off as Reg)
}

/// Load the byte at `[ptr + off]`, sign-extended.
#[inline(always)]
pub const fn load8s(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD8S, dst, ptr, off as Reg)
}

/// Load the byte at `[ptr + off]`, zero-extended.
#[inline(always)]
pub const fn load8u(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD8U, dst, ptr, off as Reg)
}

/// Load the 16-bit word at `[ptr + off]`, sign-extended.
#[inline(always)]
pub const fn load16s(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD16S, dst, ptr, off as Reg)
}

/// Load the 16-bit word at `[ptr + off]`, zero-extended.
#[inline(always)]
pub const fn load16u(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD16U, dst, ptr, off as Reg)
}

/// Load the 32-bit word at `[ptr + off]`, sign-extended.
#[inline(always)]
pub const fn load32s(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD32S, dst, ptr, off as Reg)
}

/// Load the 32-bit word at `[ptr + off]`, zero-extended.
#[inline(always)]
pub const fn load32u(dst: Reg, ptr: Reg, off: u8) -> Instruction {
    encode_abc(Opcode::LOAD32U, dst, ptr, off as Reg)
}

/// Store the word in `val` to `[ptr + off]`.
#[inline(always)]
pub const fn store(ptr: Reg, off: u8, val: Reg) -> Instruction {
    encode_abc(Opcode::STORE, val, ptr, off as Reg)
}

/// Store the low byte of `val` to `[ptr + off]`.
#[inline(always)]
pub const fn store8(ptr: Reg, off: u8, val: Reg) -> Instruction {
    encode_abc(Opcode::STORE8, val, ptr, off as Reg)
}

/// Store the low 16 bits of `val` to `[ptr + off]`.
#[inline(always)]
pub const fn store16(ptr: Reg, off: u8, val: Reg) -> Instruction {
    encode_abc(Opcode::STORE16, val, ptr, off as Reg)
}

/// Store the low 32 bits of `val` to `[ptr + off]`.
#[inline(always)]
pub const fn store32(ptr: Reg, off: u8, val: Reg) -> Instruction {
    encode_abc(Opcode::STORE32, val, ptr, off as Reg)
}

/// Copy `R[len]` bytes from `[R[src]]` to `[R[dst]]`. Overlapping ranges are
/// handled as memmove.
#[inline(always)]
pub const fn mcopy(dst: Reg, src: Reg, len: Reg) -> Instruction {
    encode_abc(Opcode::MCOPY, dst, src, len)
}

/// Fill `R[len]` bytes at `[R[dst]]` with the low byte of `R[val]`.
#[inline(always)]
pub const fn mfill(dst: Reg, val: Reg, len: Reg) -> Instruction {
    encode_abc(Opcode::MFILL, dst, val, len)
}

/// Write the size of linear memory in bytes to `dst`.
#[inline(always)]
pub const fn msize(dst: Reg) -> Instruction {
    encode_abc(Opcode::MSIZE, dst, R0, R0)
}

/// Write the address of byte `offset` of the current module's static data
/// to `dst`. The offset is the word after the instruction; the address is
/// the module's data base, fixed when the module set is laid out, plus the
/// offset.
#[inline(always)]
pub const fn daddr(dst: Reg, offset: u32) -> [Instruction; 2] {
    [encode_abc(Opcode::DADDR, dst, R0, R0), offset]
}

// Call and return
/// Call function `func` of the current module. Arguments start at register `ret`;
/// returns are written back starting at `ret`.
#[inline(always)]
pub const fn call(ret: Reg, func: Instruction) -> Instruction {
    encode_abx(Opcode::CALL, ret, func)
}

/// Call the function referenced by register `func`, which holds a packed
/// reference produced by `FREF` (see [`crate::pack_fn_ref`]).
#[inline(always)]
pub const fn callr(ret: Reg, func: Reg) -> Instruction {
    encode_abc(Opcode::CALLR, ret, func, R0)
}

/// Tail-call function `func` of the current module with arguments starting at `ret`.
#[inline(always)]
pub const fn tcall(ret: Reg, func: Instruction) -> Instruction {
    encode_abx(Opcode::TCALL, ret, func)
}

/// Tail-call the function referenced by register `func` (a packed reference).
#[inline(always)]
pub const fn tcallr(ret: Reg, func: Reg) -> Instruction {
    encode_abc(Opcode::TCALLR, ret, func, R0)
}

/// Call syscall `syscall` of the current module's syscall table. Its `narg`
/// arguments start at register `base`, and its `nret` returns are written
/// back from `base`. The table index is the word after the instruction.
#[inline(always)]
pub const fn syscall(base: Reg, narg: Reg, nret: Reg, syscall: SyscallId) -> [Instruction; 2] {
    [encode_abc(Opcode::SYSCALL, base, narg, nret), syscall]
}

/// Write a packed reference to function `func` of the current module to `dst`.
/// An imported function yields a reference to its import target.
#[inline(always)]
pub const fn fref(dst: Reg, func: FunctionId) -> Instruction {
    encode_abx(Opcode::FREF, dst, func as Instruction)
}

#[inline(always)]
pub const fn ret() -> Instruction {
    encode_ax(Opcode::RET, 0)
}

#[inline(always)]
pub const fn throw(val: Reg) -> Instruction {
    encode_abc(Opcode::THROW, val, R0, R0)
}

/// Trap with `Trap::Unreachable`.
#[inline(always)]
pub const fn unreachable() -> Instruction {
    encode_ax(Opcode::UNREACHABLE, 0)
}

#[inline(always)]
pub const fn halt() -> Instruction {
    encode_ax(Opcode::HALT, 0)
}
