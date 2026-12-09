//! Bytecode verification. [`Module::verify`] is the only way to construct a
//! [`Module`]; it establishes every invariant documented on that type.

use core::ops::Range;

use crate::{
    FnType, Function, FunctionId, ImportId, Module, RawModule, Reg, RelocTarget, SyscallId,
    instruction::{Instruction, Opcode, inst},
};

#[derive(thiserror::Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyErrorKind {
    #[error("scratch buffer holds {have} words; {need} are required")]
    ScratchTooSmall { have: usize, need: usize },

    #[error("module has {0} functions; ids must fit in FunctionId")]
    TooManyFunctions(usize),

    #[error("module has {0} imports; ids must fit in ImportId")]
    TooManyImports(usize),

    #[error("module has {0} syscalls; ids must fit in SyscallId")]
    TooManySyscalls(usize),

    #[error("bytecode functions must start at pc 0 and appear in id order with increasing entry pcs")]
    FunctionLayout,

    #[error("function has no code")]
    EmptyFunction,

    #[error("narg or nret exceeds nreg")]
    FrameShape,

    #[error("unknown opcode {0}")]
    UnknownOpcode(u8),

    #[error("instruction extends past the end of its function")]
    Truncated,

    #[error("register r{reg} is not below nreg {nreg}")]
    Register { reg: Reg, nreg: Reg },

    #[error("call window at r{base} with {narg} arguments exceeds nreg {nreg}")]
    CallWindow { base: Reg, narg: Reg, nreg: Reg },

    #[error("function id {0} does not exist")]
    Function(usize),

    #[error("import id {0} does not exist")]
    Import(ImportId),

    #[error("syscall id {0} does not exist")]
    Syscall(SyscallId),

    #[error("SYSCALL passes other register counts than syscall {0}'s table entry")]
    SyscallCounts(SyscallId),

    #[error("target {0} is not an instruction start in this function")]
    Target(usize),

    #[error("function does not end with a terminator")]
    FallThrough,

    #[error("handler span {start}..{end} is outside the handler table")]
    HandlerSpan { start: u32, end: u32 },

    #[error("handler {0} has an invalid pc range, entry pc or catch register")]
    Handler(usize),

    #[error("export {0} names a missing or imported function")]
    Export(usize),

    #[error("static data holds {0} bytes; at most u32::MAX are allowed")]
    DataTooLarge(usize),

    #[error("data offset {0} is past the end of the module's data")]
    DataOffset(u32),

    #[error("relocation {0} lies outside the data or names a missing function or data offset")]
    Relocation(usize),
}

/// A verification failure, located by function and pc where applicable.
#[derive(thiserror::Error, Debug, Clone, Copy, PartialEq, Eq)]
#[error("{kind} (function {function:?}, pc {pc:?})")]
pub struct VerifyError {
    pub function: Option<FunctionId>,
    pub pc: Option<usize>,
    pub kind: VerifyErrorKind,
}

#[inline]
fn fail<T>(function: Option<FunctionId>, pc: Option<usize>, kind: VerifyErrorKind) -> Result<T, VerifyError> {
    Err(VerifyError { function, pc, kind })
}

/// Number of `u32` scratch words [`Module::verify`] needs for `code_len`
/// instruction words: one bit per word.
pub const fn scratch_len(code_len: usize) -> usize {
    code_len.div_ceil(32)
}

/// One bit per instruction word, set where an instruction starts.
struct Starts<'a>(&'a mut [u32]);

impl Starts<'_> {
    #[inline]
    fn set(&mut self, pc: usize) {
        self.0[pc / 32] |= 1u32 << (pc % 32);
    }

    #[inline]
    fn get(&self, pc: usize) -> bool {
        ((self.0[pc / 32] >> (pc % 32)) & 1) != 0
    }
}

/// Operand layout of an opcode, as far as verification is concerned.
#[derive(Clone, Copy)]
enum Form {
    /// No operands: RET, HALT, UNREACHABLE.
    None,
    /// Register a: THROW, MSIZE.
    A,
    /// Registers a, b (c, if used, is an immediate): moves, unary ops,
    /// conversions, ADDI/SUBI/MULI, loads, stores.
    AB,
    /// Registers a, b, c: binary ops, comparisons, MCOPY, MFILL.
    Abc,
    /// Registers a, b, c, then one word thrown on overflow: ADDO..UMULO.
    AbcWord,
    /// Registers a, b, then a two-word inline constant: ADDK..FDIVK.
    ABK,
    /// Register a, then a two-word inline constant: LOADW.
    AK,
    /// Register a, then one data-offset word: DADDR.
    AData,
    /// Register a, bx immediate: LOADI.
    AImm,
    /// Register a, bx target: JMP_T, JMP_F.
    CondJump,
    /// ax target: JMP.
    Jump,
    /// Register a, bx case count, then default + count target words: JTABLE.
    Table,
    /// Registers b, c, then one target word: compare-branches.
    CmpBranch,
    /// a = argument base, bx = function id: CALL, TCALL.
    Call,
    /// a = argument base, b = register holding a function reference: CALLR, TCALLR.
    CallR,
    /// Register a, bx = function id: FREF.
    FRef,
    /// a = window base, b = argument count, c = return count, then one
    /// syscall-table index word: SYSCALL.
    Syscall,
}

fn form_of(op: Opcode) -> Option<Form> {
    use Form::*;
    Some(match op {
        Opcode::RET | Opcode::HALT | Opcode::UNREACHABLE => None,
        Opcode::THROW | Opcode::MSIZE => A,

        Opcode::COPY
        | Opcode::INOT
        | Opcode::BNOT
        | Opcode::INEG
        | Opcode::FNEG
        | Opcode::ITOF
        | Opcode::UTOF
        | Opcode::FTOI
        | Opcode::FTOU
        | Opcode::F32TOF64
        | Opcode::F64TOF32
        | Opcode::SEXT8
        | Opcode::SEXT16
        | Opcode::SEXT32
        | Opcode::ADDI
        | Opcode::SUBI
        | Opcode::MULI
        | Opcode::LOAD
        | Opcode::LOAD8S
        | Opcode::LOAD8U
        | Opcode::LOAD16S
        | Opcode::LOAD16U
        | Opcode::LOAD32S
        | Opcode::LOAD32U
        | Opcode::STORE
        | Opcode::STORE8
        | Opcode::STORE16
        | Opcode::STORE32 => AB,

        Opcode::ADD
        | Opcode::SUB
        | Opcode::MUL
        | Opcode::SDIV
        | Opcode::SREM
        | Opcode::UDIV
        | Opcode::UREM
        | Opcode::AND
        | Opcode::OR
        | Opcode::XOR
        | Opcode::SHL
        | Opcode::LSHR
        | Opcode::ASHR
        | Opcode::FADD
        | Opcode::FSUB
        | Opcode::FMUL
        | Opcode::FDIV
        | Opcode::FREM
        | Opcode::EQ
        | Opcode::NE
        | Opcode::SLT
        | Opcode::SGT
        | Opcode::SLE
        | Opcode::SGE
        | Opcode::ULT
        | Opcode::UGT
        | Opcode::ULE
        | Opcode::UGE
        | Opcode::FEQ
        | Opcode::FNE
        | Opcode::FLT
        | Opcode::FGT
        | Opcode::FLE
        | Opcode::FGE
        | Opcode::MCOPY
        | Opcode::MFILL => Abc,

        Opcode::ADDO | Opcode::SUBO | Opcode::MULO | Opcode::UADDO | Opcode::USUBO | Opcode::UMULO => AbcWord,

        Opcode::DADDR => AData,

        Opcode::ADDK | Opcode::SUBK | Opcode::MULK | Opcode::FADDK | Opcode::FSUBK | Opcode::FMULK | Opcode::FDIVK => {
            ABK
        }
        Opcode::LOADW => AK,
        Opcode::LOADI => AImm,

        Opcode::JMP_T | Opcode::JMP_F => CondJump,
        Opcode::JMP => Jump,
        Opcode::JTABLE => Table,

        Opcode::JEQ
        | Opcode::JNE
        | Opcode::JSLT
        | Opcode::JSGT
        | Opcode::JSLE
        | Opcode::JSGE
        | Opcode::JULT
        | Opcode::JUGT
        | Opcode::JULE
        | Opcode::JUGE
        | Opcode::JFEQ
        | Opcode::JFNE
        | Opcode::JFLT
        | Opcode::JFGT
        | Opcode::JFLE
        | Opcode::JFGE => CmpBranch,

        Opcode::CALL | Opcode::TCALL => Call,
        Opcode::CALLR | Opcode::TCALLR => CallR,
        Opcode::FREF => FRef,
        Opcode::SYSCALL => Syscall,

        _ => return Option::None,
    })
}

/// Number of instruction words occupied by instruction `i` of form `form`.
#[inline]
fn width(form: Form, i: Instruction) -> usize {
    match form {
        Form::ABK | Form::AK => 3,
        Form::CmpBranch | Form::AData | Form::Syscall | Form::AbcWord => 2,
        Form::Table => 2 + (inst::bx(i) as usize),
        _ => 1,
    }
}

/// Whether execution can never continue to the instruction after `op`.
#[inline]
fn is_terminator(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::RET
            | Opcode::TCALL
            | Opcode::TCALLR
            | Opcode::JMP
            | Opcode::JTABLE
            | Opcode::HALT
            | Opcode::THROW
            | Opcode::UNREACHABLE
    )
}

impl<'m> Module<'m> {
    /// Verify `raw` and wrap it as an executable module.
    ///
    /// `scratch` must hold at least [`scratch_len`]`(raw.instructions.len())`
    /// words; its contents are overwritten. Runs in time linear in the size
    /// of the module.
    pub fn verify(raw: RawModule<'m>, scratch: &mut [u32]) -> Result<Self, VerifyError> {
        verify_parts(&raw, scratch)?;
        Ok(Self { raw })
    }

    /// [`Module::verify`] with an internally allocated scratch buffer.
    /// Only available with the `alloc` feature.
    #[cfg(feature = "alloc")]
    pub fn verify_alloc(raw: RawModule<'m>) -> Result<Self, VerifyError> {
        let mut scratch = alloc::vec![0u32; scratch_len(raw.instructions.len())];
        Self::verify(raw, &mut scratch)
    }
}

fn verify_parts(raw: &RawModule<'_>, scratch: &mut [u32]) -> Result<(), VerifyError> {
    let code = raw.instructions;
    let need = scratch_len(code.len());
    let have = scratch.len();
    let Some(bits) = scratch.get_mut(..need) else {
        return fail(None, None, VerifyErrorKind::ScratchTooSmall { have, need });
    };
    bits.fill(0);
    let mut starts = Starts(bits);

    if raw.functions.len() > ((FunctionId::MAX as usize) + 1) {
        return fail(None, None, VerifyErrorKind::TooManyFunctions(raw.functions.len()));
    }
    if raw.imports.len() > ((ImportId::MAX as usize) + 1) {
        return fail(None, None, VerifyErrorKind::TooManyImports(raw.imports.len()));
    }
    if raw.syscalls.len() > ((SyscallId::MAX as usize) + 1) {
        return fail(None, None, VerifyErrorKind::TooManySyscalls(raw.syscalls.len()));
    }
    if u32::try_from(raw.data.len()).is_err() {
        return fail(None, None, VerifyErrorKind::DataTooLarge(raw.data.len()));
    }

    verify_relocations(raw)?;

    // Function headers, and the layout of bytecode functions. A bytecode
    // function's extent is known once the next bytecode function's entry pc
    // is seen, so each body is verified one step behind.
    let mut pending: Option<(FunctionId, &Function, usize)> = None;

    for (fid, f) in raw.functions.iter().enumerate() {
        let id = fid as FunctionId;

        let span = f.handlers;
        if (span.start > span.end) || ((span.end as usize) > raw.handlers.len()) {
            return fail(
                Some(id),
                None,
                VerifyErrorKind::HandlerSpan { start: span.start, end: span.end },
            );
        }

        match f.ty {
            FnType::Hxvm { entry_pc } => {
                if (f.narg > f.nreg) || (f.nret > f.nreg) {
                    return fail(Some(id), None, VerifyErrorKind::FrameShape);
                }
                match pending {
                    None if entry_pc != 0 => {
                        return fail(Some(id), Some(entry_pc), VerifyErrorKind::FunctionLayout);
                    }
                    Some((_, _, prev_start)) if entry_pc <= prev_start => {
                        return fail(Some(id), Some(entry_pc), VerifyErrorKind::FunctionLayout);
                    }
                    _ => {}
                }
                if let Some((pid, pf, pstart)) = pending {
                    verify_body(raw, pid, pf, pstart..entry_pc, &mut starts)?;
                }
                pending = Some((id, f, entry_pc));
            }
            FnType::Extern { import } => {
                if (import as usize) >= raw.imports.len() {
                    return fail(Some(id), None, VerifyErrorKind::Import(import));
                }
            }
            FnType::Native { .. } => {}
        }
    }

    match pending {
        Some((pid, pf, pstart)) => verify_body(raw, pid, pf, pstart..code.len(), &mut starts)?,
        None if !code.is_empty() => return fail(None, Some(0), VerifyErrorKind::FunctionLayout),
        None => {}
    }

    for (ei, e) in raw.exports.iter().enumerate() {
        match raw.functions.get(e.func as usize) {
            Some(f) if !matches!(f.ty, FnType::Extern { .. }) => {}
            _ => return fail(None, None, VerifyErrorKind::Export(ei)),
        }
    }

    Ok(())
}

/// Every relocated word lies inside the data, and every target exists. A
/// data target may be the end of the data, as a `DADDR` offset may.
fn verify_relocations(raw: &RawModule<'_>) -> Result<(), VerifyError> {
    let len = raw.data.len();
    for (k, r) in raw.relocations.iter().enumerate() {
        let inside = (r.offset as usize).checked_add(8).is_some_and(|end| end <= len);
        let target = match r.target {
            RelocTarget::Data { offset } => (offset as usize) <= len,
            RelocTarget::Function { function } => (function as usize) < raw.functions.len(),
        };
        if !(inside && target) {
            return fail(None, None, VerifyErrorKind::Relocation(k));
        }
    }
    Ok(())
}

/// Verify one bytecode function whose code occupies `extent`.
fn verify_body(
    raw: &RawModule<'_>,
    id: FunctionId,
    f: &Function,
    extent: Range<usize>,
    starts: &mut Starts<'_>,
) -> Result<(), VerifyError> {
    let code = raw.instructions;
    let Range { start, end } = extent;
    let nreg = f.nreg;
    let fid = Some(id);

    if start >= end {
        return fail(fid, Some(start), VerifyErrorKind::EmptyFunction);
    }

    let reg = |r: Reg, pc: usize| -> Result<(), VerifyError> {
        if r < nreg { Ok(()) } else { fail(fid, Some(pc), VerifyErrorKind::Register { reg: r, nreg }) }
    };

    // Pass 1: decode linearly, check operands, mark instruction starts.
    let mut pc = start;
    let mut last = Opcode::HALT;
    while pc < end {
        let i = code[pc];
        let op = inst::op(i);
        let Some(form) = form_of(op) else {
            return fail(fid, Some(pc), VerifyErrorKind::UnknownOpcode(op.0));
        };
        let w = width(form, i);
        if w > (end - pc) {
            return fail(fid, Some(pc), VerifyErrorKind::Truncated);
        }
        starts.set(pc);

        let (a, b, c) = (inst::a(i), inst::b(i), inst::c(i));
        match form {
            Form::None | Form::Jump => {}
            Form::A | Form::AK | Form::AImm | Form::CondJump | Form::Table => reg(a, pc)?,
            Form::AData => {
                reg(a, pc)?;
                let offset = code[pc + 1];
                if (offset as usize) > raw.data.len() {
                    return fail(fid, Some(pc), VerifyErrorKind::DataOffset(offset));
                }
            }
            Form::AB | Form::ABK => {
                reg(a, pc)?;
                reg(b, pc)?;
            }
            Form::Abc | Form::AbcWord => {
                reg(a, pc)?;
                reg(b, pc)?;
                reg(c, pc)?;
            }
            Form::CmpBranch => {
                reg(b, pc)?;
                reg(c, pc)?;
            }
            Form::Call => {
                let callee = inst::bx(i) as usize;
                let Some(g) = raw.functions.get(callee) else {
                    return fail(fid, Some(pc), VerifyErrorKind::Function(callee));
                };
                // An extern callee's argument count is only known after linking.
                let narg = if matches!(g.ty, FnType::Extern { .. }) { 0 } else { g.narg };
                if ((a as usize) + (narg as usize)) > (nreg as usize) {
                    return fail(fid, Some(pc), VerifyErrorKind::CallWindow { base: a, narg, nreg });
                }
            }
            Form::CallR => {
                if a > nreg {
                    return fail(fid, Some(pc), VerifyErrorKind::CallWindow { base: a, narg: 0, nreg });
                }
                reg(b, pc)?;
            }
            Form::FRef => {
                reg(a, pc)?;
                let callee = inst::bx(i) as usize;
                if callee >= raw.functions.len() {
                    return fail(fid, Some(pc), VerifyErrorKind::Function(callee));
                }
            }
            Form::Syscall => {
                let window = b.max(c);
                if ((a as usize) + (window as usize)) > (nreg as usize) {
                    return fail(
                        fid,
                        Some(pc),
                        VerifyErrorKind::CallWindow { base: a, narg: window, nreg },
                    );
                }
                let index = code[pc + 1];
                let Some(entry) = raw.syscalls.get(index as usize) else {
                    return fail(fid, Some(pc), VerifyErrorKind::Syscall(index));
                };
                if (entry.narg != b) || (entry.nret != c) {
                    return fail(fid, Some(pc), VerifyErrorKind::SyscallCounts(index));
                }
            }
        }

        last = op;
        pc += w;
    }

    if !is_terminator(last) {
        return fail(fid, Some(end - 1), VerifyErrorKind::FallThrough);
    }

    // Pass 2: every control-flow target is an instruction start in this function.
    let target = |t: usize, pc: usize| -> Result<(), VerifyError> {
        if (t >= start) && (t < end) && starts.get(t) {
            Ok(())
        } else {
            fail(fid, Some(pc), VerifyErrorKind::Target(t))
        }
    };

    let mut pc = start;
    while pc < end {
        let i = code[pc];
        let Some(form) = form_of(inst::op(i)) else {
            return fail(fid, Some(pc), VerifyErrorKind::UnknownOpcode(inst::op(i).0));
        };
        match form {
            Form::Jump => target(inst::ax(i) as usize, pc)?,
            Form::CondJump => target(inst::bx(i) as usize, pc)?,
            Form::CmpBranch => target(code[pc + 1] as usize, pc)?,
            Form::Table => {
                let count = inst::bx(i) as usize;
                for k in 0..=count {
                    target(code[pc + 1 + k] as usize, pc)?;
                }
            }
            _ => {}
        }
        pc += width(form, i);
    }

    // Handlers: pc range inside the function, entry at an instruction start,
    // catch register inside the frame.
    let span = (f.handlers.start as usize)..(f.handlers.end as usize);
    for (k, h) in raw.handlers[span.clone()].iter().enumerate() {
        let ok = (h.start_pc >= start)
            && (h.start_pc <= h.end_pc)
            && (h.end_pc <= end)
            && (h.entry_pc >= start)
            && (h.entry_pc < end)
            && starts.get(h.entry_pc)
            && (h.catch_reg < nreg);
        if !ok {
            return fail(fid, Some(h.entry_pc), VerifyErrorKind::Handler(span.start + k));
        }
    }

    Ok(())
}
