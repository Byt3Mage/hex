#![no_std]

use core::slice::SliceIndex;

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
#[cfg(feature = "alloc")]
mod disassemble;
#[cfg(feature = "alloc")]
pub use disassemble::disassemble;

mod error;
mod host;
mod instruction;
mod native;
mod program;
mod storage;
mod value;

pub use error::*;
pub use host::{Flow, Host, HostCtx, Syscode};
pub use instruction::*;
pub use native::{NativeCtx, NativeFn, NativeOutcome};
pub use program::*;
pub use storage::{Slab, max_frames};
pub use value::{AsWord, word};

#[derive(Debug, Clone, Copy)]
#[repr(u8)]
pub enum RunOutcome {
    /// HALT or top-level RET. Returns are in registers.
    Completed,
    /// A syscall suspended execution. Resumable: call run() again.
    Suspended,
    /// The program faulted. The language decides what to do next.
    Trapped(Trap),
}

#[derive(Debug, Clone, Copy)]
pub struct Frame {
    pub pc: usize,
    pub base: usize,
    pub id: FunctionId,
}

impl Default for Frame {
    fn default() -> Self {
        Self {
            pc: usize::MAX,
            base: usize::MAX,
            id: FunctionId::MAX,
        }
    }
}

/// A register-based VM over caller-provided storage.
///
/// `R` is the register file and `F` is the call-frame stack. Both are
/// fixed-capacity slabs (`Vec`, `[T; N]`, `&mut [T]`, ...); the VM never
/// grows them, it bounds-checks and raises [`Fault::StackOverflow`].
/// `registers.len()` is the maximum stack size.
#[derive(Debug, Clone, Default)]
pub struct VM<R: Slab<word>, F: Slab<Frame>> {
    registers: R,
    frames: F,
    frame_top: usize,
    curr_frame: Frame,
}

/// Owned, heap-backed VM. Only available with the `alloc` feature.
#[cfg(feature = "alloc")]
pub type HeapVM = VM<Vec<word>, Vec<Frame>>;

#[cfg(feature = "alloc")]
impl HeapVM {
    /// One-line setup: pick a register budget; frames are sized automatically.
    pub fn new(reg_cap: usize) -> Self {
        Self::from_parts(
            alloc::vec![0 as word; reg_cap],
            alloc::vec![Frame::default(); max_frames(reg_cap)],
        )
    }

    pub fn from_entry(module: &Module, function: FunctionId, args: &[word], reg_cap: usize) -> Result<Self, Error> {
        let mut vm = Self::new(reg_cap);
        vm.set_entry(module, function, args)?;
        Ok(vm)
    }
}

impl<R: Slab<word>, F: Slab<Frame>> VM<R, F> {
    pub fn from_parts(registers: R, frames: F) -> Self {
        Self {
            registers,
            frames,
            frame_top: 0,
            curr_frame: Frame::default(),
        }
    }

    pub fn set_entry(&mut self, module: &Module, function: FunctionId, args: &[word]) -> Result<(), Error> {
        let func = module.function(function);
        let argc = args.len();

        if argc != func.narg as usize {
            return Err(Error::ArgcMismatch { exp: func.narg, got: argc as Reg });
        }

        let regs = self.registers.slots_mut();
        regs.fill(0);
        regs[..args.len()].copy_from_slice(args);

        self.frame_top = 0;
        self.curr_frame = Frame { pc: func.ty.entry_pc()?, base: 0, id: function };
        Ok(())
    }

    #[inline(always)]
    pub fn reset(&mut self) {
        self.frame_top = 0;
        self.curr_frame = Frame::default();
    }

    #[inline]
    pub fn pc(&self) -> usize {
        self.curr_frame.pc
    }

    #[inline]
    pub fn base(&self) -> usize {
        self.curr_frame.base
    }

    #[inline(always)]
    pub fn current_frame(&self) -> Frame {
        self.curr_frame
    }

    #[inline(always)]
    pub fn registers<I: SliceIndex<[word]>>(&self, idx: I) -> &I::Output {
        &self.registers.slots()[idx]
    }

    #[inline(always)]
    pub fn registers_mut<I: SliceIndex<[word]>>(&mut self, idx: I) -> &mut I::Output {
        &mut self.registers.slots_mut()[idx]
    }

    pub fn runner(&mut self) -> Runner<'_> {
        Runner {
            registers: self.registers.slots_mut(),
            frames: self.frames.slots_mut(),
            frame_top: &mut self.frame_top,
            curr_frame: &mut self.curr_frame,
        }
    }
}

pub struct Runner<'a> {
    registers: &'a mut [word],
    frames: &'a mut [Frame],
    frame_top: &'a mut usize,
    curr_frame: &'a mut Frame,
}

impl Runner<'_> {
    #[inline(always)]
    fn get_reg<T: AsWord>(&self, reg: Reg) -> T {
        T::from_word(self.registers.slots()[self.curr_frame.base + reg as usize])
    }

    #[inline(always)]
    fn set_reg<T: AsWord>(&mut self, reg: Reg, v: T) {
        self.registers.slots_mut()[self.curr_frame.base + reg as usize] = T::into_word(v);
    }

    #[inline(always)]
    fn two_reg<T: AsWord>(&self, reg_a: Reg, reg_b: Reg) -> (T, T) {
        (self.get_reg(reg_a), self.get_reg(reg_b))
    }
}

#[inline(always)]
pub fn run<H: Host>(mut vm: Runner, module: &Module, host: &mut H, memory: &mut [u8]) -> Result<RunOutcome, Error> {
    let instructions = module.instructions;

    while vm.curr_frame.pc < instructions.len() {
        let i = instructions[vm.curr_frame.pc];
        vm.curr_frame.pc += 1;

        // Compare and branch: jump to the next instruction if condition is false.
        macro_rules! cmp_branch {
            ($cond:expr) => {{
                vm.curr_frame.pc = if $cond { instructions[vm.curr_frame.pc] as usize } else { vm.curr_frame.pc + 1 };
            }};
        }

        // Load and decode a constant from the instruction stream.
        macro_rules! load_const {
            ($ty: ty) => {{
                let lo = instructions[vm.curr_frame.pc] as u64;
                let hi = instructions[vm.curr_frame.pc + 1] as u64;
                vm.curr_frame.pc += 2;
                <$ty as AsWord>::from_word((hi << 32) | lo)
            }};
        }

        // Raise a fault: unwind to a handler, or exit run if uncaught.
        macro_rules! trap {
            ($fault:expr) => {{ trap!(fault_to_value($fault), $fault) }};
            ($thrown:expr, $uncaught:expr) => {{
                let mut check_pc = vm.curr_frame.pc - 1;
                loop {
                    if let Some(h) = module.handler_for(vm.curr_frame.id, check_pc) {
                        vm.set_reg(h.catch_reg, $thrown);
                        vm.curr_frame.pc = h.entry_pc;
                        break; // Resume dispatch at handler
                    }
                    // pop frames until we find a handler or the stack is empty
                    pop_frame!(RunOutcome::Trapped($uncaught));
                    check_pc = vm.curr_frame.pc - 1;
                }
            }};
        }

        // Push a return frame, trapping on frame-stack overflow.
        macro_rules! push_frame {
            ($frame:expr) => {{
                if *vm.frame_top >= vm.frames.len() {
                    trap!(Trap::StackOverflow);
                }
                vm.frames.slots_mut()[*vm.frame_top] = *vm.curr_frame;
                *vm.frame_top += 1;
                *vm.curr_frame = $frame;
            }};
        }

        // Pop a return frame; if the stack is empty return an outcome.
        macro_rules! pop_frame {
            ($outcome:expr) => {{
                if *vm.frame_top == 0 {
                    return Ok($outcome);
                }
                *vm.frame_top -= 1;
                *vm.curr_frame = vm.frames.slots()[*vm.frame_top];
            }};
        }

        // Call a function: push a frame and set pc/func/base accordingly.
        macro_rules! call {
            ($id:expr) => {{
                let id = $id;
                let func = module.function(id);
                let base = vm.curr_frame.base + inst::a(i) as usize;

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let last = base + func.nreg as usize;
                        if last > vm.registers.len() {
                            trap!(Trap::StackOverflow);
                        }
                        push_frame!(Frame { pc: entry_pc, base, id });
                    }
                    FnType::Host { syscode } => {
                        let ctx = HostCtx::new(vm.registers.slots_mut(), base, func.narg, func.nret);
                        match host.syscall(syscode, ctx)? {
                            Flow::Continue => {}
                            Flow::Suspend => return Ok(RunOutcome::Suspended),
                            Flow::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Native { ptr } => {
                        let max = func.narg.max(func.nret) as usize;
                        let window = &mut vm.registers.slots_mut()[base..base + max];
                        match ptr(NativeCtx { window, memory }) {
                            NativeOutcome::Continue => {}
                            NativeOutcome::Trap(f) => trap!(f),
                        }
                    }
                }
            }};
            ($id:expr, tail) => {{
                let id = $id;
                let func = module.function(id);
                let base = vm.curr_frame.base;
                let src = base + inst::a(i) as usize;
                let regs = vm.registers.slots_mut();
                regs.copy_within(src..src + func.narg as usize, base);

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let last = base + func.nreg as usize;
                        if last > regs.len() {
                            trap!(Trap::StackOverflow);
                        }
                        vm.curr_frame.pc = entry_pc;
                        vm.curr_frame.id = id;
                    }
                    FnType::Host { syscode } => {
                        let ctx = HostCtx::new(regs, base, func.narg, func.nret);
                        match host.syscall(syscode, ctx)? {
                            Flow::Continue => pop_frame!(RunOutcome::Completed),
                            Flow::Suspend => return Ok(RunOutcome::Suspended),
                            Flow::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Native { ptr } => {
                        let max = func.narg.max(func.nret) as usize;
                        let window = &mut vm.registers.slots_mut()[base..base + max];
                        match ptr(NativeCtx { window, memory }) {
                            NativeOutcome::Continue => pop_frame!(RunOutcome::Completed),
                            NativeOutcome::Trap(f) => trap!(f),
                        }
                    }
                }
            }};
        }

        match inst::op(i) {
            // Moves
            Opcode::COPY => vm.set_reg(inst::a(i), vm.get_reg::<word>(inst::b(i))),
            Opcode::LOADI => vm.set_reg(inst::a(i), inst::bx_imm(i)),
            Opcode::LOADW => {
                let k = load_const!(word);
                vm.set_reg(inst::a(i), k);
            }

            // Unary operations
            Opcode::INOT => vm.set_reg(inst::a(i), !vm.get_reg::<u64>(inst::b(i))),
            Opcode::BNOT => vm.set_reg(inst::a(i), !vm.get_reg::<bool>(inst::b(i))),
            Opcode::INEG => vm.set_reg(inst::a(i), -vm.get_reg::<i64>(inst::b(i))),
            Opcode::FNEG => vm.set_reg(inst::a(i), -vm.get_reg::<f64>(inst::b(i))),

            // Signed/unsigned integer arithmetic
            Opcode::ADD => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_add(b));
            }
            Opcode::SUB => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_sub(b));
            }
            Opcode::MUL => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_mul(b));
            }
            Opcode::ADDI => {
                let a = vm.get_reg::<u64>(inst::b(i));
                vm.set_reg(inst::a(i), a.wrapping_add(inst::imm8(i) as u64));
            }
            Opcode::SUBI => {
                let a = vm.get_reg::<u64>(inst::b(i));
                vm.set_reg(inst::a(i), a.wrapping_sub(inst::imm8(i) as u64));
            }
            Opcode::MULI => {
                let a = vm.get_reg::<u64>(inst::b(i));
                vm.set_reg(inst::a(i), a.wrapping_mul(inst::imm8(i) as u64));
            }

            Opcode::ADDK => {
                let a = vm.get_reg::<u64>(inst::b(i));
                let b = load_const!(u64);
                vm.set_reg(inst::a(i), a.wrapping_add(b));
            }
            Opcode::SUBK => {
                let a = vm.get_reg::<u64>(inst::b(i));
                let b = load_const!(u64);
                vm.set_reg(inst::a(i), a.wrapping_sub(b));
            }
            Opcode::MULK => {
                let a = vm.get_reg::<u64>(inst::b(i));
                let b = load_const!(u64);
                vm.set_reg(inst::a(i), a.wrapping_mul(b));
            }

            Opcode::FADDK => {
                let a = vm.get_reg::<f64>(inst::b(i));
                let b = load_const!(f64);
                vm.set_reg(inst::a(i), a + b);
            }
            Opcode::FSUBK => {
                let a = vm.get_reg::<f64>(inst::b(i));
                let b = load_const!(f64);
                vm.set_reg(inst::a(i), a - b);
            }
            Opcode::FMULK => {
                let a = vm.get_reg::<f64>(inst::b(i));
                let b = load_const!(f64);
                vm.set_reg(inst::a(i), a * b);
            }
            Opcode::FDIVK => {
                let a = vm.get_reg::<f64>(inst::b(i));
                let b = load_const!(f64);
                vm.set_reg(inst::a(i), a / b);
            }

            // Signed/unsigned integer division
            Opcode::SDIV => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                match a.checked_div(b) {
                    Some(v) => vm.set_reg(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }
            Opcode::SREM => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                match a.checked_rem(b) {
                    Some(v) => vm.set_reg(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }
            Opcode::UDIV => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                match a.checked_div(b) {
                    Some(v) => vm.set_reg(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }
            Opcode::UREM => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                match a.checked_rem(b) {
                    Some(v) => vm.set_reg(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }

            // Floating point arithmetic
            Opcode::FADD => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a + b);
            }
            Opcode::FSUB => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a - b);
            }
            Opcode::FMUL => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a * b);
            }
            Opcode::FDIV => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a / b);
            }
            Opcode::FREM => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a % b);
            }

            Opcode::EQ => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a == b);
            }
            Opcode::NE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a != b);
            }

            Opcode::SGT => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a > b);
            }
            Opcode::SLT => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a < b);
            }
            Opcode::SGE => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a >= b);
            }
            Opcode::SLE => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a <= b);
            }

            Opcode::UGT => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a > b);
            }
            Opcode::ULT => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a < b);
            }
            Opcode::UGE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a >= b);
            }
            Opcode::ULE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a <= b);
            }

            Opcode::FEQ => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a == b);
            }
            Opcode::FNE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a != b);
            }
            Opcode::FGT => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a > b);
            }
            Opcode::FLT => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a < b);
            }
            Opcode::FGE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a >= b);
            }
            Opcode::FLE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a <= b);
            }

            // Jumps
            Opcode::JMP => {
                vm.curr_frame.pc = inst::ax(i) as usize;
            }
            Opcode::JMP_T => {
                if vm.get_reg::<bool>(inst::a(i)) {
                    vm.curr_frame.pc = inst::bx(i) as usize;
                }
            }
            Opcode::JMP_F => {
                if !vm.get_reg::<bool>(inst::a(i)) {
                    vm.curr_frame.pc = inst::bx(i) as usize;
                }
            }
            Opcode::JEQ => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a == b);
            }
            Opcode::JNE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a != b);
            }
            Opcode::JSLT => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                cmp_branch!(a < b);
            }
            Opcode::JSGT => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                cmp_branch!(a > b);
            }
            Opcode::JSLE => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                cmp_branch!(a <= b);
            }
            Opcode::JSGE => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                cmp_branch!(a >= b);
            }
            Opcode::JULT => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a < b);
            }
            Opcode::JUGT => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a > b);
            }
            Opcode::JULE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a <= b);
            }
            Opcode::JUGE => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                cmp_branch!(a >= b);
            }
            Opcode::JFEQ => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a == b);
            }
            Opcode::JFNE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a != b);
            }
            Opcode::JFLT => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a < b);
            }
            Opcode::JFGT => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a > b);
            }
            Opcode::JFLE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a <= b);
            }
            Opcode::JFGE => {
                let (a, b) = vm.two_reg::<f64>(inst::b(i), inst::c(i));
                cmp_branch!(a >= b);
            }

            // Memory ops
            Opcode::LOAD => {
                let (ptr, off) = vm.two_reg::<word>(inst::b(i), inst::c(i));
                let start = (ptr + off) as usize;
                match memory.get(start..start + size_of::<word>()) {
                    Some(slice) => {
                        let mut b = [0u8; 8];
                        b.copy_from_slice(slice);
                        vm.set_reg(inst::a(i), word::from_le_bytes(b));
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }
            Opcode::STORE => {
                let (ptr, off) = vm.two_reg::<word>(inst::b(i), inst::c(i));
                let start = (ptr + off) as usize;
                match memory.get_mut(start..start + size_of::<word>()) {
                    Some(slice) => {
                        let val = vm.get_reg(inst::a(i));
                        let bytes = word::to_le_bytes(val);
                        slice.copy_from_slice(&bytes);
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }

            // Calls
            Opcode::CALL => call!(inst::bx(i) as FunctionId),
            Opcode::TCALL => call!(inst::bx(i) as FunctionId, tail),
            Opcode::CALLR => call!(vm.get_reg::<FunctionId>(inst::b(i))),
            Opcode::TCALLR => call!(vm.get_reg::<FunctionId>(inst::b(i)), tail),

            // Terminators
            Opcode::RET => pop_frame!(RunOutcome::Completed),
            Opcode::THROW => trap!(vm.get_reg::<word>(inst::a(i)), Trap::UncaughtThrow),
            Opcode::HALT => return Ok(RunOutcome::Completed),

            op => return Err(Error::UnknownOp(op)),
        }
    }
    Err(Error::PcOOB)
}

#[inline]
fn fault_to_value(f: Trap) -> word {
    match f {
        Trap::UncaughtThrow => 0,
        Trap::DivisionByZero => 1,
        Trap::MemoryOOB => 2,
        Trap::StackOverflow => 3,
        Trap::Abort(c) => 0x100 | c as u64,
    }
    .into_word()
}
