#![no_std]

use core::{ops::Range, slice::SliceIndex};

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
mod verify;

pub use error::*;
pub use host::{Flow, Host, HostCtx, Syscode};
pub use instruction::*;
pub use native::{NativeCtx, NativeFn, NativeOutcome};
pub use program::*;
pub use storage::{Slab, max_frames};
pub use value::{AsWord, word};
pub use verify::{VerifyError, VerifyErrorKind, scratch_len};

/// Budget value that will not run out in practice.
pub const UNLIMITED_BUDGET: u64 = u64::MAX;

/// Number of registers addressable by one frame (every value of [`Reg`]).
/// A frame's base is never closer than this to the end of the register file,
/// so any register operand of the frame is in bounds.
pub const REG_WINDOW: usize = (Reg::MAX as usize) + 1;

#[derive(Debug, Clone, Copy)]
#[repr(u8)]
pub enum RunOutcome {
    /// HALT or top-level RET. Returns are in registers.
    Completed,
    /// A syscall suspended execution. Resumable: call run() again.
    Suspended,
    /// The execution budget reached zero at a backward jump or call.
    /// The pc still points at that instruction. Resumable: add budget
    /// with `set_budget` and call run() again.
    OutOfBudget,
    /// The program faulted. The language decides what to do next.
    Trapped(Trap),
}

/// One activation record. `module` and `id` identify the executing function;
/// the module of the current frame is the module whose code is running.
#[derive(Debug, Clone, Copy)]
pub struct Frame {
    pub pc: usize,
    pub base: usize,
    pub id: FunctionId,
    pub module: ModuleId,
}

impl Default for Frame {
    fn default() -> Self {
        Self {
            pc: usize::MAX,
            base: usize::MAX,
            id: FunctionId::MAX,
            module: ModuleId::MAX,
        }
    }
}

/// A register-based VM over caller-provided storage.
///
/// `R` is the register file and `F` is the call-frame stack. Both are
/// fixed-capacity slabs (`Vec`, `[T; N]`, `&mut [T]`, ...); the VM never
/// grows them, it bounds-checks and raises [`Trap::StackOverflow`].
/// The register file must hold at least [`REG_WINDOW`] registers, and no
/// frame starts within the last `REG_WINDOW - 1` registers.
///
/// The VM stores module ids, never module references, so it does not borrow
/// the [`ModuleSet`] between calls to [`run`].
///
/// `budget` is decremented once per backward jump and once per call.
/// When it reaches zero, `run` returns [`RunOutcome::OutOfBudget`].
#[derive(Debug, Clone)]
pub struct VM<R: Slab<word>, F: Slab<Frame>> {
    registers: R,
    frames: F,
    frame_top: usize,
    curr_frame: Frame,
    budget: u64,
    /// Set when a tail call to a host function suspended. The current frame
    /// has then logically returned; the next `run` pops it before executing.
    pending_return: bool,
}

impl<R: Slab<word> + Default, F: Slab<Frame> + Default> Default for VM<R, F> {
    fn default() -> Self {
        Self::from_parts(R::default(), F::default())
    }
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

    pub fn from_entry(
        set: ModuleSet<'_>,
        module: ModuleId,
        function: FunctionId,
        args: &[word],
        reg_cap: usize,
    ) -> Result<Self, Error> {
        let mut vm = Self::new(reg_cap);
        vm.set_entry(set, module, function, args)?;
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
            budget: UNLIMITED_BUDGET,
            pending_return: false,
        }
    }

    /// Prepare to execute `function` of `module`. An imported function is
    /// resolved to its target, which must be a bytecode function.
    pub fn set_entry(
        &mut self,
        set: ModuleSet<'_>,
        module: ModuleId,
        function: FunctionId,
        args: &[word],
    ) -> Result<(), Error> {
        let (module, function, func) = set.resolve(module, function)?;

        let have = self.registers.len();
        if have < REG_WINDOW {
            return Err(Error::RegisterFileTooSmall { have, min: REG_WINDOW });
        }

        let argc = args.len();
        if argc != (func.narg as usize) {
            return Err(Error::ArgcMismatch { exp: func.narg, got: argc as Reg });
        }

        let entry_pc = func.ty.entry_pc()?;

        let regs = self.registers.slots_mut();
        regs.fill(0);
        regs[..argc].copy_from_slice(args);

        self.frame_top = 0;
        self.pending_return = false;
        self.curr_frame = Frame { pc: entry_pc, base: 0, id: function, module };
        Ok(())
    }

    #[inline(always)]
    pub fn reset(&mut self) {
        self.frame_top = 0;
        self.pending_return = false;
        self.curr_frame = Frame::default();
    }

    /// Set the remaining execution budget.
    #[inline(always)]
    pub fn set_budget(&mut self, budget: u64) {
        self.budget = budget;
    }

    /// Remaining execution budget.
    #[inline(always)]
    pub fn budget(&self) -> u64 {
        self.budget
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
            budget: &mut self.budget,
            pending_return: &mut self.pending_return,
        }
    }
}

pub struct Runner<'a> {
    registers: &'a mut [word],
    frames: &'a mut [Frame],
    frame_top: &'a mut usize,
    curr_frame: &'a mut Frame,
    budget: &'a mut u64,
    pending_return: &'a mut bool,
}

impl Runner<'_> {
    /// Register `reg` of the current frame.
    ///
    /// Only called from [`run`], which keeps
    /// `curr_frame.base <= registers.len() - REG_WINDOW` for as long as it executes.
    #[inline(always)]
    fn get_reg<T: AsWord>(&self, reg: Reg) -> T {
        let idx = self.curr_frame.base + (reg as usize);
        debug_assert!(idx < self.registers.len());
        // SAFETY: `base + REG_WINDOW <= registers.len()` (see above) and
        // `reg < REG_WINDOW`, so `idx < registers.len()`.
        T::from_word(unsafe { *self.registers.get_unchecked(idx) })
    }

    /// Write register `reg` of the current frame. Same precondition as [`Self::get_reg`].
    #[inline(always)]
    fn set_reg<T: AsWord>(&mut self, reg: Reg, v: T) {
        let idx = self.curr_frame.base + (reg as usize);
        debug_assert!(idx < self.registers.len());
        // SAFETY: as in `get_reg`.
        unsafe { *self.registers.get_unchecked_mut(idx) = T::into_word(v) };
    }

    #[inline(always)]
    fn two_reg<T: AsWord>(&self, reg_a: Reg, reg_b: Reg) -> (T, T) {
        (self.get_reg(reg_a), self.get_reg(reg_b))
    }
}

/// Byte range `[ptr + off, ptr + off + len)`, or `None` if any step overflows
/// or the address does not fit in `usize`.
#[inline(always)]
fn mem_range(ptr: word, off: word, len: usize) -> Option<Range<usize>> {
    let start = usize::try_from(ptr.checked_add(off)?).ok()?;
    let end = start.checked_add(len)?;
    Some(start..end)
}

/// Execute from the VM's current frame until completion, suspension, budget
/// exhaustion or an uncaught trap. `set` must be the set the VM was entered
/// with, or one that every module id held by the VM's frames refers to
/// the same module.
#[inline(always)]
pub fn run<H: Host>(mut vm: Runner, set: ModuleSet<'_>, host: &mut H, memory: &mut [u8]) -> Result<RunOutcome, Error> {
    // Highest frame base for which every register operand is in bounds.
    let Some(limit) = vm.registers.len().checked_sub(REG_WINDOW) else {
        return Err(Error::RegisterFileTooSmall { have: vm.registers.len(), min: REG_WINDOW });
    };

    // A tail call to a host function suspended last time: complete its return.
    if core::mem::take(vm.pending_return) {
        if *vm.frame_top == 0 {
            return Ok(RunOutcome::Completed);
        }
        *vm.frame_top -= 1;
        *vm.curr_frame = vm.frames[*vm.frame_top];
    }

    // Establishes the register-access invariant for the current frame.
    if vm.curr_frame.base > limit {
        return Err(Error::InvalidFrame);
    }

    // The module owning the current frame, and its instruction stream.
    // Reloaded only when control crosses into a different module.
    let mut module = set.module(vm.curr_frame.module)?;
    let mut instructions: &[Instruction] = module.instructions;

    while vm.curr_frame.pc < instructions.len() {
        // pc of the instruction being executed.
        let here = vm.curr_frame.pc;
        let i = instructions[here];
        vm.curr_frame.pc += 1;

        // Reload `module` and `instructions` from the current frame's module.
        macro_rules! sync_module {
            () => {{
                module = set.module(vm.curr_frame.module)?;
                instructions = module.instructions;
            }};
        }

        // Spend one unit of budget. On exhaustion, rewind pc to this
        // instruction so it re-executes when run() is called again.
        // Must run before the instruction has any effect.
        macro_rules! charge {
            () => {{
                if *vm.budget == 0 {
                    vm.curr_frame.pc = here;
                    return Ok(RunOutcome::OutOfBudget);
                }
                *vm.budget -= 1;
            }};
        }

        // Jump to an absolute pc, charging budget if the jump is backward.
        macro_rules! jump {
            ($target:expr) => {{
                let target: usize = $target;
                if target <= here {
                    charge!();
                }
                vm.curr_frame.pc = target;
            }};
        }

        // Compare and branch: the target is the word after the instruction.
        // Fall through past that word if the condition is false.
        macro_rules! cmp_branch {
            ($cond:expr) => {{
                if $cond {
                    jump!(instructions[vm.curr_frame.pc] as usize);
                } else {
                    vm.curr_frame.pc += 1;
                }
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
        // Diverges: always continues the dispatch loop at the handler or
        // returns, so the rest of the faulting instruction never executes.
        macro_rules! trap {
            ($fault:expr) => {{
                let fault: Trap = $fault;
                trap!(fault_to_value(fault), fault)
            }};
            ($thrown:expr, $uncaught:expr) => {{
                // Evaluated once, in the faulting frame, before any frame is popped.
                let thrown: word = $thrown;
                let uncaught: Trap = $uncaught;
                let mut check_pc = here;
                loop {
                    if let Some(h) = module.handler_for(vm.curr_frame.id, check_pc) {
                        vm.set_reg(h.catch_reg, thrown);
                        vm.curr_frame.pc = h.entry_pc;
                        break;
                    }
                    // Pop frames until a handler is found or the stack is empty.
                    // pop_frame! keeps `module` in sync with the restored frame.
                    pop_frame!(RunOutcome::Trapped(uncaught));
                    check_pc = vm.curr_frame.pc - 1;
                }
                continue;
            }};
        }

        // Load a `$ty` from `[R[b] + c]`, widen it through `$ext` (i64 for
        // sign-extension, u64 for zero-extension) and write it to R[a].
        macro_rules! mem_load {
            ($ty:ty, $ext:ty) => {{
                let ptr = vm.get_reg::<word>(inst::b(i));
                let off = inst::c(i) as word;
                match mem_range(ptr, off, size_of::<$ty>()).and_then(|r| memory.get(r)) {
                    Some(slice) => {
                        let mut bytes = [0u8; size_of::<$ty>()];
                        bytes.copy_from_slice(slice);
                        vm.set_reg(inst::a(i), (<$ty>::from_le_bytes(bytes) as $ext) as word);
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }};
        }

        // Truncate R[a] to `$ty` and store it to `[R[b] + c]`.
        macro_rules! mem_store {
            ($ty:ty) => {{
                let ptr = vm.get_reg::<word>(inst::b(i));
                let off = inst::c(i) as word;
                match mem_range(ptr, off, size_of::<$ty>()).and_then(|r| memory.get_mut(r)) {
                    Some(slice) => {
                        let val = vm.get_reg::<word>(inst::a(i)) as $ty;
                        slice.copy_from_slice(&<$ty>::to_le_bytes(val));
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }};
        }

        // Push a return frame, trapping on frame-stack overflow. The new
        // frame's base must already have been checked against `limit`.
        macro_rules! push_frame {
            ($frame:expr) => {{
                if *vm.frame_top >= vm.frames.len() {
                    trap!(Trap::StackOverflow);
                }
                vm.frames[*vm.frame_top] = *vm.curr_frame;
                *vm.frame_top += 1;
                *vm.curr_frame = $frame;
            }};
        }

        // Pop a return frame; if the stack is empty return an outcome.
        // Re-checks the restored base, since frame storage comes from a
        // caller-provided slab. Reloads the module when the restored frame
        // belongs to a different one.
        macro_rules! pop_frame {
            ($outcome:expr) => {{
                if *vm.frame_top == 0 {
                    return Ok($outcome);
                }
                let from = vm.curr_frame.module;
                *vm.frame_top -= 1;
                *vm.curr_frame = vm.frames[*vm.frame_top];
                if vm.curr_frame.base > limit {
                    return Err(Error::InvalidFrame);
                }
                if vm.curr_frame.module != from {
                    sync_module!();
                }
            }};
        }

        // Resolve function `$id` of module `$mid` to the function that executes,
        // following an import if needed. Yields (module, function id, &Function).
        // Functions of the current module are looked up through the cached `module`.
        macro_rules! resolve {
            ($mid:expr, $id:expr) => {{
                let mid: ModuleId = $mid;
                let id: FunctionId = $id;
                if mid == vm.curr_frame.module {
                    match module.functions.get(id as usize) {
                        Some(f) => match f.ty {
                            FnType::Extern { import } => set.resolve_import(mid, import)?,
                            _ => (mid, id, f),
                        },
                        None => return Err(Error::InvalidFunction { module: mid, function: id }),
                    }
                } else {
                    set.resolve(mid, id)?
                }
            }};
        }

        // Call function `$id` of module `$mid`: charge budget, resolve imports,
        // then push a frame (bytecode) or invoke the host/native function.
        // The callee's base is checked against `limit`, which bounds both a
        // bytecode callee's registers and a host/native argument window.
        macro_rules! call {
            ($mid:expr, $id:expr) => {{
                charge!();
                let (callee_mod, callee_id, func) = resolve!($mid, $id);
                let base = vm.curr_frame.base + (inst::a(i) as usize);
                if base > limit {
                    trap!(Trap::StackOverflow);
                }

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let from = vm.curr_frame.module;
                        push_frame!(Frame {
                            pc: entry_pc,
                            base,
                            id: callee_id,
                            module: callee_mod
                        });
                        if callee_mod != from {
                            sync_module!();
                        }
                    }
                    FnType::Host { syscode } => {
                        let ctx = HostCtx::new(vm.registers, base, func.narg, func.nret);
                        match host.syscall(syscode, ctx)? {
                            Flow::Continue => {}
                            Flow::Suspend => return Ok(RunOutcome::Suspended),
                            Flow::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Native { ptr } => {
                        let window = &mut vm.registers[base..(base + func.narg.max(func.nret) as usize)];
                        match ptr(NativeCtx { window, memory }) {
                            NativeOutcome::Continue => {}
                            NativeOutcome::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Extern { .. } => {
                        return Err(Error::ExternTarget { module: callee_mod, function: callee_id });
                    }
                }
            }};
            ($mid:expr, $id:expr, tail) => {{
                charge!();
                let (callee_mod, callee_id, func) = resolve!($mid, $id);
                // The callee reuses the current frame's base, which already
                // satisfies the register-access invariant.
                let base = vm.curr_frame.base;
                let src = base + (inst::a(i) as usize);
                let narg = func.narg as usize;
                if (src + narg) > vm.registers.len() {
                    trap!(Trap::StackOverflow);
                }
                vm.registers.copy_within(src..(src + narg), base);

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let from = vm.curr_frame.module;
                        vm.curr_frame.pc = entry_pc;
                        vm.curr_frame.id = callee_id;
                        vm.curr_frame.module = callee_mod;
                        if callee_mod != from {
                            sync_module!();
                        }
                    }
                    FnType::Host { syscode } => {
                        let ctx = HostCtx::new(vm.registers, base, func.narg, func.nret);
                        match host.syscall(syscode, ctx)? {
                            Flow::Continue => pop_frame!(RunOutcome::Completed),
                            Flow::Suspend => {
                                // The tail call replaced this frame, so resuming
                                // must return from it rather than continue in it.
                                *vm.pending_return = true;
                                return Ok(RunOutcome::Suspended);
                            }
                            Flow::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Native { ptr } => {
                        let window = &mut vm.registers[base..(base + func.narg.max(func.nret) as usize)];
                        match ptr(NativeCtx { window, memory }) {
                            NativeOutcome::Continue => pop_frame!(RunOutcome::Completed),
                            NativeOutcome::Trap(f) => trap!(f),
                        }
                    }
                    FnType::Extern { .. } => {
                        return Err(Error::ExternTarget { module: callee_mod, function: callee_id });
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
            Opcode::INEG => vm.set_reg(inst::a(i), vm.get_reg::<i64>(inst::b(i)).wrapping_neg()),
            Opcode::FNEG => vm.set_reg(inst::a(i), -vm.get_reg::<f64>(inst::b(i))),

            // Conversions. Float -> int uses Rust `as`: saturating, NaN -> 0.
            Opcode::ITOF => vm.set_reg(inst::a(i), vm.get_reg::<i64>(inst::b(i)) as f64),
            Opcode::UTOF => vm.set_reg(inst::a(i), vm.get_reg::<u64>(inst::b(i)) as f64),
            Opcode::FTOI => vm.set_reg(inst::a(i), vm.get_reg::<f64>(inst::b(i)) as i64),
            Opcode::FTOU => vm.set_reg(inst::a(i), vm.get_reg::<f64>(inst::b(i)) as u64),
            Opcode::F32TOF64 => vm.set_reg(inst::a(i), f32::from_bits(vm.get_reg::<u32>(inst::b(i))) as f64),
            Opcode::F64TOF32 => vm.set_reg(inst::a(i), (vm.get_reg::<f64>(inst::b(i)) as f32).to_bits()),
            Opcode::SEXT8 => vm.set_reg(inst::a(i), (vm.get_reg::<u64>(inst::b(i)) as i8) as i64),
            Opcode::SEXT16 => vm.set_reg(inst::a(i), (vm.get_reg::<u64>(inst::b(i)) as i16) as i64),
            Opcode::SEXT32 => vm.set_reg(inst::a(i), (vm.get_reg::<u64>(inst::b(i)) as i32) as i64),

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

            // Signed integer division: only a zero divisor traps.
            // i64::MIN / -1 wraps to i64::MIN and i64::MIN % -1 is 0.
            Opcode::SDIV => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                if b == 0 {
                    trap!(Trap::DivisionByZero);
                }
                vm.set_reg(inst::a(i), a.wrapping_div(b));
            }
            Opcode::SREM => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                if b == 0 {
                    trap!(Trap::DivisionByZero);
                }
                vm.set_reg(inst::a(i), a.wrapping_rem(b));
            }

            // Unsigned integer division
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

            // Bitwise
            Opcode::AND => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a & b);
            }
            Opcode::OR => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a | b);
            }
            Opcode::XOR => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a ^ b);
            }
            Opcode::SHL => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_shl(b as u32));
            }
            Opcode::LSHR => {
                let (a, b) = vm.two_reg::<u64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_shr(b as u32));
            }
            Opcode::ASHR => {
                let (a, b) = vm.two_reg::<i64>(inst::b(i), inst::c(i));
                vm.set_reg(inst::a(i), a.wrapping_shr(b as u32));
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

            // Jumps. Backward jumps charge budget.
            Opcode::JMP => jump!(inst::ax(i) as usize),
            Opcode::JMP_T => {
                if vm.get_reg::<bool>(inst::a(i)) {
                    jump!(inst::bx(i) as usize);
                }
            }
            Opcode::JMP_F => {
                if !vm.get_reg::<bool>(inst::a(i)) {
                    jump!(inst::bx(i) as usize);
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

            // Jump table: pc points at the default target word; case k is at pc + 1 + k.
            Opcode::JTABLE => {
                let idx = vm.get_reg::<u64>(inst::a(i));
                let count = inst::bx(i) as u64;
                let slot = if idx < count { (idx as usize) + 1 } else { 0 };
                match instructions.get(vm.curr_frame.pc + slot) {
                    Some(&target) => jump!(target as usize),
                    None => return Err(Error::PcOOB),
                }
            }

            // Memory ops: address = R[b] + c, with c an unsigned byte offset.
            Opcode::LOAD => mem_load!(word, u64),
            Opcode::LOAD8S => mem_load!(i8, i64),
            Opcode::LOAD8U => mem_load!(u8, u64),
            Opcode::LOAD16S => mem_load!(i16, i64),
            Opcode::LOAD16U => mem_load!(u16, u64),
            Opcode::LOAD32S => mem_load!(i32, i64),
            Opcode::LOAD32U => mem_load!(u32, u64),

            Opcode::STORE => mem_store!(word),
            Opcode::STORE8 => mem_store!(u8),
            Opcode::STORE16 => mem_store!(u16),
            Opcode::STORE32 => mem_store!(u32),

            // Bulk memory: a = dst ptr, b = src ptr / fill byte, c = length (all registers).
            // Both ranges are bounds-checked in full before any byte is written.
            Opcode::MCOPY => {
                let dst = vm.get_reg::<word>(inst::a(i));
                let src = vm.get_reg::<word>(inst::b(i));
                let len = vm.get_reg::<word>(inst::c(i));
                let ranges = usize::try_from(len)
                    .ok()
                    .and_then(|len| Some((mem_range(src, 0, len)?, mem_range(dst, 0, len)?)));
                match ranges {
                    Some((s, d)) if (s.end <= memory.len()) && (d.end <= memory.len()) => {
                        memory.copy_within(s, d.start);
                    }
                    _ => trap!(Trap::MemoryOOB),
                }
            }
            Opcode::MFILL => {
                let dst = vm.get_reg::<word>(inst::a(i));
                let val = vm.get_reg::<word>(inst::b(i)) as u8;
                let len = vm.get_reg::<word>(inst::c(i));
                match usize::try_from(len)
                    .ok()
                    .and_then(|len| mem_range(dst, 0, len))
                    .and_then(|r| memory.get_mut(r))
                {
                    Some(slice) => slice.fill(val),
                    None => trap!(Trap::MemoryOOB),
                }
            }
            Opcode::MSIZE => vm.set_reg(inst::a(i), memory.len() as word),

            // Calls. Every call charges budget. CALL/TCALL name a function of the
            // current module; CALLR/TCALLR take a packed module-qualified reference.
            Opcode::CALL => call!(vm.curr_frame.module, inst::bx(i) as FunctionId),
            Opcode::TCALL => call!(vm.curr_frame.module, inst::bx(i) as FunctionId, tail),
            Opcode::CALLR => {
                let (mid, fid) = unpack_fn_ref(vm.get_reg::<word>(inst::b(i)));
                call!(mid, fid)
            }
            Opcode::TCALLR => {
                let (mid, fid) = unpack_fn_ref(vm.get_reg::<word>(inst::b(i)));
                call!(mid, fid, tail)
            }

            // Function reference: resolved through imports so the reference
            // always names the defining module.
            Opcode::FREF => {
                let (mid, fid, _) = resolve!(vm.curr_frame.module, inst::bx(i) as FunctionId);
                vm.set_reg(inst::a(i), pack_fn_ref(mid, fid));
            }

            // Terminators
            Opcode::RET => pop_frame!(RunOutcome::Completed),
            Opcode::THROW => trap!(vm.get_reg::<word>(inst::a(i)), Trap::UncaughtThrow),
            Opcode::UNREACHABLE => trap!(Trap::Unreachable),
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
        Trap::Unreachable => 4,
        Trap::Abort(c) => 0x100 | (c as u64),
    }
    .into_word()
}
