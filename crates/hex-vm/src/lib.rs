#![no_std]

use core::ops::Range;

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "alloc")]
mod disassemble;
#[cfg(feature = "alloc")]
pub use disassemble::disassemble;

pub mod abi;
mod error;
mod host;
mod instruction;
mod program;
mod value;
mod verify;

#[cfg(test)]
mod tests;

pub use error::*;
pub use host::{Ctx, Flow, Host, NativeFn, Parts, SyscallInfo, Syscalls, Syscode};
pub use instruction::*;
pub use program::*;
pub use value::{AsWord, word};
pub use verify::{VerifyError, VerifyErrorKind, scratch_len};

/// Budget word that will not run out in practice.
pub const UNLIMITED_BUDGET: u64 = u64::MAX;

#[derive(Debug, Clone, Copy)]
#[repr(u8)]
pub enum RunOutcome<V> {
    /// HALT or top-level RET. Returns are in registers.
    Completed,
    /// A syscall suspended execution. Resumable: call run() again.
    Suspended(V),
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

pub trait Budget {
    fn charge(&mut self) -> bool;
}

impl Budget for () {
    #[inline(always)]
    fn charge(&mut self) -> bool {
        true
    }
}

impl Budget for u64 {
    #[inline(always)]
    fn charge(&mut self) -> bool {
        if *self == 0 {
            return false;
        }
        *self -= 1;
        true
    }
}

/// A register-based VM over caller-provided storage.
///
/// `R` is the register file and `F` is the call-frame stack. Both are
/// fixed-capacity slabs (`Vec`, `[T; N]`, `&mut [T]`, ...); the VM never
/// grows them, it bounds-checks and raises [`Trap::StackOverflow`].
/// `registers.len()` is the maximum stack size.
///
/// The VM stores module ids, never module references, so it does not borrow
/// the [`ModuleSet`] between calls to [`run`].
///
/// `budget` is decremented once per backward jump and once per call.
/// When it reaches zero, `run` returns [`RunOutcome::OutOfBudget`].
#[derive(Debug)]
pub struct VM<R, F, B = ()>
where
    R: AsRef<[word]> + AsMut<[word]>,
    F: AsRef<[Frame]> + AsMut<[Frame]>,
    B: Budget,
{
    pub registers: R,
    pub frames: F,
    frame_top: usize,
    curr_frame: Frame,
    budget: B,
}

impl<R: AsRef<[word]> + AsMut<[word]>, F: AsRef<[Frame]> + AsMut<[Frame]>, B: Budget> VM<R, F, B> {
    pub fn new(registers: R, frames: F, budget: B) -> Self {
        Self {
            registers,
            frames,
            frame_top: 0,
            curr_frame: Frame::default(),
            budget,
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

        let have = self.registers.as_ref().len();
        let need = func.nreg as usize;
        if have < need {
            return Err(Error::RegisterFileTooSmall { have, need });
        }

        let argc = args.len();
        if argc != (func.narg as usize) {
            return Err(Error::ArgcMismatch { exp: func.narg, got: argc as Reg });
        }

        let entry_pc = func.ty.entry_pc()?;

        let regs = self.registers.as_mut();
        regs.fill(0);
        regs[..argc].copy_from_slice(args);

        let frames = self.frames.as_mut();
        frames.fill(Frame::default());

        self.frame_top = 0;
        self.curr_frame = Frame { pc: entry_pc, base: 0, id: function, module };
        Ok(())
    }

    #[inline(always)]
    pub fn reset(&mut self) {
        self.frame_top = 0;
        self.curr_frame = Frame::default();
    }

    /// Set the remaining execution budget.
    #[inline(always)]
    pub fn set_budget(&mut self, budget: B) {
        self.budget = budget;
    }

    /// Remaining execution budget.
    #[inline(always)]
    pub fn budget(&self) -> &B {
        &self.budget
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

    pub fn runner(&mut self) -> Runner<'_, B> {
        Runner {
            registers: self.registers.as_mut(),
            frames: self.frames.as_mut(),
            frame_top: &mut self.frame_top,
            curr_frame: &mut self.curr_frame,
            budget: &mut self.budget,
        }
    }
}

pub struct Runner<'a, B: Budget> {
    pub registers: &'a mut [word],
    pub frames: &'a mut [Frame],
    pub frame_top: &'a mut usize,
    pub curr_frame: &'a mut Frame,
    pub budget: &'a mut B,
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
/// with, or one in which every module id held by the VM's frames refers to
/// the same module.
#[inline(always)]
pub fn run<B: Budget, H: Host>(
    vm: Runner<'_, B>,
    set: ModuleSet<'_>,
    host: &mut H,
    memory: &mut [u8],
) -> Result<RunOutcome<H::Suspend>, Error> {
    // The module owning the current frame, its instruction stream and its
    // syscodes. Reloaded only when control crosses into a different module.
    let mut module = set.module(vm.curr_frame.module)?;
    let mut instructions: &[Instruction] = module.instructions();
    let mut syscodes: &[Syscode] = set.syscodes(vm.curr_frame.module)?;

    // The current frame's pc and register base live in locals, so they stay
    // in machine registers. `save!` writes them back to `vm.curr_frame`
    // before the frame is stored, replaced, or left, and `load!` reads them
    // from a frame that became current.
    let mut pc = vm.curr_frame.pc;
    let mut base = vm.curr_frame.base;

    loop {
        // pc of the instruction being executed. One bounds check fetches it,
        // and running past the end of the code is an error.
        let here = pc;
        let Some(&i) = instructions.get(here) else {
            return Err(Error::PcOOB);
        };
        pc += 1;

        macro_rules! save {
            () => {{
                vm.curr_frame.pc = pc;
                vm.curr_frame.base = base;
            }};
        }

        macro_rules! load {
            () => {{
                pc = vm.curr_frame.pc;
                base = vm.curr_frame.base;
            }};
        }

        // Register `$r` of the current frame, as a `$ty`.
        macro_rules! get {
            ($ty:ty, $r:expr) => {
                <$ty as AsWord>::from_word(vm.registers[base + ($r as usize)])
            };
        }

        // Write `$v` to register `$r` of the current frame.
        macro_rules! set {
            ($r:expr, $v:expr) => {{
                vm.registers[base + ($r as usize)] = AsWord::into_word($v);
            }};
        }

        // Reload `module`, `instructions` and `syscodes` from the current
        // frame's module.
        macro_rules! sync_module {
            () => {{
                module = set.module(vm.curr_frame.module)?;
                instructions = module.instructions();
                syscodes = set.syscodes(vm.curr_frame.module)?;
            }};
        }

        // Spend one unit of budget. On exhaustion, rewind pc to this
        // instruction so it re-executes when run() is called again.
        // Must run before the instruction has any effect.
        macro_rules! charge {
            () => {{
                if !vm.budget.charge() {
                    pc = here;
                    save!();
                    return Ok(RunOutcome::OutOfBudget);
                }
            }};
        }

        // Jump to an absolute pc, charging budget if the jump is backward.
        macro_rules! jump {
            ($target:expr) => {{
                let target: usize = $target;
                if target <= here {
                    charge!();
                }
                pc = target;
            }};
        }

        // Compare and branch: the target is the word after the instruction.
        // Fall through past that word if the condition is false.
        macro_rules! cmp_branch {
            ($cond:expr) => {{
                if $cond {
                    jump!(instructions[pc] as usize);
                } else {
                    pc += 1;
                }
            }};
        }

        // Load and decode a constant from the instruction stream.
        macro_rules! load_const {
            ($ty: ty) => {{
                let lo = instructions[pc] as u64;
                let hi = instructions[pc + 1] as u64;
                pc += 2;
                <$ty as AsWord>::from_word((hi << 32) | lo)
            }};
        }

        // Raise a fault: unwind to a handler, or exit run if uncaught.
        // Diverges: always continues the dispatch loop at the handler or
        // returns, so the rest of the faulting instruction never executes.
        macro_rules! trap {
            ($fault:expr) => {{
                let fault: Trap = $fault;
                trap!(fault_to_word(fault), fault)
            }};
            ($thrown:expr, $uncaught:expr) => {{
                // Evaluated once, in the faulting frame, before any frame is popped.
                let thrown: word = $thrown;
                let uncaught: Trap = $uncaught;
                let mut check_pc = here;
                loop {
                    if let Some(h) = module.handler_for(vm.curr_frame.id, check_pc) {
                        set!(h.catch_reg, thrown);
                        pc = h.entry_pc;
                        break;
                    }
                    // Pop frames until a handler is found or the stack is empty.
                    // pop_frame! keeps `module` in sync with the restored frame.
                    pop_frame!(RunOutcome::Trapped(uncaught));
                    check_pc = pc - 1;
                }
                continue;
            }};
        }

        // `R[a] = R[b] op R[c]` on `$ty`, or throw the word that follows the
        // instruction when `$op` reports an overflow.
        macro_rules! checked {
            ($ty:ty, $op:ident) => {{
                let thrown = instructions[pc] as word;
                pc += 1;
                let (a, b) = (get!($ty, inst::b(i)), get!($ty, inst::c(i)));
                match a.$op(b) {
                    Some(value) => set!(inst::a(i), value),
                    None => trap!(thrown, Trap::UncaughtThrow(thrown)),
                }
            }};
        }

        // Load a `$ty` from `[R[b] + c]`, widen it through `$ext` (i64 for
        // sign-extension, u64 for zero-extension) and write it to R[a].
        macro_rules! mem_load {
            ($ty:ty, $ext:ty) => {{
                let ptr = get!(word, inst::b(i));
                let off = inst::c(i) as word;
                match mem_range(ptr, off, size_of::<$ty>()).and_then(|r| memory.get(r)) {
                    Some(slice) => {
                        let mut bytes = [0u8; size_of::<$ty>()];
                        bytes.copy_from_slice(slice);
                        set!(inst::a(i), (<$ty>::from_le_bytes(bytes) as $ext) as word);
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }};
        }

        // Truncate R[a] to `$ty` and store it to `[R[b] + c]`.
        macro_rules! mem_store {
            ($ty:ty) => {{
                let ptr = get!(word, inst::b(i));
                let off = inst::c(i) as word;
                match mem_range(ptr, off, size_of::<$ty>()).and_then(|r| memory.get_mut(r)) {
                    Some(slice) => {
                        let val = get!(word, inst::a(i)) as $ty;
                        slice.copy_from_slice(&<$ty>::to_le_bytes(val));
                    }
                    None => trap!(Trap::MemoryOOB),
                }
            }};
        }

        // Push a return frame, trapping on frame-stack overflow.
        macro_rules! push_frame {
            ($frame:expr) => {{
                if *vm.frame_top >= vm.frames.len() {
                    trap!(Trap::StackOverflow);
                }
                save!();
                vm.frames[*vm.frame_top] = *vm.curr_frame;
                *vm.frame_top += 1;
                *vm.curr_frame = $frame;
                load!();
            }};
        }

        // Pop a return frame; if the stack is empty return an outcome.
        // Reloads the module when the restored frame belongs to a different one.
        macro_rules! pop_frame {
            ($outcome:expr) => {{
                if *vm.frame_top == 0 {
                    save!();
                    return Ok($outcome);
                }
                let from = vm.curr_frame.module;
                *vm.frame_top -= 1;
                *vm.curr_frame = vm.frames[*vm.frame_top];
                load!();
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
                    match module.functions().get(id as usize) {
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

        // Registers a callee needs from its base: its whole frame for bytecode,
        // the argument/return window for host and native functions.
        macro_rules! callee_need {
            ($func:expr) => {{
                let f: &Function = $func;
                match f.ty {
                    FnType::Hxvm { .. } => f.nreg as usize,
                    FnType::Native { .. } | FnType::Extern { .. } => f.narg.max(f.nret) as usize,
                }
            }};
        }

        // Call function `$id` of module `$mid`: charge budget, resolve imports,
        // then push a frame (bytecode) or invoke the host/native function.
        macro_rules! call {
            ($mid:expr, $id:expr) => {{
                charge!();
                let (callee_mod, callee_id, func) = resolve!($mid, $id);
                let callee_base = base + (inst::a(i) as usize);
                if (callee_base + callee_need!(func)) > vm.registers.len() {
                    trap!(Trap::StackOverflow);
                }

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let from = vm.curr_frame.module;
                        push_frame!(Frame {
                            pc: entry_pc,
                            base: callee_base,
                            id: callee_id,
                            module: callee_mod
                        });
                        if callee_mod != from {
                            sync_module!();
                        }
                    }
                    FnType::Native { ptr } => {
                        // The window fits: checked with the frame above.
                        let Some(ctx) = Ctx::new(vm.registers, memory, callee_base, func.narg, func.nret) else {
                            trap!(Trap::StackOverflow)
                        };
                        match ptr(ctx) {
                            Flow::Continue => {}
                            Flow::Trap(f) => trap!(f),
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
                let src = base + (inst::a(i) as usize);
                let narg = func.narg as usize;
                let len = vm.registers.len();
                if ((src + narg) > len) || ((base + callee_need!(func)) > len) {
                    trap!(Trap::StackOverflow);
                }
                vm.registers.copy_within(src..(src + narg), base);

                match func.ty {
                    FnType::Hxvm { entry_pc } => {
                        let from = vm.curr_frame.module;
                        pc = entry_pc;
                        vm.curr_frame.id = callee_id;
                        vm.curr_frame.module = callee_mod;
                        if callee_mod != from {
                            sync_module!();
                        }
                    }
                    FnType::Native { ptr } => {
                        // The window fits: checked above.
                        let Some(ctx) = Ctx::new(vm.registers, memory, base, func.narg, func.nret) else {
                            trap!(Trap::StackOverflow)
                        };
                        match ptr(ctx) {
                            Flow::Continue => pop_frame!(RunOutcome::Completed),
                            Flow::Trap(f) => trap!(f),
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
            Opcode::COPY => set!(inst::a(i), get!(word, inst::b(i))),
            Opcode::LOADI => set!(inst::a(i), inst::bx_imm(i)),
            Opcode::LOADW => {
                let k = load_const!(word);
                set!(inst::a(i), k);
            }

            // Unary operations
            Opcode::INOT => set!(inst::a(i), !get!(u64, inst::b(i))),
            Opcode::BNOT => set!(inst::a(i), !get!(bool, inst::b(i))),
            Opcode::INEG => set!(inst::a(i), get!(i64, inst::b(i)).wrapping_neg()),
            Opcode::FNEG => set!(inst::a(i), -get!(f64, inst::b(i))),

            // Conversions. Float -> int uses Rust `as`: saturating, NaN -> 0.
            Opcode::ITOF => set!(inst::a(i), get!(i64, inst::b(i)) as f64),
            Opcode::UTOF => set!(inst::a(i), get!(u64, inst::b(i)) as f64),
            Opcode::FTOI => set!(inst::a(i), get!(f64, inst::b(i)) as i64),
            Opcode::FTOU => set!(inst::a(i), get!(f64, inst::b(i)) as u64),
            Opcode::F32TOF64 => set!(inst::a(i), f32::from_bits(get!(u32, inst::b(i))) as f64),
            Opcode::F64TOF32 => set!(inst::a(i), (get!(f64, inst::b(i)) as f32).to_bits()),
            Opcode::SEXT8 => set!(inst::a(i), (get!(u64, inst::b(i)) as i8) as i64),
            Opcode::SEXT16 => set!(inst::a(i), (get!(u64, inst::b(i)) as i16) as i64),
            Opcode::SEXT32 => set!(inst::a(i), (get!(u64, inst::b(i)) as i32) as i64),

            // Signed/unsigned integer arithmetic
            Opcode::ADD => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a.wrapping_add(b));
            }
            Opcode::SUB => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a.wrapping_sub(b));
            }
            Opcode::MUL => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a.wrapping_mul(b));
            }
            Opcode::ADDI => {
                let a = get!(u64, inst::b(i));
                set!(inst::a(i), a.wrapping_add(inst::imm8(i) as u64));
            }
            Opcode::SUBI => {
                let a = get!(u64, inst::b(i));
                set!(inst::a(i), a.wrapping_sub(inst::imm8(i) as u64));
            }
            Opcode::MULI => {
                let a = get!(u64, inst::b(i));
                set!(inst::a(i), a.wrapping_mul(inst::imm8(i) as u64));
            }

            // Checked arithmetic: the word after the instruction is thrown,
            // as THROW throws, when the result leaves the 64-bit range.
            Opcode::ADDO => checked!(i64, checked_add),
            Opcode::SUBO => checked!(i64, checked_sub),
            Opcode::MULO => checked!(i64, checked_mul),
            Opcode::UADDO => checked!(u64, checked_add),
            Opcode::USUBO => checked!(u64, checked_sub),
            Opcode::UMULO => checked!(u64, checked_mul),

            Opcode::ADDK => {
                let a = get!(u64, inst::b(i));
                let b = load_const!(u64);
                set!(inst::a(i), a.wrapping_add(b));
            }
            Opcode::SUBK => {
                let a = get!(u64, inst::b(i));
                let b = load_const!(u64);
                set!(inst::a(i), a.wrapping_sub(b));
            }
            Opcode::MULK => {
                let a = get!(u64, inst::b(i));
                let b = load_const!(u64);
                set!(inst::a(i), a.wrapping_mul(b));
            }

            Opcode::FADDK => {
                let a = get!(f64, inst::b(i));
                let b = load_const!(f64);
                set!(inst::a(i), a + b);
            }
            Opcode::FSUBK => {
                let a = get!(f64, inst::b(i));
                let b = load_const!(f64);
                set!(inst::a(i), a - b);
            }
            Opcode::FMULK => {
                let a = get!(f64, inst::b(i));
                let b = load_const!(f64);
                set!(inst::a(i), a * b);
            }
            Opcode::FDIVK => {
                let a = get!(f64, inst::b(i));
                let b = load_const!(f64);
                set!(inst::a(i), a / b);
            }

            // Signed integer division: only a zero divisor traps.
            // i64::MIN / -1 wraps to i64::MIN and i64::MIN % -1 is 0.
            Opcode::SDIV => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                if b == 0 {
                    trap!(Trap::DivisionByZero);
                }
                set!(inst::a(i), a.wrapping_div(b));
            }
            Opcode::SREM => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                if b == 0 {
                    trap!(Trap::DivisionByZero);
                }
                set!(inst::a(i), a.wrapping_rem(b));
            }

            // Unsigned integer division
            Opcode::UDIV => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                match a.checked_div(b) {
                    Some(v) => set!(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }
            Opcode::UREM => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                match a.checked_rem(b) {
                    Some(v) => set!(inst::a(i), v),
                    None => trap!(Trap::DivisionByZero),
                }
            }

            // Bitwise
            Opcode::AND => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a & b);
            }
            Opcode::OR => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a | b);
            }
            Opcode::XOR => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a ^ b);
            }
            Opcode::SHL => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a.wrapping_shl(b as u32));
            }
            Opcode::LSHR => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a.wrapping_shr(b as u32));
            }
            Opcode::ASHR => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                set!(inst::a(i), a.wrapping_shr(b as u32));
            }

            // Floating point arithmetic
            Opcode::FADD => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a + b);
            }
            Opcode::FSUB => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a - b);
            }
            Opcode::FMUL => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a * b);
            }
            Opcode::FDIV => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a / b);
            }
            Opcode::FREM => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a % b);
            }

            Opcode::EQ => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a == b);
            }
            Opcode::NE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a != b);
            }

            Opcode::SGT => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                set!(inst::a(i), a > b);
            }
            Opcode::SLT => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                set!(inst::a(i), a < b);
            }
            Opcode::SGE => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                set!(inst::a(i), a >= b);
            }
            Opcode::SLE => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                set!(inst::a(i), a <= b);
            }

            Opcode::UGT => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a > b);
            }
            Opcode::ULT => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a < b);
            }
            Opcode::UGE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a >= b);
            }
            Opcode::ULE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                set!(inst::a(i), a <= b);
            }

            Opcode::FEQ => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a == b);
            }
            Opcode::FNE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a != b);
            }
            Opcode::FGT => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a > b);
            }
            Opcode::FLT => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a < b);
            }
            Opcode::FGE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a >= b);
            }
            Opcode::FLE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                set!(inst::a(i), a <= b);
            }

            // Jumps. Backward jumps charge budget.
            Opcode::JMP => jump!(inst::ax(i) as usize),
            Opcode::JMP_T => {
                if get!(bool, inst::a(i)) {
                    jump!(inst::bx(i) as usize);
                }
            }
            Opcode::JMP_F => {
                if !get!(bool, inst::a(i)) {
                    jump!(inst::bx(i) as usize);
                }
            }
            Opcode::JEQ => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a == b);
            }
            Opcode::JNE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a != b);
            }
            Opcode::JSLT => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                cmp_branch!(a < b);
            }
            Opcode::JSGT => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                cmp_branch!(a > b);
            }
            Opcode::JSLE => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                cmp_branch!(a <= b);
            }
            Opcode::JSGE => {
                let (a, b) = (get!(i64, inst::b(i)), get!(i64, inst::c(i)));
                cmp_branch!(a >= b);
            }
            Opcode::JULT => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a < b);
            }
            Opcode::JUGT => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a > b);
            }
            Opcode::JULE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a <= b);
            }
            Opcode::JUGE => {
                let (a, b) = (get!(u64, inst::b(i)), get!(u64, inst::c(i)));
                cmp_branch!(a >= b);
            }
            Opcode::JFEQ => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a == b);
            }
            Opcode::JFNE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a != b);
            }
            Opcode::JFLT => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a < b);
            }
            Opcode::JFGT => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a > b);
            }
            Opcode::JFLE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a <= b);
            }
            Opcode::JFGE => {
                let (a, b) = (get!(f64, inst::b(i)), get!(f64, inst::c(i)));
                cmp_branch!(a >= b);
            }

            // Jump table: pc points at the default target word; case k is at pc + 1 + k.
            Opcode::JTABLE => {
                let idx = get!(u64, inst::a(i));
                let count = inst::bx(i) as u64;
                let slot = if idx < count { (idx as usize) + 1 } else { 0 };
                match instructions.get(pc + slot) {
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
                let dst = get!(word, inst::a(i));
                let src = get!(word, inst::b(i));
                let len = get!(word, inst::c(i));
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
                let dst = get!(word, inst::a(i));
                let val = get!(word, inst::b(i)) as u8;
                let len = get!(word, inst::c(i));
                match usize::try_from(len)
                    .ok()
                    .and_then(|len| mem_range(dst, 0, len))
                    .and_then(|r| memory.get_mut(r))
                {
                    Some(slice) => slice.fill(val),
                    None => trap!(Trap::MemoryOOB),
                }
            }
            Opcode::MSIZE => set!(inst::a(i), memory.len() as word),

            Opcode::DADDR => {
                let offset = instructions[pc] as word;
                pc += 1;
                let data = set.data_base(vm.curr_frame.module)?;
                set!(inst::a(i), data + offset);
            }

            // Calls. Every call charges budget. CALL/TCALL name a function of the
            // current module; CALLR/TCALLR take a packed module-qualified reference.
            Opcode::CALL => call!(vm.curr_frame.module, inst::bx(i) as FunctionId),
            Opcode::TCALL => call!(vm.curr_frame.module, inst::bx(i) as FunctionId, tail),
            Opcode::CALLR => {
                let (mid, fid) = unpack_fn_ref(get!(word, inst::b(i)));
                call!(mid, fid)
            }
            Opcode::TCALLR => {
                let (mid, fid) = unpack_fn_ref(get!(word, inst::b(i)));
                call!(mid, fid, tail)
            }

            // Syscall: the host answers it in the window at register a, with b
            // arguments and c returns. A suspended syscall resumes at the next
            // instruction, with the host having written its returns.
            Opcode::SYSCALL => {
                charge!();
                let index = instructions[pc] as usize;
                pc += 1;
                let (narg, nret) = (inst::b(i), inst::c(i));
                let window = base + (inst::a(i) as usize);
                let Some(ctx) = Ctx::new(vm.registers, memory, window, narg, nret) else {
                    trap!(Trap::StackOverflow)
                };
                match host.syscall(syscodes[index], ctx)? {
                    Flow::Continue => {}
                    Flow::Suspend(v) => {
                        save!();
                        return Ok(RunOutcome::Suspended(v));
                    }
                    Flow::Trap(f) => trap!(f),
                }
            }

            // Function reference: resolved through imports so the reference
            // always names the defining module.
            Opcode::FREF => {
                let (mid, fid, _) = resolve!(vm.curr_frame.module, inst::bx(i) as FunctionId);
                set!(inst::a(i), pack_fn_ref(mid, fid));
            }

            // Terminators
            Opcode::RET => pop_frame!(RunOutcome::Completed),
            Opcode::THROW => {
                let thrown = get!(word, inst::a(i));
                trap!(thrown, Trap::UncaughtThrow(thrown))
            }
            Opcode::UNREACHABLE => trap!(Trap::Unreachable),
            Opcode::HALT => {
                save!();
                return Ok(RunOutcome::Completed);
            }

            op => return Err(Error::UnknownOp(op)),
        }
    }
}

#[inline]
fn fault_to_word(f: Trap) -> word {
    match f {
        Trap::DivisionByZero => 1,
        Trap::MemoryOOB => 2,
        Trap::StackOverflow => 3,
        Trap::Unreachable => 4,
        Trap::Host(c) => 0x100 | (c as u64),
        Trap::UncaughtThrow(thrown) => thrown,
    }
    .into_word()
}
