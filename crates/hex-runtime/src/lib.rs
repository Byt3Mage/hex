//! A language runtime for hex-vm programs: linear memory laid out with the modules' static
//! data and a garbage-collected heap, one shadow stack, and the run loop that drives the
//! collector.
//!
//! # Memory
//!
//! ```text
//! 0 .. RESERVED            the collector's fixed words (see `gc`)
//! data base .. data end    the modules' static data, copied in by `ModuleSet::load_data`
//! .. end                   the collector's control block, tables and heap pages; the
//!                          shadow stack is a span of heap pages
//! ```
//!
//! # Collection
//!
//! Allocation paces the collector. Once the heap crosses its threshold, the collector asks
//! for a new cycle, and a cycle can only start where the runtime can see every root. The run
//! loop therefore runs the program in budget slices and, between slices, starts any requested
//! cycle and marks the register file and the shadow stack. The `GC_COLLECT` syscall runs a
//! complete collection on the spot, which compiled code calls when an allocation fails.

use hex_vm::{Flow, Frame, FunctionId, HostCtx, ModuleId, ModuleSet, RunOutcome, Syscode, Trap, VM, word};

use crate::gc::{Gc, ShapeTable, Stack};

pub mod gc;

#[cfg(test)]
mod tests;

/// Abort code for running out of memory.
pub const ABORT_OOM: u8 = 1;

/// Syscodes this runtime's ABI defines.
pub mod syscode {
    use hex_vm::Syscode;
    /// `fn(): void` ; a full collection runs before the caller resumes
    pub const GC_COLLECT: Syscode = 0;
}

#[derive(thiserror::Error, Debug)]
pub enum Error {
    #[error(transparent)]
    Vm(#[from] hex_vm::Error),
    /// Memory is too small for the heap, or the collector's metadata in memory is inconsistent.
    #[error("collector: {0}")]
    Gc(#[from] Trap),
    /// The module set places static data inside the runtime's reserved low memory.
    #[error("static data starts at {0}, inside the runtime's reserved low memory")]
    DataInReserved(word),
    /// The program trapped and no handler caught it.
    #[error("program trapped: {0}")]
    Trapped(Trap),
}

#[derive(Clone, Debug)]
pub struct Config {
    pub memory_size: usize,
    /// Registers in the VM's register file.
    pub registers: usize,
    /// Shadow-stack bytes, rounded up to whole heap pages.
    pub stack_size: usize,
    /// Budget units (calls and backward jumps) the program runs between checks for a
    /// requested collection cycle.
    pub slice: u64,
    pub gc: gc::Config,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            memory_size: 16 << 20,
            registers: 1024,
            stack_size: 64 << 10,
            slice: 10_000,
            gc: gc::Config::default(),
        }
    }
}

/// The syscalls the program can make.
pub struct Host {
    stack: Stack,
}

impl hex_vm::Host for Host {
    fn syscall(&mut self, code: Syscode, ctx: HostCtx) -> Result<Flow, hex_vm::Error> {
        match code {
            syscode::GC_COLLECT => Ok(match self.gc_collect(ctx.registers, ctx.memory) {
                Ok(()) => Flow::Continue,
                Err(t) => Flow::Trap(t),
            }),
            _ => Err(hex_vm::Error::UnknownSys(code)),
        }
    }
}

impl Host {
    /// Finishes the running cycle, then runs a complete one, so every object unreachable now
    /// is freed.
    fn gc_collect(&self, regs: &[word], mem: &mut [u8]) -> Result<(), Trap> {
        let mut gc = Gc::open(mem)?;
        gc.finish()?;
        gc.begin_cycle()?;
        gc.mark_registers(regs)?;
        gc.mark_stack(self.stack)?;
        gc.finish()
    }
}

pub struct Runtime<'m> {
    program: ModuleSet<'m>,
    vm: VM<Box<[word]>, Box<[Frame]>, u64>,
    memory: Box<[u8]>,
    stack: Stack,
    /// Budget units each `run` gets before the loop checks for a requested cycle.
    slice: u64,
}

impl<'m> Runtime<'m> {
    /// Lays out memory for `program`: its static data, then the collector and its heap, then
    /// the shadow stack, taken from the heap. The heap persists across calls to
    /// [`Runtime::execute`].
    pub fn new(program: ModuleSet<'m>, config: Config, shapes: &ShapeTable) -> Result<Self, Error> {
        let mut memory = vec![0; config.memory_size].into_boxed_slice();

        // `Gc::init` clears the reserved words, so static data must lie above them. Data
        // ranges are laid out in module order, so checking the first module's base covers
        // them all.
        if !program.is_empty() {
            let base = program.data_base(0)?;
            if base < (gc::RESERVED as word) {
                return Err(Error::DataInReserved(base));
            }
        }
        program.load_data(&mut memory)?;

        // Fits in memory, and so in usize: checked by `load_data`.
        let data_end = program.data_end() as usize;
        let mut gc = Gc::init(&mut memory, gc::RESERVED.max(data_end), &shapes.encode(), &config.gc)?;
        let stack = gc.alloc_stack(config.stack_size)?.ok_or(Trap::Abort(ABORT_OOM))?;

        Ok(Self {
            program,
            vm: VM::new(
                vec![0; config.registers].into(),
                vec![Frame::default(); config.registers].into(),
                0,
            ),
            memory,
            stack,
            slice: config.slice,
        })
    }

    /// Calls function `func` of module `module` with `args` and runs it to completion. Its
    /// results are then in [`Runtime::results`].
    pub fn execute(&mut self, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        let program = self.program;
        self.vm.set_entry(program, module, func, args)?;

        // Each call starts with an empty shadow stack, whatever a trapped call left behind.
        Gc::open(&mut self.memory)?.set_stack(self.stack.hi, self.stack.lo)?;

        let mut host = Host { stack: self.stack };

        loop {
            self.vm.set_budget(self.slice);
            match hex_vm::run(self.vm.runner(), program, &mut host, &mut self.memory)? {
                RunOutcome::Completed => return Ok(()),
                RunOutcome::OutOfBudget => self.start_requested_cycle()?,
                RunOutcome::Trapped(trap) => return Err(Error::Trapped(trap)),
                RunOutcome::Suspended => unreachable!("the runtime's host never suspends"),
            }
        }
    }

    /// The first `n` registers: the results of the last completed [`Runtime::execute`].
    pub fn results(&self, n: usize) -> &[word] {
        &self.vm.registers[..n]
    }

    /// The collector, for statistics and idle-time steps.
    pub fn gc(&mut self) -> Result<Gc<'_>, Error> {
        Ok(Gc::open(&mut self.memory)?)
    }

    /// Starts the cycle allocation asked for, if any, while the program is stopped and every
    /// root can be read: the whole register file, whose dead registers only keep objects
    /// alive a little longer, and the live part of the shadow stack.
    fn start_requested_cycle(&mut self) -> Result<(), Error> {
        let mut gc = Gc::open(&mut self.memory)?;
        if gc.take_request()? && gc.begin_cycle()? {
            gc.mark_registers(&self.vm.registers)?;
            gc.mark_stack(self.stack)?;
        }
        Ok(())
    }
}
