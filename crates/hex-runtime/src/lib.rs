//! A language runtime for hex-vm programs: linear memory laid out with the modules' static
//! data and a garbage-collected heap, one shadow stack, and the run loop that drives the
//! collector.
//!
//! # Memory
//!
//! ```text
//! 0 .. RESERVED            the collector's fixed words (see `gc`) and the address of the
//!                          host's shape table (`host::shapes::ADDR_HOST_SHAPES`)
//! data base .. data end    the modules' static data, copied in by `ModuleSet::load_data`
//! .. table end             the host's shape table
//! .. end                   the collector's control block, tables and heap pages; the
//!                          shadow stack is a span of heap pages
//! ```
//!
//! # Embedding
//!
//! The program's host and native functions come from a [`host::HostModule`], linked as the
//! module `host`. The runtime holds VM memory, the register file and the collector, and
//! nothing of the embedder's: a call lends it the embedder's state, `S`, which host
//! functions get through their `Context` and which goes back when the call returns.
//! [`Runtime::function`] and [`Runtime::call`] call a Hexlang function with Rust values.
//!
//! - `tags`: the tags of the runtime's own functions.
//! - `types`: Rust types that are Hexlang types.
//! - `host`: host and native functions.
//! - `call`: calling Hexlang functions from Rust.
//! - `text`: text the runtime makes for programs, such as a float's.
//!
//! # Collection
//!
//! Allocation paces the collector. Once the heap crosses its threshold, the collector asks
//! for a new cycle, and a cycle can only start where the runtime can see every root. The run
//! loop therefore runs the program in budget slices and, between slices, starts any requested
//! cycle and marks the register file and the shadow stack. The `GC_COLLECT` syscall runs a
//! complete collection on the spot, which compiled code calls when an allocation fails.

use hex_vm::{Ctx, Flow, Frame, FunctionId, ModuleId, ModuleSet, RunOutcome, Syscode, Trap, VM, word};

use crate::{
    gc::{Gc, ShapeTable},
    host::{HOST_BASE, Handler, HostModule, shapes},
};

extern crate self as hex_runtime;

pub mod call;
pub mod gc;
pub mod host;
pub mod module;
pub mod tags;
pub mod text;
pub mod types;

pub use call::HexFn;
pub use hex_vm as vm;

#[cfg(test)]
mod tests;

/// Abort code for running out of memory.
pub const ABORT_OOM: u8 = 1;
/// Abort code for a value from the VM that is not valid for its Rust type.
pub const ABORT_INVALID: u8 = 2;
/// Abort code for allocating, from a host or native function, a type the host module has
/// no shape for.
pub const ABORT_NO_SHAPE: u8 = 3;

/// Syscodes this runtime's ABI defines.
pub mod syscode {
    use hex_vm::Syscode;
    /// `fn(): void` ; a full collection runs before the caller resumes
    pub const GC_COLLECT: Syscode = 0;
    /// `fn(ptr, len): void` ; the bytes go to the runtime's output
    pub const WRITE: Syscode = 1;
}

/// Where the program's output goes: given the bytes of each `write`.
pub type Output = Box<dyn FnMut(&[u8])>;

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
    /// No module of that name exports a function of that name.
    #[error("`{module}` exports no `{name}`")]
    NoFunction { module: String, name: String },
    /// The function's Hexlang types are not the Rust types asked for.
    #[error("`{module}::{name}` does not have the signature asked for")]
    Signature { module: String, name: String },
}

/// The tag of a function taking `narg` words and returning `nret`.
///
/// The tags of the runtime's own functions, which take and give only words
/// and are tagged by their word counts (`word_tag`). Typed functions are
/// tagged by the VM's ABI (`hex_vm::abi::Signature`, through
/// `types::signature`).
pub const fn word_tag(narg: u32, nret: u32) -> u64 {
    ((narg as u64) << 32) | (nret as u64)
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

/// The syscalls the program can make: the runtime's own, and the host functions.
struct Host<'h, S> {
    handlers: &'h [Handler<S>],
    state: &'h mut S,
    output: &'h mut Output,
}

impl<S> hex_vm::Host for Host<'_, S> {
    /// Neither the runtime's syscalls nor host functions suspend.
    type Suspend = !;

    fn syscall(&mut self, code: Syscode, ctx: Ctx) -> Result<Flow, hex_vm::Error> {
        let result = match code {
            syscode::GC_COLLECT => gc_collect(ctx.regs, ctx.mem),
            syscode::WRITE => write(self.output, &ctx),
            _ if code >= HOST_BASE => {
                let Some(handler) = self.handlers.get(usize::from(code - HOST_BASE)) else {
                    return Err(hex_vm::Error::UnknownSys(code));
                };
                handler(self.state, ctx)
            }
            _ => return Err(hex_vm::Error::UnknownSys(code)),
        };
        Ok(match result {
            Ok(()) => Flow::Continue,
            Err(trap) => Flow::Trap(trap),
        })
    }
}

/// Gives the bytes a `write(ptr, len)` names to the output.
fn write(output: &mut Output, ctx: &Ctx) -> Result<(), Trap> {
    let &[ptr, len] = ctx.args() else { return Err(Trap::Unreachable) };
    let bytes = text::range(ptr, len)
        .and_then(|range| ctx.mem.get(range))
        .ok_or(Trap::MemoryOOB)?;
    output(bytes);
    Ok(())
}

/// Finishes the running cycle, then runs a complete one, so every object unreachable now is
/// freed.
fn gc_collect(registers: &[word], memory: &mut [u8]) -> Result<(), Trap> {
    let mut gc = Gc::open(memory)?;
    gc.finish()?;
    gc.begin_cycle()?;
    gc.mark_registers(registers)?;
    gc.mark_stack()?;
    gc.finish()
}

pub struct Runtime<'m, S = ()> {
    program: ModuleSet<'m>,
    vm: VM<Box<[word]>, Box<[Frame]>, u64>,
    memory: Box<[u8]>,
    /// Budget units each `run` gets before the loop checks for a requested cycle.
    slice: u64,
    /// The host functions, by syscode from `HOST_BASE`.
    handlers: Vec<Handler<S>>,
    /// Where `write` sends the program's output.
    output: Output,
}

impl<'m, S> Runtime<'m, S> {
    /// Lays out memory for `program`: its static data, then the host's shape table, then the
    /// collector and its heap, then the shadow stack, taken from the heap. The heap persists
    /// across calls. `shapes` are the program's; `host` is the module `host` the program was
    /// linked with.
    pub fn new(
        program: ModuleSet<'m>,
        config: Config,
        shapes: &ShapeTable,
        host: &HostModule<S>,
    ) -> Result<Self, Error> {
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

        // The host's shapes follow the program's, and the table that finds them lies between
        // the static data and the collector. Fits in memory, and so in usize: checked by
        // `load_data`.
        let mut shapes = shapes.clone();
        let table = shapes::encode(&shapes::add(&mut shapes, &host.types));
        let table_at = gc::RESERVED.max(program.data_end() as usize).next_multiple_of(8);
        let table_end = table_at + table.len();
        memory
            .get_mut(table_at..table_end)
            .ok_or(Trap::Abort(ABORT_OOM))?
            .copy_from_slice(&table);
        let mut gc = Gc::init(&mut memory, table_end, &shapes.encode(), &config.gc)?;
        let stack = gc.alloc_stack(config.stack_size)?.ok_or(Trap::Abort(ABORT_OOM))?;
        gc.set_stack(stack, stack.hi)?;
        let at = shapes::ADDR_HOST_SHAPES;
        memory[at..(at + 8)].copy_from_slice(&(table_at as u64).to_le_bytes());

        Ok(Self {
            program,
            vm: VM::new(
                vec![0; config.registers].into(),
                vec![Frame::default(); config.registers].into(),
                0,
            ),
            memory,
            slice: config.slice,
            handlers: host.handlers.clone(),
            // Output is discarded until the embedder directs it.
            output: Box::new(|_| {}),
        })
    }

    /// Directs the program's output, such as `@print`'s text, to `output`.
    pub fn set_output(&mut self, output: Output) {
        self.output = output;
    }

    /// Calls function `func` of module `module` with `args`, lending it `state`, and runs it
    /// to completion. Its results are then in [`Runtime::results`].
    pub fn execute(&mut self, state: &mut S, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        // Each call starts with an empty shadow stack, whatever a trapped call left behind.
        let mut gc = Gc::open(&mut self.memory)?;
        let stack = gc.stack()?;
        gc.set_stack(stack, stack.hi)?;
        self.run(state, module, func, args)
    }

    /// Runs function `func` of module `module` with `args`, on the shadow stack as it is.
    fn run(&mut self, state: &mut S, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        let program = self.program;
        self.vm.set_entry(program, module, func, args)?;
        let mut host = Host {
            handlers: &self.handlers,
            state,
            output: &mut self.output,
        };

        loop {
            self.vm.set_budget(self.slice);
            match hex_vm::run(self.vm.runner(), program, &mut host, &mut self.memory)? {
                RunOutcome::Completed => return Ok(()),
                RunOutcome::OutOfBudget => {
                    let mut gc = Gc::open(&mut self.memory)?;
                    start_requested_cycle(&mut gc, &self.vm.registers)?;
                }
                RunOutcome::Trapped(trap) => return Err(Error::Trapped(trap)),
                RunOutcome::Suspended(_) => unreachable!("the runtime's host never suspends"),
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
}

/// Starts the cycle allocation asked for, if any, while the program is stopped and every root
/// can be read: the whole register file, whose dead registers only keep objects alive a little
/// longer, and the live part of the shadow stack.
fn start_requested_cycle(gc: &mut Gc, registers: &[word]) -> Result<(), Error> {
    if gc.take_request()? && gc.begin_cycle()? {
        gc.mark_registers(registers)?;
        gc.mark_stack()?;
    }
    Ok(())
}
