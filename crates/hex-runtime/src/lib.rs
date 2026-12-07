//! A language runtime for hex-vm programs: linear memory laid out with the modules' static
//! data and a garbage-collected heap, one shadow stack, the run loop that drives the
//! collector, and the dispatch of the program's syscalls.
//!
//! # Memory
//!
//! ```text
//! 0 .. RESERVED            the collector's fixed words (see `gc`) and the address of the
//!                          libraries' shape table (`library::shapes::ADDR_LIBRARY_SHAPES`)
//! data base .. data end    the modules' static data, copied in by `ModuleSet::load_data`
//! .. table end             the libraries' shape table
//! .. end                   the collector's control block, tables and heap pages; the
//!                          shadow stack is a span of heap pages
//! ```
//!
//! # Embedding
//!
//! The runtime is a shell around the VM: it holds VM memory, the register file, the
//! collector and the installed [`library::Libraries`], and answers the program's syscalls.
//! It holds nothing of the embedder's: a call lends it the embedder's state, `S`, which
//! syscall handlers get through their `Context` and which goes back when the call returns.
//! Handlers and natives see that state and VM memory, never the runtime itself.
//! [`Runtime::function`] and [`Runtime::call`] call a Hexlang function with Rust values; a
//! handler that suspends stops the call, and [`Runtime::resume`] goes on with its result.
//!
//! - `builtins`: the runtime's own natives and syscalls, which `core` declares.
//! - `library`: libraries, their syscall handlers and natives.
//! - `types`: Rust types that are Hexlang types.
//! - `call`: calling Hexlang functions from Rust.
//! - `text`: text the runtime makes for programs, such as a float's.
//!
//! # Collection
//!
//! Allocation paces the collector. Once the heap crosses its threshold, the collector asks
//! for a new cycle, and a cycle can only start where the runtime can see every root. The run
//! loop therefore runs the program in budget slices and, between slices, starts any requested
//! cycle and marks the register file and the shadow stack. The `core::runtime::gc_collect`
//! syscall runs a complete collection on the spot, which compiled code calls when an
//! allocation fails.
//!
//! # Finalization
//!
//! A resource's finalizer needs the embedder's state, which a native never has and a
//! handler holds while it runs, so the collector only puts resources it finds dead while
//! open on the release list. The runtime runs their finalizers where it holds the state
//! with no handler running: when each syscall's handler returns, and before it gives
//! control back to the embedder, whether the run finished, trapped or suspended.
//! [`Runtime::shutdown`] finalizes every open resource; dropping a runtime runs none.

use hex_vm::{
    Ctx, Flow, Frame, FunctionId, ModuleId, ModuleSet, RunOutcome, Syscalls, Syscode, Trap, VM, abi::Ty, word,
};

use crate::{
    gc::{Gc, ShapeTable},
    library::{Libraries, give, shapes},
    types::{HexType, signature},
};

extern crate self as hex_runtime;

pub mod builtins;
pub mod call;
pub mod gc;
pub mod library;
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
/// Abort code for allocating, from a syscall handler or a native, a type no library has a
/// shape for.
pub const ABORT_NO_SHAPE: u8 = 3;

/// Where the program's output goes: given the bytes of each `write`.
pub type Output = Box<dyn FnMut(&[u8])>;

#[derive(thiserror::Error, Debug)]
pub enum Error {
    #[error(transparent)]
    Vm(#[from] hex_vm::Error),
    /// Memory is too small for the heap, or the collector's metadata in memory is inconsistent.
    #[error("collector: {0}")]
    Gc(#[from] Trap),
    /// The module set was linked against libraries that give syscodes other meanings than
    /// these.
    #[error("the program was linked against other libraries than the runtime's")]
    LibrariesMismatch,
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
    /// A syscall's handler suspended the run with this value; [`Runtime::resume`] goes on.
    #[error("the program is suspended in a syscall, with {0}")]
    Suspended(u64),
    /// [`Runtime::resume`] was called with no suspended syscall.
    #[error("no syscall is suspended")]
    NotSuspended,
    /// [`Runtime::resume`] was given a result of another type than the syscall's.
    #[error("the result given to a suspended syscall is not of its type")]
    ResumeType,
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

/// Where a suspended syscall's result goes: the register its window starts at, and the
/// type the handler gives.
#[derive(Clone, Copy)]
pub struct Suspension {
    value: u64,
    window: usize,
    result: &'static Ty<'static>,
}

/// The syscalls the program can make, by syscode: the runtime's own, then the libraries'.
struct Host<'h, S> {
    libraries: &'h Libraries<S>,
    state: &'h mut S,
    output: &'h mut Output,
}

impl<S> hex_vm::Host for Host<'_, S> {
    type Suspend = Suspension;

    fn syscall(&mut self, code: Syscode, ctx: Ctx) -> Result<Flow<Suspension>, hex_vm::Error> {
        let Some(entry) = self.libraries.syscalls.get(usize::from(code)) else {
            return Err(hex_vm::Error::UnknownSys(code));
        };
        let (window, narg, nret) = (ctx.arg_base(), ctx.nargs(), ctx.nrets());
        let Ctx { regs, mem, .. } = ctx;
        let answer = (entry.handler)(self.state, self.output, Ctx::new(regs, &mut *mem, window, narg, nret));
        // A collection during the handler may have found dead resources.
        if let Err(trap) = self.libraries.release(self.state, mem) {
            return Ok(Flow::Trap(trap));
        }
        Ok(match answer {
            Ok(None) => Flow::Continue,
            Ok(Some(value)) => Flow::Suspend(Suspension { value, window, result: entry.result }),
            Err(trap) => Flow::Trap(trap),
        })
    }
}

pub struct Runtime<'m, S = ()> {
    program: ModuleSet<'m>,
    vm: VM<Box<[word]>, Box<[Frame]>, u64>,
    memory: Box<[u8]>,
    /// Budget units each `run` gets before the loop checks for a requested cycle.
    slice: u64,
    /// The installed libraries, whose syscalls the runtime dispatches.
    libraries: &'m Libraries<S>,
    /// Where `core::runtime::write` sends the program's output.
    output: Output,
    /// The syscall the run is suspended in, if any.
    suspended: Option<Suspension>,
    /// Where the last [`Runtime::call`]'s result goes when it is passed in memory.
    call_result: Option<u64>,
}

impl<'m, S> Runtime<'m, S> {
    /// Lays out memory for `program`: its static data, then the libraries' shape table, then
    /// the collector and its heap, then the shadow stack, taken from the heap. The heap
    /// persists across calls. `shapes` are the program's; `libraries` are the ones the
    /// program was compiled and linked with.
    pub fn new(
        program: ModuleSet<'m>,
        config: Config,
        shapes: &ShapeTable,
        libraries: &'m Libraries<S>,
    ) -> Result<Self, Error> {
        if program.host() != libraries.fingerprint() {
            return Err(Error::LibrariesMismatch);
        }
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

        // The libraries' shapes follow the program's, and the table that finds them lies
        // between the static data and the collector. Fits in memory, and so in usize: checked
        // by `load_data`.
        let mut shapes = shapes.clone();
        let table = shapes::encode(&shapes::add(&mut shapes, &libraries.types));
        let table_at = gc::RESERVED.max(program.data_end() as usize).next_multiple_of(8);
        let table_end = table_at + table.len();
        memory
            .get_mut(table_at..table_end)
            .ok_or(Trap::Abort(ABORT_OOM))?
            .copy_from_slice(&table);
        let mut gc = Gc::init(&mut memory, table_end, &shapes.encode(), &config.gc)?;
        let stack = gc.alloc_stack(config.stack_size)?.ok_or(Trap::Abort(ABORT_OOM))?;
        gc.set_stack(stack, stack.hi)?;
        let at = shapes::ADDR_LIBRARY_SHAPES;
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
            libraries,
            // Output is discarded until the embedder directs it.
            output: Box::new(|_| {}),
            suspended: None,
            call_result: None,
        })
    }

    /// Directs the program's output, such as `@print`'s text, to `output`.
    pub fn set_output(&mut self, output: Output) {
        self.output = output;
    }

    /// Calls function `func` of module `module` with `args`, lending it `state`, and runs it
    /// until it finishes, when its results are in [`Runtime::results`], or a syscall
    /// suspends it, which is [`Error::Suspended`].
    pub fn execute(&mut self, state: &mut S, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        // Each call starts with an empty shadow stack, whatever a trapped call left behind.
        let mut gc = Gc::open(&mut self.memory)?;
        let stack = gc.stack()?;
        gc.set_stack(stack, stack.hi)?;
        self.run(state, module, func, args)
    }

    /// Gives the suspended syscall its result, `result`, and goes on running, lending it
    /// `state`, as [`Runtime::execute`] does. A function called with [`Runtime::call`] gives
    /// its result through [`Runtime::result`] once it finishes.
    pub fn resume<T: HexType>(&mut self, state: &mut S, result: T) -> Result<(), Error> {
        let suspension = self.suspended.take().ok_or(Error::NotSuspended)?;
        if const { signature(&[], T::TY) } != signature(&[], suspension.result) {
            self.suspended = Some(suspension);
            return Err(Error::ResumeType);
        }
        give(&result, &mut self.vm.registers, suspension.window, &mut self.memory).map_err(Error::Trapped)?;
        self.drive(state)
    }

    /// Runs function `func` of module `module` with `args`, on the shadow stack as it is.
    fn run(&mut self, state: &mut S, module: ModuleId, func: FunctionId, args: &[word]) -> Result<(), Error> {
        self.suspended = None;
        self.vm.set_entry(self.program, module, func, args)?;
        self.drive(state)
    }

    /// Runs the program from where it stands, in budget slices, starting requested
    /// collection cycles between them, until it finishes, traps or suspends.
    fn drive(&mut self, state: &mut S) -> Result<(), Error> {
        let program = self.program;
        let mut host = Host {
            libraries: self.libraries,
            state,
            output: &mut self.output,
        };
        let outcome = loop {
            self.vm.set_budget(self.slice);
            match hex_vm::run(self.vm.runner(), program, &mut host, &mut self.memory)? {
                RunOutcome::Completed => break Ok(()),
                RunOutcome::OutOfBudget => {
                    let mut gc = Gc::open(&mut self.memory)?;
                    start_requested_cycle(&mut gc, &self.vm.registers)?;
                }
                RunOutcome::Trapped(trap) => break Err(Error::Trapped(trap)),
                RunOutcome::Suspended(suspension) => {
                    self.suspended = Some(suspension);
                    break Err(Error::Suspended(suspension.value));
                }
            }
        };
        // Natives' allocations may have found dead resources since the last handler.
        self.libraries.release(host.state, &mut self.memory)?;
        outcome
    }

    /// Ends the runtime: collects with no roots, so every resource still open is found
    /// dead, and runs their finalizers, lending them `state`.
    pub fn shutdown(mut self, state: &mut S) -> Result<(), Error> {
        let mut gc = Gc::open(&mut self.memory)?;
        gc.finish()?;
        gc.begin_cycle()?;
        gc.finish()?;
        self.libraries.release(state, &mut self.memory)?;
        Ok(())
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
