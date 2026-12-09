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
//! Handlers and natives see that state and VM memory, never the runtime itself. `S`
//! implements [`State`]: it names what a handler suspends the run with, and it is where the
//! program's output goes, the runtime's own `write` syscall giving it the bytes.
//!
//! The register file, the frame stack and VM memory are the runtime's storage, `R`, `F` and
//! `M`, any slabs that lend `&mut [_]` (`Box`, arrays, borrowed slices), as the VM's own
//! are. [`Runtime::new`] allocates boxes; [`Runtime::with_storage`] takes the embedder's,
//! so nothing is allocated on targets without a heap allocator to spare.
//! [`Runtime::function`] and [`Runtime::call`] call a Hexlang function with Rust values,
//! giving a [`Run`]: the function's result, or the value a handler suspended the call with,
//! after which [`Runtime::resume`] gives the handler's syscall its result and goes on.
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
    call::Calling,
    gc::{Gc, ShapeTable},
    library::{Libraries, give, shapes},
    types::{HexType, signature},
};

extern crate self as hex_runtime;

pub mod builtins;
pub mod call;
pub mod gc;
pub mod library;
#[cfg(feature = "fuzz")]
pub mod probe;
pub mod text;
pub mod types;

pub use call::HexFn;
pub use hex_vm as vm;

#[cfg(test)]
mod tests;

/// The trap for running out of memory: the language's trap code 5, the one
/// compiled code raises after a full collection fails (spec 12.1), so a
/// host sees one code wherever the heap fills. Host trap code 1, which meant
/// this before, is retired and never reused.
pub const OUT_OF_MEMORY: Trap = Trap::UncaughtThrow(5);
/// Host trap code for a value from the VM that is not valid for its Rust type.
pub const HOST_INVALID: u8 = 2;
/// Host trap code for allocating, from a syscall handler or a native, a type no library has
/// a shape for.
pub const HOST_NO_SHAPE: u8 = 3;

/// The embedder's state, which the runtime lends syscall handlers: what a handler that
/// stops the run suspends it with, and where the program's output goes. The runtime's own
/// `write` syscall gives `write` the bytes of each `@print`; the default discards them.
pub trait State {
    /// What a syscall's handler suspends the run with, which [`Runtime::call`] gives the
    /// embedder; `!` for a state whose handlers never suspend.
    type Suspend;

    fn write(&mut self, bytes: &[u8]) {
        let _ = bytes;
    }
}

/// No state, and output discarded.
impl State for () {
    type Suspend = !;
}

/// Output kept, for reading once the program stops.
impl State for Vec<u8> {
    type Suspend = !;

    fn write(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

/// No state, and output to the process's standard output.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stdout;

impl State for Stdout {
    type Suspend = !;

    fn write(&mut self, bytes: &[u8]) {
        use std::io::Write;
        // Output that cannot be written, such as into a closed pipe, is dropped: the program
        // keeps running and has nowhere to be told.
        let _ = std::io::stdout().write_all(bytes);
    }
}

#[derive(thiserror::Error, Debug)]
pub enum Error {
    #[error(transparent)]
    Vm(#[from] hex_vm::Error),
    /// Memory is too small for the runtime's heap and stack.
    #[error("memory cannot hold the runtime: {0}")]
    Setup(Trap),
    /// The program's object shapes cannot be loaded: a compiler's bug, or an object too large
    /// for this runtime.
    #[error("the program's object shapes cannot be loaded: {0:?}")]
    Shapes(gc::ShapeError),
    /// The module set was linked against libraries that give syscodes other meanings than
    /// these.
    #[error("the program was linked against other libraries than the runtime's")]
    LibrariesMismatch,
    /// The module set places static data inside the runtime's reserved low memory.
    #[error("static data starts at {0}, inside the runtime's reserved low memory")]
    DataInReserved(word),
    /// The program trapped and no handler caught it, or the runtime trapped on its behalf,
    /// such as on collector metadata the program's unsafe code overwrote.
    #[error("program trapped: {0}")]
    Trapped(#[from] Trap),
    /// No module of that name exports a function of that name.
    #[error("`{module}` exports no `{name}`")]
    NoFunction { module: String, name: String },
    /// The function's Hexlang types are not the Rust types asked for.
    #[error("`{module}::{name}` does not have the signature asked for")]
    Signature { module: String, name: String },
    /// [`Runtime::resume`] was called with no suspended syscall, or for another call than
    /// the suspended one.
    #[error("no syscall of this call is suspended")]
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

/// A syscall's handler stopping the run: the value it suspends with, and where its result
/// goes, the register its window starts at, with the type the handler gives.
struct Suspension<X> {
    value: X,
    pending: Pending,
}

/// Where a suspended syscall's result goes once [`Runtime::resume`] gives it.
#[derive(Clone, Copy)]
struct Pending {
    window: usize,
    result: &'static Ty<'static>,
}

/// How a run of the program stopped short of an error: it finished with the value `T`, or
/// a syscall's handler suspended it with the value `X`, the state's `Suspend`, and
/// [`Runtime::resume`] goes on once the embedder has the syscall's result.
#[must_use = "a run may be suspended rather than finished"]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run<T, X> {
    Finished(T),
    Suspended(X),
}

impl<T> Run<T, !> {
    /// The value of a run that cannot suspend.
    pub fn value(self) -> T {
        match self {
            Run::Finished(value) => value,
            Run::Suspended(never) => never,
        }
    }
}

impl<T, X> Run<T, X> {
    /// The value, if the run finished.
    pub fn finished(self) -> Option<T> {
        match self {
            Run::Finished(value) => Some(value),
            Run::Suspended(_) => None,
        }
    }
}

/// The syscalls the program can make, by syscode: the runtime's own, then the libraries'.
struct Host<'h, S: State> {
    libraries: &'h Libraries<S>,
    state: &'h mut S,
}

impl<S: State> hex_vm::Host for Host<'_, S> {
    type Suspend = Suspension<S::Suspend>;

    fn syscall(&mut self, code: Syscode, mut ctx: Ctx) -> Result<Flow<Self::Suspend>, hex_vm::Error> {
        let Some(entry) = self.libraries.syscalls.get(usize::from(code)) else {
            return Err(hex_vm::Error::UnknownSys(code));
        };
        let window = ctx.arg_base();
        let flow = (entry.handler)(self.state, ctx.reborrow());
        // A collection during the handler may have found dead resources.
        if let Err(trap) = self.libraries.release(self.state, ctx.memory()) {
            return Ok(Flow::Trap(trap));
        }
        Ok(match flow {
            Flow::Continue => Flow::Continue,
            Flow::Suspend(value) => Flow::Suspend(Suspension {
                value,
                pending: Pending { window, result: entry.result },
            }),
            Flow::Trap(trap) => Flow::Trap(trap),
        })
    }
}

/// The storage a runtime's register file, frame stack and memory may be: a slab that lends
/// `&mut [T]`.
pub trait Slab<T>: AsRef<[T]> + AsMut<[T]> {}

impl<T, A: AsRef<[T]> + AsMut<[T]>> Slab<T> for A {}

pub struct Runtime<
    'm,
    S: State = (),
    R: Slab<word> = Box<[word]>,
    F: Slab<Frame> = Box<[Frame]>,
    M: Slab<u8> = Box<[u8]>,
> {
    program: ModuleSet<'m>,
    vm: VM<R, F, u64>,
    memory: M,
    /// Budget units each `run` gets before the loop checks for a requested cycle.
    slice: u64,
    /// The installed libraries, whose syscalls the runtime dispatches.
    libraries: &'m Libraries<S>,
    /// The syscall the run is suspended in, if any.
    suspended: Option<Pending>,
    /// The function [`Runtime::call`] is running, and where its result is.
    calling: Option<Calling>,
}

impl<'m, S: State> Runtime<'m, S> {
    /// A runtime with storage of `config`'s sizes, allocated; see [`Runtime::with_storage`].
    pub fn new(
        program: ModuleSet<'m>,
        config: Config,
        shapes: &[hex_link::Shape],
        libraries: &'m Libraries<S>,
    ) -> Result<Self, Error> {
        let registers = vec![0; config.registers].into_boxed_slice();
        let frames = vec![Frame::default(); config.registers].into_boxed_slice();
        // Zeroed by the allocator, which for a large block gets pages the system zeroes
        // only when they are first touched, so memory the program never reaches costs
        // nothing.
        let memory = vec![0; config.memory_size].into_boxed_slice();
        Runtime::from_zeroed(program, (registers, frames, memory), config, shapes, libraries)
    }
}

impl<'m, S: State, R: Slab<word>, F: Slab<Frame>, M: Slab<u8>> Runtime<'m, S, R, F, M> {
    /// Lays out `storage`'s memory for `program`: its static data, then the libraries' shape
    /// table, then the collector and its heap, then the shadow stack, taken from the heap.
    /// The heap persists across calls. `storage` is the register file, the frame stack and
    /// memory, whose lengths are their sizes; `config`'s sizes of those are not read.
    /// `shapes` are the program's, the shape table its modules were linked with; `libraries`
    /// are the ones the program was compiled and linked with.
    pub fn with_storage(
        program: ModuleSet<'m>,
        storage: (R, F, M),
        config: Config,
        shapes: &[hex_link::Shape],
        libraries: &'m Libraries<S>,
    ) -> Result<Self, Error> {
        let (registers, frames, mut memory) = storage;
        // Memory starts zeroed, as the collector and static data expect.
        memory.as_mut().fill(0);
        Runtime::from_zeroed(program, (registers, frames, memory), config, shapes, libraries)
    }

    /// `with_storage`, for memory that is already all zeros: `new`'s, fresh from the
    /// allocator, or the embedder's, once `with_storage` has cleared it.
    fn from_zeroed(
        program: ModuleSet<'m>,
        storage: (R, F, M),
        config: Config,
        shapes: &[hex_link::Shape],
        libraries: &'m Libraries<S>,
    ) -> Result<Self, Error> {
        if program.host() != libraries.fingerprint() {
            return Err(Error::LibrariesMismatch);
        }
        let (registers, frames, mut memory_slab) = storage;
        let memory = memory_slab.as_mut();

        // `Gc::init` clears the reserved words, so static data must lie above them. Data
        // ranges are laid out in module order, so checking the first module's base covers
        // them all.
        if !program.is_empty() {
            let base = program.data_base(0)?;
            if base < (gc::RESERVED as word) {
                return Err(Error::DataInReserved(base));
            }
        }
        program.load_data(&mut *memory)?;

        // The libraries' shapes follow the program's, and the table that finds them lies
        // between the static data and the collector. Fits in memory, and so in usize: checked
        // by `load_data`.
        let mut shapes = ShapeTable::of(shapes).map_err(Error::Shapes)?;
        let table = shapes::encode(&shapes::add(&mut shapes, &libraries.types));
        let table_at = gc::RESERVED.max(program.data_end() as usize).next_multiple_of(8);
        let table_end = table_at + table.len();
        memory
            .get_mut(table_at..table_end)
            .ok_or(Error::Setup(OUT_OF_MEMORY))?
            .copy_from_slice(&table);
        let mut gc = Gc::init(&mut *memory, table_end, &shapes.encode(), &config.gc).map_err(Error::Setup)?;
        let stack = gc
            .alloc_stack(config.stack_size)
            .map_err(Error::Setup)?
            .ok_or(Error::Setup(OUT_OF_MEMORY))?;
        gc.set_stack(stack, stack.hi).map_err(Error::Setup)?;
        let at = shapes::ADDR_LIBRARY_SHAPES;
        memory
            .get_mut(at..(at + 8))
            .ok_or(Error::Setup(OUT_OF_MEMORY))?
            .copy_from_slice(&(table_at as u64).to_le_bytes());

        Ok(Self {
            program,
            vm: VM::new(registers, frames, 0),
            memory: memory_slab,
            slice: config.slice,
            libraries,
            suspended: None,
            calling: None,
        })
    }

    /// Calls function `func` of module `module` with `args`, lending it `state`, and runs it
    /// until it finishes, when its results are in [`Runtime::results`], or a syscall
    /// suspends it, which [`Runtime::resume_execute`] goes on from.
    pub fn execute(
        &mut self,
        state: &mut S,
        module: ModuleId,
        func: FunctionId,
        args: &[word],
    ) -> Result<Run<(), S::Suspend>, Error> {
        self.calling = None;
        // Each call starts with an empty shadow stack, whatever a trapped call left behind.
        let mut gc = Gc::open(self.memory.as_mut())?;
        let stack = gc.stack()?;
        gc.set_stack(stack, stack.hi)?;
        self.run(state, module, func, args)
    }

    /// Gives the syscall that suspended a run [`Runtime::execute`] started its result,
    /// `result`, and goes on running, lending it `state`.
    pub fn resume_execute<T: HexType>(&mut self, state: &mut S, result: T) -> Result<Run<(), S::Suspend>, Error> {
        if self.calling.is_some() {
            return Err(Error::NotSuspended);
        }
        self.give_suspended(result)?;
        self.drive(state)
    }

    /// Writes `result` where the suspended syscall's result goes, once it is of the
    /// syscall's type.
    fn give_suspended<T: HexType>(&mut self, result: T) -> Result<(), Error> {
        let pending = self.suspended.ok_or(Error::NotSuspended)?;
        if const { signature(&[], T::TY) } != signature(&[], pending.result) {
            return Err(Error::ResumeType);
        }
        self.suspended = None;
        give(
            &result,
            self.vm.registers.as_mut(),
            pending.window,
            self.memory.as_mut(),
        )?;
        Ok(())
    }

    /// Runs function `func` of module `module` with `args`, on the shadow stack as it is.
    fn run(
        &mut self,
        state: &mut S,
        module: ModuleId,
        func: FunctionId,
        args: &[word],
    ) -> Result<Run<(), S::Suspend>, Error> {
        self.suspended = None;
        self.vm.set_entry(self.program, module, func, args)?;
        self.drive(state)
    }

    /// Runs the program from where it stands, in budget slices, starting requested
    /// collection cycles between them, until it finishes, traps or suspends.
    fn drive(&mut self, state: &mut S) -> Result<Run<(), S::Suspend>, Error> {
        let program = self.program;
        let mut host = Host { libraries: self.libraries, state };
        let outcome = loop {
            self.vm.set_budget(self.slice);
            match hex_vm::run(self.vm.runner(), program, &mut host, self.memory.as_mut())? {
                RunOutcome::Completed => break Ok(Run::Finished(())),
                RunOutcome::OutOfBudget => {
                    let mut gc = Gc::open(self.memory.as_mut())?;
                    start_requested_cycle(&mut gc, self.vm.registers.as_ref())?;
                }
                RunOutcome::Trapped(trap) => break Err(Error::Trapped(trap)),
                RunOutcome::Suspended(suspension) => {
                    self.suspended = Some(suspension.pending);
                    break Ok(Run::Suspended(suspension.value));
                }
            }
        };
        // Natives' allocations may have found dead resources since the last handler.
        self.libraries.release(host.state, self.memory.as_mut())?;
        outcome
    }

    /// Ends the runtime: collects with no roots, so every resource still open is found
    /// dead, and runs their finalizers, lending them `state`.
    pub fn shutdown(mut self, state: &mut S) -> Result<(), Error> {
        let mut gc = Gc::open(self.memory.as_mut())?;
        gc.finish()?;
        gc.begin_cycle()?;
        gc.finish()?;
        self.libraries.release(state, self.memory.as_mut())?;
        Ok(())
    }

    /// The first `n` registers: the results of the last completed [`Runtime::execute`], or
    /// `None` when the register file holds fewer.
    pub fn results(&self, n: usize) -> Option<&[word]> {
        self.vm.registers.as_ref().get(..n)
    }

    /// The collector, for statistics and idle-time steps.
    pub fn gc(&mut self) -> Result<Gc<'_>, Error> {
        Ok(Gc::open(self.memory.as_mut())?)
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
