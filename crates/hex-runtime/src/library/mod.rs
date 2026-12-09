//! Libraries: what an embedder installs to give programs syscalls and
//! natives (spec 12.3).
//!
//! A library is a Rust type implementing [`Library`], in two halves. Its
//! `PACKAGE` is its Hexlang package, the [`Source`] the compiler reads. Its
//! `bind` adds, through a [`Binder`] for that package, the handlers of its
//! syscalls and its natives, each under the path its declaration has in
//! the package, its resources, and the types they allocate.
//! [`Builder::build`] checks the packages and paths and gives
//! [`Libraries`]: the packages for the compiler, and the bindings the
//! program is linked against (`hex_link::Bindings`): the module of natives
//! the program imports from, the syscalls, the runtime's own first, each
//! with its position as its syscode, and the resources.
//!
//! ```text
//! fn read<S: State>(cx: &mut Context<S>, fd: i64, buf: SliceMut<u8>) -> Outcome<i64, S::Suspend>  // syscall
//! fn length(mem: &mut Memory, v: Vec2) -> Outcome<f32>                                            // native
//!
//! impl<S: State + AsMut<Files>> Library<S> for Io {
//!     const PACKAGE: Source = Source { name: "io", files: IO_FILES };   // io.hxl declares both
//!     fn bind(b: &mut Binder<S>) {
//!         b.syscall("io::read", syscall_fn!(read))        // #[syscall] pub fn read(...)
//!             .native("io::length", native_fn!(length));  // #[native] pub fn length(...)
//!     }
//! }
//! let libraries = Builder::new().with::<Io>().build()?;
//! ```
//!
//! A syscall's handler gets a `Context`: the embedder's state, lent for the
//! call, and VM memory. It runs through `SYSCALL` and the runtime's
//! dispatch. A native gets VM memory only, is called directly by the VM,
//! and never suspends. Both can allocate, and collect when the heap is
//! full.
//!
//! Both give back an [`Outcome`], as a Hexlang function would: the value
//! the call returns, a trap, which the program cannot recover from, or, for
//! a syscall, a suspension with a value of the state's `Suspend` type,
//! which stops the run until [`crate::Runtime::resume`] gives the call its
//! result. A failure the program should handle is part of the value, as an
//! optional or a union is in Hexlang. `hex_try!` takes the value of a step
//! that gives a `Result<T, Trap>` or an `Outcome`, and otherwise returns
//! its trap or suspension.
//!
//! Neither touches registers. The VM gives both the same `Ctx`: the
//! register file, memory and the call window. The glue around each
//! function, generated from its signature, reads the arguments out of the
//! window by the calling convention (`hex_vm::abi`), lends the register
//! file to `Memory` as the roots of a collection, and writes the result
//! back. Each function's signature tag is computed from its Rust types, so
//! linking fails when a Hexlang declaration does not match it.
//!
//! The glue is a plain function per Rust function, which the runtime's and
//! the VM's tables store as a `fn` pointer. `syscall_fn!` and `native_fn!`
//! make it: a closure that calls the Rust function by its path, so it
//! captures nothing and is a plain `fn`.
//!
//! A library may also make an opaque `#[resource]` struct of its package a
//! resource (spec 12.3), registered with `Binder::resource` and the
//! payload type naming it. Its handlers and natives open one with
//! `Memory::alloc_resource` and close it with `Memory::take_resource`; its
//! finalizer, `fn(&mut S, Owned<P>)`, runs with the embedder's state when the
//! collector finds a resource dead while open, outside any handler (see
//! `Runtime`).
//!
//! - `memory`: `Memory` and `Context`.
//! - `resource`: payloads, references to resources, and owned payloads.
//! - `shapes`: shapes for the objects these functions allocate.

pub mod memory;
pub mod resource;
pub mod shapes;

use hex_link::NATIVE;
use hex_vm::{
    Ctx, Export, Flow, FnType, Function, HandlerSpan, NativeFn, Parts, RawModule, SyscallInfo, Syscalls, Syscode, Trap,
    abi::{self, Ty},
    word,
};

pub use self::{
    memory::{Context, Elements, Memory},
    resource::{Owned, Resource, ResourceRef},
    shapes::LibraryTypes,
};
use crate::{
    State, builtins, gc,
    types::{Bytes, BytesMut, HexType, Words, WordsMut, signature, span, span_mut},
};

/// The glue a syscall's handler is called through, with the embedder's
/// state and the call.
pub(crate) type Handler<S> = fn(&mut S, Ctx<'_>) -> Flow<<S as State>::Suspend>;

/// What a native or a syscall gives back, as a Hexlang function would:
/// the value the call returns, a request to stop the run, which
/// [`crate::Runtime::resume`] later continues with the call's result, or a
/// trap, an error the program cannot recover from. A failure the program
/// should handle is a value, such as an optional or a union, as in
/// Hexlang. A native never suspends: its `X` is `!`.
#[must_use = "an outcome is what the call gives the program"]
#[derive(Clone, Copy, Debug)]
pub enum Outcome<T, X = !> {
    Continue(T),
    Suspend(X),
    Trap(Trap),
}

impl<T, X> From<Result<T, Trap>> for Outcome<T, X> {
    fn from(result: Result<T, Trap>) -> Self {
        match result {
            Ok(value) => Outcome::Continue(value),
            Err(trap) => Outcome::Trap(trap),
        }
    }
}

impl<T, X> From<Trap> for Outcome<T, X> {
    fn from(trap: Trap) -> Self {
        Outcome::Trap(trap)
    }
}

/// How a call stops short of its value: a suspension or a trap, which an
/// [`Outcome`] of any value type can carry on (`hex_try!`).
pub enum Stop<X> {
    Suspend(X),
    Trap(Trap),
}

impl<T, X> From<Stop<X>> for Outcome<T, X> {
    fn from(stop: Stop<X>) -> Self {
        match stop {
            Stop::Suspend(value) => Outcome::Suspend(value),
            Stop::Trap(trap) => Outcome::Trap(trap),
        }
    }
}

/// A step of a handler that gives a value or stops the call: a
/// `Result<T, Trap>`, such as `Memory`'s, or an [`Outcome`].
pub trait Step<T, X> {
    fn step(self) -> Result<T, Stop<X>>;
}

impl<T, X> Step<T, X> for Result<T, Trap> {
    fn step(self) -> Result<T, Stop<X>> {
        self.map_err(Stop::Trap)
    }
}

impl<T, X> Step<T, X> for Outcome<T, X> {
    fn step(self) -> Result<T, Stop<X>> {
        match self {
            Outcome::Continue(value) => Ok(value),
            Outcome::Suspend(value) => Err(Stop::Suspend(value)),
            Outcome::Trap(trap) => Err(Stop::Trap(trap)),
        }
    }
}

/// The value of a step of a handler returning an [`Outcome`], a
/// `Result<T, Trap>` or an `Outcome`; when the step stops, the handler
/// returns at once with the same suspension or trap, as `?` would.
#[macro_export]
macro_rules! hex_try {
    ($step:expr) => {
        match $crate::library::Step::step($step) {
            Ok(value) => value,
            Err(stop) => return $crate::library::Outcome::from(stop),
        }
    };
}

/// The registers a handler's window takes, counted from its types: its
/// arguments, after the result's address when the result is passed in
/// memory, and its result. Only ever evaluated as a constant
/// (`SyscallHandler::WINDOW`, `NativeHandler::WINDOW`), so a window past
/// 255 registers fails to compile; eight arguments of at most eight words
/// each, and the result's address, come nowhere near.
const fn window(params: &[Ty], result: &Ty) -> (u8, u8) {
    let result = abi::words(result);
    let mut narg: u32 = if result.is_none() { 1 } else { 0 };
    let mut index = 0;
    while index < params.len() {
        narg += match abi::words(&params[index]) {
            Some(words) => words as u32,
            None => 1,
        };
        index += 1;
    }
    assert!(narg <= 255, "a handler's arguments take at most 255 registers");
    let nret = match result {
        Some(words) => words,
        None => 0,
    };
    (narg as u8, nret)
}

/// A Rust function a syscall's handler can be made of: `fn(&mut
/// Context<S>, A, B, ...) -> Outcome<R, S::Suspend>`, for up to eight
/// arguments. `Args` tells the shapes apart; it is the tuple of the
/// argument types.
pub trait SyscallHandler<S: State, Args> {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);
    /// The registers the call's window takes for arguments and result.
    const WINDOW: (u8, u8) = window(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut LibraryTypes);

    /// Runs the handler on the call's window, writing its result there
    /// when it continues.
    fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Flow<S::Suspend>;
}

/// A Rust function a native can be made of: `fn(&mut Memory, A, B, ...) ->
/// Outcome<R>`, for up to eight arguments.
pub trait NativeHandler<Args>: Copy + 'static {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);
    /// The registers the call's window takes for arguments and result.
    const WINDOW: (u8, u8) = window(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut LibraryTypes);

    fn invoke(self, ctx: Ctx<'_>) -> Flow;
}

// The glue reads a call's arguments from, and writes its result to, the
// call's window without checking that each lies inside it: the window holds
// exactly the registers `WINDOW` counts from the handler's own types. A
// native's `Function` entry and a syscall's table entry carry those counts
// (`Builder::push_native`, `Builder::push_syscall`); linking matches them,
// with the signature tag, against the program's declarations, the VM's
// verifier matches each `SYSCALL`'s counts with its table entry, and the VM
// makes the call's `Ctx` only for a window inside the register file. A
// value passed in memory is another matter: its address comes from the
// program, so reading or writing it checks the address.

/// Where the arguments start: after the result's address when the result
/// is passed in memory.
fn first_arg<R: HexType>(base: usize) -> usize {
    base + usize::from(R::FORM.words.is_none())
}

/// The next argument, from register `at` on.
fn take<T: HexType>(registers: &[word], at: &mut usize, memory: &[u8]) -> Result<T, Trap> {
    let registers = Words::new(registers);
    let start = *at;
    match T::FORM.words {
        Some(count) => {
            *at += usize::from(count);
            registers.load(start)
        }
        None => {
            *at += 1;
            let addr = registers.word(start)?;
            T::read(Bytes::new(span(memory, addr, T::FORM.layout.size)?))
        }
    }
}

/// Puts the result of the call whose window starts at `base` where the
/// caller expects it: in the window, or at the address the caller passed
/// first.
pub(crate) fn give<R: HexType>(result: &R, registers: &mut [word], base: usize, memory: &mut [u8]) -> Result<(), Trap> {
    match R::FORM.words {
        Some(_) => WordsMut::new(registers).store(base, result),
        None => {
            let addr = Words::new(registers).word(base)?;
            result.write(BytesMut::new(span_mut(memory, addr, R::FORM.layout.size)?))
        }
    }
}

/// Checks, in debug builds, that the call's window is the one a handler's
/// types count (see above).
fn debug_window(ctx: &Ctx<'_>, window: (u8, u8)) {
    debug_assert_eq!(
        (ctx.nargs(), ctx.nrets()),
        window,
        "the call's window matches its handler's types"
    );
}

macro_rules! glue {
    ($($ty:ident),*) => {
        impl<S, R, F, $($ty),*> SyscallHandler<S, ($($ty,)*)> for F
        where
            S: State,
            F: Fn(&mut Context<S>, $($ty),*) -> Outcome<R, S::Suspend> + Copy,
            R: HexType,
            $($ty: HexType),*
        {
            const PARAMS: &'static [Ty<'static>] = &[$(*$ty::TY),*];
            const RESULT: &'static Ty<'static> = R::TY;

            fn reach(types: &mut LibraryTypes) {
                $($ty::reach(types);)*
                R::reach(types);
            }

            #[allow(unused_mut, unused_variables)]
            fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Flow<S::Suspend> {
                debug_window(&ctx, Self::WINDOW);
                let Parts { regs, window, mem } = ctx.into_parts();
                let mut at = first_arg::<R>(window.start);

                $(
                #[allow(non_snake_case)]
                let $ty: $ty = match take(regs, &mut at, mem) {
                    Ok(value) => value,
                    Err(trap) => return Flow::Trap(trap),
                };
                )*

                let outcome = {
                    let mut cx = Context { state, memory: Memory::new(mem, regs) };
                    self(&mut cx, $($ty),*)
                };
                match outcome {
                    Outcome::Continue(result) => match give(&result, regs, window.start, mem) {
                        Ok(()) => Flow::Continue,
                        Err(trap) => Flow::Trap(trap),
                    },
                    Outcome::Suspend(value) => Flow::Suspend(value),
                    Outcome::Trap(trap) => Flow::Trap(trap),
                }
            }
        }

        impl<R, F, $($ty),*> NativeHandler<($($ty,)*)> for F
        where
            F: Fn(&mut Memory, $($ty),*) -> Outcome<R> + Copy + 'static,
            R: HexType,
            $($ty: HexType),*
        {
            const PARAMS: &'static [Ty<'static>] = &[$(*$ty::TY),*];
            const RESULT: &'static Ty<'static> = R::TY;

            fn reach(types: &mut LibraryTypes) {
                $($ty::reach(types);)*
                R::reach(types);
            }

            #[allow(unused_mut, unused_variables)]
            fn invoke(self, ctx: Ctx<'_>) -> Flow {
                debug_window(&ctx, Self::WINDOW);
                let Parts { regs, window, mem } = ctx.into_parts();
                let mut at = first_arg::<R>(window.start);

                $(
                #[allow(non_snake_case)]
                let $ty: $ty = match take(regs, &mut at, mem) {
                    Ok(value) => value,
                    Err(trap) => return Flow::Trap(trap),
                };
                )*

                match self(&mut Memory::new(mem, regs), $($ty),*) {
                    Outcome::Continue(result) => match give(&result, regs, window.start, mem) {
                        Ok(()) => Flow::Continue,
                        Err(trap) => Flow::Trap(trap),
                    },
                    Outcome::Suspend(never) => never,
                    Outcome::Trap(trap) => Flow::Trap(trap),
                }
            }
        }
    };
}

glue!();
glue!(A);
glue!(A, B);
glue!(A, B, C);
glue!(A, B, C, D);
glue!(A, B, C, D, E);
glue!(A, B, C, D, E, G);
glue!(A, B, C, D, E, G, H);
glue!(A, B, C, D, E, G, H, I);

/// Runs the handler `f` on a syscall's context. `syscall_fn!` calls this
/// from the plain function it makes.
#[doc(hidden)]
pub fn run_syscall<S: State, A, F: SyscallHandler<S, A>>(f: F, state: &mut S, ctx: Ctx<'_>) -> Flow<S::Suspend> {
    f.invoke(state, ctx)
}

/// Runs the native `f` on the VM's native call. `native_fn!` calls this
/// from the plain function it makes.
#[doc(hidden)]
pub fn run_native<A, F: NativeHandler<A>>(f: F, ctx: Ctx<'_>) -> Flow {
    f.invoke(ctx)
}

/// A function's result type, its signature tag, the registers of its
/// window, and what adds the types it may allocate.
struct Sig {
    result: &'static Ty<'static>,
    tag: u64,
    narg: u8,
    nret: u8,
    reach: fn(&mut LibraryTypes),
}

/// A syscall's handler ready to add: the glue the runtime calls and the
/// handler's signature. Made by `syscall_fn!`.
pub struct SyscallGlue<S: State> {
    handler: Handler<S>,
    sig: Sig,
}

impl<S: State> SyscallGlue<S> {
    /// The glue `handler`, which calls `f`.
    #[doc(hidden)]
    pub fn new<A, F: SyscallHandler<S, A>>(_: F, handler: Handler<S>) -> Self {
        let sig = Sig {
            result: F::RESULT,
            tag: F::SIG,
            narg: F::WINDOW.0,
            nret: F::WINDOW.1,
            reach: F::reach,
        };
        SyscallGlue { handler, sig }
    }
}

/// A native ready to add: the plain function the VM calls and the native's
/// signature. Made by `native_fn!`.
pub struct NativeGlue {
    ptr: NativeFn,
    sig: Sig,
}

impl NativeGlue {
    /// The plain function the VM calls.
    #[cfg(test)]
    pub(crate) fn ptr(&self) -> NativeFn {
        self.ptr
    }

    /// The plain function `ptr`, which calls `f`.
    #[doc(hidden)]
    pub fn new<A, F: NativeHandler<A>>(_: F, ptr: NativeFn) -> Self {
        let sig = Sig {
            result: F::RESULT,
            tag: F::SIG,
            narg: F::WINDOW.0,
            nret: F::WINDOW.1,
            reach: F::reach,
        };
        NativeGlue { ptr, sig }
    }
}

/// The syscall handler made of the Rust function `f`, for
/// `Builder::syscall`. The glue is a closure that names `f` by its path and
/// captures nothing, so it is a plain `fn`.
#[macro_export]
macro_rules! syscall_fn {
    ($f:path) => {
        $crate::library::SyscallGlue::new($f, |state, ctx| $crate::library::run_syscall($f, state, ctx))
    };
}

/// The native made of the Rust function `f`, for `Builder::native`. The
/// glue is a closure that names `f` by its path and captures nothing, so it
/// is the plain `fn` the VM calls.
#[macro_export]
macro_rules! native_fn {
    ($f:path) => {
        $crate::library::NativeGlue::new($f, |ctx| $crate::library::run_native($f, ctx))
    };
}

/// A Rust function a resource's finalizer can be made of: `fn(&mut S,
/// Owned<P>)`, given the embedder's state and the payload of a resource found
/// dead while open, to release.
pub trait FinalizerHandler<S, P>: Copy + 'static {
    fn invoke(self, state: &mut S, payload: Owned<P>);
}

impl<S, P, F: Fn(&mut S, Owned<P>) + Copy + 'static> FinalizerHandler<S, P> for F {
    fn invoke(self, state: &mut S, payload: Owned<P>) {
        self(state, payload)
    }
}

/// The glue a finalizer is called through: the embedder's state and the
/// bytes of the released payload.
pub(crate) type Finalize<S> = fn(&mut S, &[u8]) -> Result<(), Trap>;

/// Runs the finalizer `f` on the payload whose bytes are `bytes`.
/// `finalizer_fn!` calls this from the plain function it makes.
#[doc(hidden)]
pub fn run_finalizer<S, P: Resource, F: FinalizerHandler<S, P>>(f: F, state: &mut S, bytes: &[u8]) -> Result<(), Trap> {
    let payload = Bytes::new(bytes).read::<P>(0)?;
    f.invoke(state, Owned::new(payload));
    Ok(())
}

/// A resource's finalizer ready to add: the glue the runtime calls, and the
/// payload's path, type and size. Made by `finalizer_fn!`.
pub struct FinalizerGlue<S> {
    finalize: Finalize<S>,
    path: &'static str,
    ty: &'static Ty<'static>,
    size: u64,
    /// Adds the resource's cells to the libraries' types, with the index of
    /// its finalizer.
    register: fn(&mut LibraryTypes, u32),
}

impl<S> FinalizerGlue<S> {
    /// The glue `finalize`, which calls `f` on a `P`.
    #[doc(hidden)]
    pub fn new<P: Resource, F: FinalizerHandler<S, P>>(_: F, finalize: Finalize<S>) -> Self {
        FinalizerGlue {
            finalize,
            path: P::PATH,
            ty: P::TY,
            size: P::FORM.layout.size,
            register: |types, index| types.resource::<P>(index),
        }
    }
}

/// The finalizer made of the Rust function `f`, `fn(&mut S, Owned<P>)`, for
/// `Binder::resource`.
#[macro_export]
macro_rules! finalizer_fn {
    ($f:path) => {
        $crate::library::FinalizerGlue::new($f, |state, bytes| $crate::library::run_finalizer($f, state, bytes))
    };
}

/// A resource and its finalizer, at its position among the libraries'
/// finalizers.
pub(crate) struct FinalizerEntry<S> {
    pub(crate) path: &'static str,
    /// The size of the resource's payload.
    pub(crate) size: u64,
    pub(crate) finalize: Finalize<S>,
}

/// A library: a Hexlang package, and the syscalls, natives and resources
/// its declarations name.
pub trait Library<S: State> {
    /// The library's Hexlang package.
    const PACKAGE: Source;

    /// Adds the handlers, natives, resources and allocated types of the
    /// package's declarations.
    fn bind(b: &mut Binder<'_, S>);
}

/// A library's Hexlang package: its name, and its files by path under its
/// own directory, the root file `name.hxl` first, as the compiler carries
/// `core`'s.
#[derive(Clone, Copy, Debug)]
pub struct Source {
    pub name: &'static str,
    pub files: &'static [(&'static str, &'static str)],
}

/// Why the libraries could not be built.
#[derive(thiserror::Error, Debug, Clone, PartialEq, Eq)]
pub enum LibraryError {
    #[error("the package `{0}` is added twice")]
    DuplicatePackage(&'static str),
    #[error("`{0}` is the name of a package the runtime keeps for itself")]
    ReservedPackage(&'static str),
    #[error("`{path}` is not a path in the package `{package}`")]
    OutsidePackage { package: &'static str, path: &'static str },
    #[error("`{0}` is added twice")]
    DuplicatePath(&'static str),
    #[error("the payload of the resource `{0}` holds heap addresses")]
    ResourceHoldsAddresses(&'static str),
    #[error("the libraries declare more than 65,536 syscalls")]
    TooManySyscalls,
    #[error("the libraries declare more than 65,536 natives")]
    TooManyNatives,
    #[error("the libraries declare more than 2^32 resources")]
    TooManyResources,
}

/// One syscall the runtime dispatches: its path, signature tag, register
/// counts and handler, and the type of its result, which resuming it must
/// give. Its syscode is its position among them.
pub(crate) struct SyscallEntry<S: State> {
    pub(crate) path: &'static str,
    tag: u64,
    pub(crate) narg: u8,
    pub(crate) nret: u8,
    pub(crate) handler: Handler<S>,
    pub(crate) result: &'static Ty<'static>,
}

/// Collects what libraries install. [`Builder::build`] checks it.
pub struct Builder<S: State> {
    packages: Vec<Source>,
    syscalls: Vec<SyscallEntry<S>>,
    finalizers: Vec<FinalizerEntry<S>>,
    functions: Vec<Function>,
    exports: Vec<Export<'static>>,
    types: LibraryTypes,
    /// The first failure: a package or path added twice, a reserved
    /// package, or a path outside its package.
    error: Option<LibraryError>,
}

impl<S: State> Default for Builder<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: State> Builder<S> {
    /// A builder holding the runtime's own syscalls and natives, which
    /// `core` declares (`builtins`), and no library. The runtime's `write`
    /// gives the program's output to the state, so the state must take it.
    pub fn new() -> Self {
        let mut b = Builder {
            packages: Vec::new(),
            syscalls: Vec::new(),
            finalizers: Vec::new(),
            functions: Vec::new(),
            exports: Vec::new(),
            types: LibraryTypes::default(),
            error: None,
        };
        builtins::install(&mut b);
        b
    }
}

impl<S: State> Builder<S> {
    /// Installs the library `L`: its package, then what it binds to the
    /// package's declarations.
    pub fn with<L: Library<S>>(mut self) -> Self {
        let source = L::PACKAGE;
        if (source.name == "core") || (source.name == NATIVE) {
            self.fail(LibraryError::ReservedPackage(source.name));
        } else if self.packages.iter().any(|package| package.name == source.name) {
            self.fail(LibraryError::DuplicatePackage(source.name));
        }
        self.packages.push(source);
        L::bind(&mut Binder { builder: &mut self, package: source.name });
        self
    }

    /// The libraries, once every package and path is known to be the
    /// library's own.
    pub fn build(self) -> Result<Libraries<S>, LibraryError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let fingerprint = fingerprint(&self.syscalls);
        Ok(Libraries {
            packages: self.packages,
            syscalls: self.syscalls,
            finalizers: self.finalizers,
            functions: self.functions,
            exports: self.exports,
            types: self.types,
            fingerprint,
        })
    }

    /// Adds the runtime's own syscall `path`, made of `glue`.
    pub(crate) fn push_syscall_glue(&mut self, path: &'static str, glue: SyscallGlue<S>) {
        (glue.sig.reach)(&mut self.types);
        self.push_syscall(path, &glue.sig, glue.handler);
    }

    /// Adds the runtime's own native `path`, made of `glue`.
    pub(crate) fn push_native_glue(&mut self, path: &'static str, glue: NativeGlue) {
        (glue.sig.reach)(&mut self.types);
        self.push_native(path, glue.ptr, &glue.sig);
    }

    /// Adds the syscall `path`, whose syscode is the next one.
    fn push_syscall(&mut self, path: &'static str, sig: &Sig, handler: Handler<S>) {
        self.claim(path);
        if self.syscalls.len() > usize::from(Syscode::MAX) {
            return self.fail(LibraryError::TooManySyscalls);
        }
        self.syscalls.push(SyscallEntry {
            path,
            tag: sig.tag,
            narg: sig.narg,
            nret: sig.nret,
            handler,
            result: sig.result,
        });
    }

    /// Adds the native `path` to the module of natives.
    fn push_native(&mut self, path: &'static str, ptr: NativeFn, sig: &Sig) {
        self.claim(path);
        let Ok(function) = u16::try_from(self.functions.len()) else {
            return self.fail(LibraryError::TooManyNatives);
        };
        self.functions.push(Function {
            ty: FnType::Native { ptr },
            narg: sig.narg,
            nret: sig.nret,
            nreg: sig.narg.max(sig.nret),
            handlers: HandlerSpan::default(),
        });
        self.exports.push(Export { name: path, func: function, sig: sig.tag });
    }

    /// Fails when `path` is already a syscall's, a native's or a resource's.
    fn claim(&mut self, path: &'static str) {
        let taken = self.syscalls.iter().any(|entry| entry.path == path)
            || self.exports.iter().any(|export| export.name == path)
            || self.finalizers.iter().any(|entry| entry.path == path);
        if taken {
            self.fail(LibraryError::DuplicatePath(path));
        }
    }

    /// Keeps the first failure.
    fn fail(&mut self, error: LibraryError) {
        if self.error.is_none() {
            self.error = Some(error);
        }
    }
}

/// Adds a library's syscalls, natives and resources, each by its path in
/// the library's package, such as `time::sleep`: the path its declaration
/// `#[syscall] fn sleep(ms: int);` in `time.hxl` has.
pub struct Binder<'b, S: State> {
    builder: &'b mut Builder<S>,
    package: &'static str,
}

impl<S: State> Binder<'_, S> {
    /// Adds the syscall `path`, answered by `glue`.
    pub fn syscall(&mut self, path: &'static str, glue: SyscallGlue<S>) -> &mut Self {
        if self.check(path) {
            (glue.sig.reach)(&mut self.builder.types);
            self.builder.push_syscall(path, &glue.sig, glue.handler);
        }
        self
    }

    /// Adds the native `path`.
    pub fn native(&mut self, path: &'static str, glue: NativeGlue) -> &mut Self {
        if self.check(path) {
            (glue.sig.reach)(&mut self.builder.types);
            self.builder.push_native(path, glue.ptr, &glue.sig);
        }
        self
    }

    /// Lets the library's handlers and natives allocate `T`, which no
    /// signature reaches.
    pub fn allocates<T: HexType>(&mut self) -> &mut Self {
        T::reach(&mut self.builder.types);
        self
    }

    /// Makes the `#[resource]` struct of the package that `glue`'s payload type names a
    /// resource, finalized by `glue`. The payload must hold no heap address.
    pub fn resource(&mut self, glue: FinalizerGlue<S>) -> &mut Self {
        let path = glue.path;
        if !self.check(path) {
            return self;
        }
        if shapes::holds_addresses(glue.ty) {
            self.builder.fail(LibraryError::ResourceHoldsAddresses(path));
            return self;
        }
        self.builder.claim(path);
        let Ok(index) = u32::try_from(self.builder.finalizers.len()) else {
            self.builder.fail(LibraryError::TooManyResources);
            return self;
        };
        (glue.register)(&mut self.builder.types, index);
        self.builder
            .finalizers
            .push(FinalizerEntry { path, size: glue.size, finalize: glue.finalize });
        self
    }

    /// Whether `path` is in the package, failing the build when it is not.
    fn check(&mut self, path: &'static str) -> bool {
        let inside = path
            .strip_prefix(self.package)
            .and_then(|rest| rest.strip_prefix("::"))
            .is_some_and(|rest| !rest.is_empty());
        if !inside {
            self.builder
                .fail(LibraryError::OutsidePackage { package: self.package, path });
        }
        inside
    }
}

/// The FNV-1a hash of every syscall's path, tag and counts, in syscode
/// order: equal for two builds that give every syscode the same meaning.
fn fingerprint<S: State>(syscalls: &[SyscallEntry<S>]) -> u64 {
    const PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut mix = |bytes: &[u8]| {
        for &byte in bytes {
            hash = (hash ^ u64::from(byte)).wrapping_mul(PRIME);
        }
    };
    for entry in syscalls {
        mix(entry.path.as_bytes());
        mix(&[0xff, entry.narg, entry.nret]);
        mix(&entry.tag.to_le_bytes());
    }
    hash
}

/// The installed libraries, checked: their packages, the module of
/// natives, the syscalls the runtime dispatches, the runtime's own first,
/// and the resources.
pub struct Libraries<S: State> {
    packages: Vec<Source>,
    pub(crate) syscalls: Vec<SyscallEntry<S>>,
    /// The resources' finalizers, by the index their `FINAL` shapes name.
    pub(crate) finalizers: Vec<FinalizerEntry<S>>,
    pub(crate) functions: Vec<Function>,
    pub(crate) exports: Vec<Export<'static>>,
    /// Every type the handlers' and natives' signatures reach, and every
    /// type named by `allocates`, for their shapes.
    pub(crate) types: LibraryTypes,
    fingerprint: u64,
}

impl<S: State> Libraries<S> {
    /// The runtime's own functions, with no library.
    pub fn runtime() -> Result<Self, LibraryError> {
        Builder::new().build()
    }
}

impl<S: State> Libraries<S> {
    /// The libraries' Hexlang packages, which the compiler makes visible to
    /// every package of the program.
    pub fn packages(&self) -> &[Source] {
        &self.packages
    }

    /// Runs the finalizer of each resource on the release list in `memory`, lending each
    /// `state` and the payload of its cell, which the collector frees afterwards.
    pub(crate) fn release(&self, state: &mut S, memory: &mut [u8]) -> Result<(), Trap> {
        while crate::gc::release_pending(memory)? {
            let Some((cell, index)) = crate::gc::Gc::open(memory)?.take_released()? else { break };
            let entry = self.finalizers.get(index as usize).ok_or(Trap::MemoryOOB)?;
            let payload = cell + (crate::gc::RES_PAYLOAD as u64);
            (entry.finalize)(state, span(memory, payload, entry.size)?)?;
        }
        Ok(())
    }
}

/// What a program is linked against: the natives, the resources, and the
/// memory the runtime keeps below the program's static data.
impl<S: State> hex_link::Bindings for Libraries<S> {
    fn natives(&self) -> RawModule<'_> {
        RawModule {
            name: NATIVE,
            instructions: &[],
            functions: &self.functions,
            handlers: &[],
            imports: &[],
            exports: &self.exports,
            syscalls: &[],
            data: &[],
            relocations: &[],
        }
    }

    fn resources(&self) -> impl Iterator<Item = &str> {
        self.finalizers.iter().map(|entry| entry.path)
    }

    fn data_start(&self) -> word {
        gc::RESERVED as word
    }
}

/// Syscalls by path, each with its position as its syscode.
impl<S: State> Syscalls for Libraries<S> {
    fn find(&self, name: &str) -> Option<SyscallInfo> {
        let code = self.syscalls.iter().position(|entry| entry.path == name)?;
        let entry = &self.syscalls[code];
        Some(SyscallInfo {
            // Below `Syscode::MAX + 1` entries: checked by `push_syscall`.
            code: code as Syscode,
            sig: entry.tag,
            narg: entry.narg,
            nret: entry.nret,
        })
    }

    fn fingerprint(&self) -> u64 {
        self.fingerprint
    }
}
