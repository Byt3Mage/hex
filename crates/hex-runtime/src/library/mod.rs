//! Libraries: what an embedder installs to give programs syscalls and
//! natives (spec 12.3).
//!
//! A library is a Rust type implementing [`Library`]. Its `install` adds,
//! to a [`Builder`], its Hexlang package, and through the package the
//! handlers of its syscalls and its natives, each under the path its
//! declaration has in the package, and the types they allocate.
//! [`Builder::build`] checks the packages and paths and gives
//! [`Libraries`]: the packages for the compiler, the module `native` the
//! program links its natives from, and the syscalls, the runtime's own
//! first, each with its position as its syscode.
//!
//! ```text
//! fn read(cx: &mut Context<S>, fd: i64, buf: SliceMut<u8>) -> Result<i64, Trap>   // syscall
//! fn length(mem: &mut Memory, v: Vec2) -> Result<f32, Trap>                         // native
//!
//! impl<S: AsMut<Files>> Library<S> for Io {
//!     fn install(b: &mut Builder<S>) {
//!         b.package("io", IO_FILES)                       // io.hxl declares both
//!             .syscall("io::read", syscall_fn!(read))     // #[syscall] pub fn read(...)
//!             .native("io::length", native_fn!(length));  // #[native] pub fn length(...)
//!     }
//! }
//! let libraries = Builder::new().with::<Io>().build()?;
//! ```
//!
//! A syscall's handler gets a `Context`: the embedder's state, lent for the
//! call, and VM memory. It runs through `SYSCALL` and the runtime's
//! dispatch, and may stop the run by returning [`Reply::Suspend`]. A native
//! gets VM memory only, is called directly by the VM, and never suspends.
//! Both can allocate, and collect when the heap is full.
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
//! resource (spec 12.3), registered with `PackageBuilder::resource` and the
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

use hex_vm::{
    Ctx, Export, FnType, Function, HandlerSpan, Module, NativeFn, RawModule, SyscallInfo, Syscalls, Syscode, Trap,
    VerifyError,
    abi::{self, Ty},
    word,
};

pub use self::{
    memory::{Context, Elements, Memory},
    resource::{Owned, Resource, ResourceRef},
    shapes::LibraryTypes,
};
use crate::{
    Output, builtins,
    types::{HexType, signature, span, span_mut},
};

/// The module natives are linked from.
pub const NATIVE_MODULE: &str = "native";

/// The glue a syscall's handler is called through, with the embedder's
/// state, the program's output and the call: `Ok(Some(value))` when it
/// suspends the run with `value`. Only the runtime's own `write` uses the
/// output.
pub(crate) type Handler<S> = fn(&mut S, &mut Output, Ctx<'_>) -> Result<Option<u64>, Trap>;

/// What a syscall's handler gives back: its result, or a request to stop
/// the run, which [`crate::Runtime::resume`] later continues with the
/// result.
pub enum Reply<R> {
    Done(R),
    Suspend(u64),
}

/// The result of a syscall's handler: a plain value, which finishes the
/// call, or a [`Reply`], which may suspend it. `Result` is the type the
/// syscall gives the program either way.
pub trait Answer {
    type Result: HexType;

    /// The value to give the program now, or the value to suspend with.
    fn split(self) -> Result<Self::Result, u64>;
}

impl<R: HexType> Answer for R {
    type Result = R;

    fn split(self) -> Result<R, u64> {
        Ok(self)
    }
}

impl<R: HexType> Answer for Reply<R> {
    type Result = R;

    fn split(self) -> Result<R, u64> {
        match self {
            Reply::Done(result) => Ok(result),
            Reply::Suspend(value) => Err(value),
        }
    }
}

/// A Rust function a syscall's handler can be made of: `fn(&mut
/// Context<S>, A, B, ...) -> Result<O, Trap>`, where `O` is a value or a
/// [`Reply`], for up to eight arguments. `Args` tells the shapes apart; it
/// is the tuple of the argument types.
pub trait SyscallHandler<S, Args> {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut LibraryTypes);

    /// Runs the handler on the call's window: `Ok(Some(value))` when it
    /// suspends the run with `value`, leaving the result to be given later.
    fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Result<Option<u64>, Trap>;
}

/// A Rust function a native can be made of: `fn(&mut Memory, A, B, ...) ->
/// Result<R, Trap>`, for up to eight arguments.
pub trait NativeHandler<Args>: Copy + 'static {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut LibraryTypes);

    fn invoke(self, ctx: Ctx<'_>) -> Result<(), Trap>;
}

/// Where the arguments start: after the result's address when the result
/// is passed in memory.
fn first_arg<R: HexType>(base: usize) -> usize {
    base + usize::from(R::FORM.words.is_none())
}

/// The next argument, from register `at` on.
fn take<T: HexType>(registers: &[word], at: &mut usize, memory: &[u8]) -> Result<T, Trap> {
    match T::FORM.words {
        Some(count) => {
            let count = usize::from(count);
            let words = registers.get(*at..(*at + count)).ok_or(Trap::MemoryOOB)?;
            *at += count;
            T::load(words)
        }
        None => {
            let addr = *registers.get(*at).ok_or(Trap::MemoryOOB)?;
            *at += 1;
            T::read(span(memory, addr, T::FORM.layout.size)?)
        }
    }
}

/// Puts the result of the call whose window starts at `base` where the
/// caller expects it: in the window, or at the address the caller passed
/// first.
pub(crate) fn give<R: HexType>(result: &R, registers: &mut [word], base: usize, memory: &mut [u8]) -> Result<(), Trap> {
    match R::FORM.words {
        Some(count) => {
            let window = registers
                .get_mut(base..(base + usize::from(count)))
                .ok_or(Trap::MemoryOOB)?;
            result.store(window);
        }
        None => {
            let addr = *registers.get(base).ok_or(Trap::MemoryOOB)?;
            result.write(span_mut(memory, addr, R::FORM.layout.size)?);
        }
    }
    Ok(())
}

macro_rules! glue {
    ($($ty:ident),*) => {
        impl<S, O, F, $($ty),*> SyscallHandler<S, ($($ty,)*)> for F
        where
            F: Fn(&mut Context<S>, $($ty),*) -> Result<O, Trap> + Copy + 'static,
            O: Answer,
            $($ty: HexType),*
        {
            const PARAMS: &'static [Ty<'static>] = &[$(*$ty::TY),*];
            const RESULT: &'static Ty<'static> = O::Result::TY;

            fn reach(types: &mut LibraryTypes) {
                $($ty::reach(types);)*
                O::Result::reach(types);
            }

            #[allow(unused_mut, unused_variables)]
            fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Result<Option<u64>, Trap> {
                let base = ctx.arg_base();
                let Ctx { regs, mem, .. } = ctx;
                let mut at = first_arg::<O::Result>(base);

                $(
                #[allow(non_snake_case)]
                let $ty: $ty = take(regs, &mut at, mem)?;
                )*

                let answer = {
                    let mut cx = Context { state, memory: Memory::new(mem, regs) };
                    self(&mut cx, $($ty),*)?
                };
                match answer.split() {
                    Ok(result) => give(&result, regs, base, mem).map(|()| None),
                    Err(value) => Ok(Some(value)),
                }
            }
        }

        impl<R, F, $($ty),*> NativeHandler<($($ty,)*)> for F
        where
            F: Fn(&mut Memory, $($ty),*) -> Result<R, Trap> + Copy + 'static,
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
            fn invoke(self, ctx: Ctx<'_>) -> Result<(), Trap> {
                let base = ctx.arg_base();
                let Ctx { regs, mem, .. } = ctx;
                let mut at = first_arg::<R>(base);

                $(
                #[allow(non_snake_case)]
                let $ty: $ty = take(regs, &mut at, mem)?;
                )*

                let result = self(&mut Memory::new(mem, regs), $($ty),*)?;
                give(&result, regs, base, mem)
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
pub fn run_syscall<S, A, F: SyscallHandler<S, A>>(f: F, state: &mut S, ctx: Ctx<'_>) -> Result<Option<u64>, Trap> {
    f.invoke(state, ctx)
}

/// Runs the native `f` on the VM's native call. `native_fn!` calls this
/// from the plain function it makes.
#[doc(hidden)]
pub fn run_native<A, F: NativeHandler<A>>(f: F, ctx: Ctx<'_>) -> hex_vm::Flow {
    match f.invoke(ctx) {
        Ok(()) => hex_vm::Flow::Continue,
        Err(trap) => hex_vm::Flow::Trap(trap),
    }
}

/// A function's parameter and result types, its signature tag, and what
/// adds the types it may allocate.
struct Sig {
    params: &'static [Ty<'static>],
    result: &'static Ty<'static>,
    tag: u64,
    reach: fn(&mut LibraryTypes),
}

/// A syscall's handler ready to add: the glue the runtime calls and the
/// handler's signature. Made by `syscall_fn!`.
pub struct SyscallGlue<S> {
    handler: Handler<S>,
    sig: Sig,
}

impl<S> SyscallGlue<S> {
    /// The glue `handler`, which calls `f`.
    #[doc(hidden)]
    pub fn new<A, F: SyscallHandler<S, A>>(_: F, handler: Handler<S>) -> Self {
        let sig = Sig {
            params: F::PARAMS,
            result: F::RESULT,
            tag: F::SIG,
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
    /// The plain function `ptr`, which calls `f`.
    #[doc(hidden)]
    pub fn new<A, F: NativeHandler<A>>(_: F, ptr: NativeFn) -> Self {
        let sig = Sig {
            params: F::PARAMS,
            result: F::RESULT,
            tag: F::SIG,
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
        $crate::library::SyscallGlue::new($f, |state, _, ctx| $crate::library::run_syscall($f, state, ctx))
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
    let payload = P::read(bytes)?;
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
/// `PackageBuilder::resource`.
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

/// A library: a Hexlang package, and the syscalls and natives its
/// declarations name.
pub trait Library<S> {
    /// Adds the library's package, with its handlers, natives and allocated
    /// types.
    fn install(b: &mut Builder<S>);
}

/// A library's Hexlang package: its name, and its files by path under its
/// own directory, the root file `name.hxl` first, as the compiler carries
/// `core`'s.
#[derive(Clone, Copy, Debug)]
pub struct Package {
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
}

/// One syscall the runtime dispatches: its path, signature tag, register
/// counts and handler, and the type of its result, which resuming it must
/// give. Its syscode is its position among them.
pub(crate) struct SyscallEntry<S> {
    path: &'static str,
    tag: u64,
    narg: u8,
    nret: u8,
    pub(crate) handler: Handler<S>,
    pub(crate) result: &'static Ty<'static>,
}

/// Collects what libraries install. [`Builder::build`] checks it.
pub struct Builder<S> {
    packages: Vec<Package>,
    syscalls: Vec<SyscallEntry<S>>,
    finalizers: Vec<FinalizerEntry<S>>,
    functions: Vec<Function>,
    exports: Vec<Export<'static>>,
    types: LibraryTypes,
    /// The first failure: a package or path added twice, a reserved
    /// package, or a path outside its package.
    error: Option<LibraryError>,
}

impl<S> Default for Builder<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S> Builder<S> {
    /// A builder holding the runtime's own syscalls and natives, which
    /// `core` declares (`builtins`), and no library.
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

    /// Installs the library `L`.
    pub fn with<L: Library<S>>(mut self) -> Self {
        L::install(&mut self);
        self
    }

    /// Adds a library's Hexlang package, whose syscalls and natives are
    /// then added through the [`PackageBuilder`] given back.
    pub fn package(
        &mut self,
        name: &'static str,
        files: &'static [(&'static str, &'static str)],
    ) -> PackageBuilder<'_, S> {
        if (name == "core") || (name == NATIVE_MODULE) {
            self.fail(LibraryError::ReservedPackage(name));
        } else if self.packages.iter().any(|package| package.name == name) {
            self.fail(LibraryError::DuplicatePackage(name));
        }
        self.packages.push(Package { name, files });
        PackageBuilder { builder: self, package: name }
    }

    /// Lets the library's handlers and natives allocate `T`, which no
    /// signature reaches.
    pub fn allocates<T: HexType>(&mut self) {
        T::reach(&mut self.types);
    }

    /// The libraries, once every package and path is known to be the
    /// library's own.
    pub fn build(self) -> Result<Libraries<S>, LibraryError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        assert!(
            self.syscalls.len() <= (usize::from(Syscode::MAX) + 1),
            "the libraries declare more syscalls than there are syscodes"
        );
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

    /// Adds the syscall `path`, whose syscode is the next one.
    pub(crate) fn push_syscall(
        &mut self,
        path: &'static str,
        params: &'static [Ty<'static>],
        result: &'static Ty<'static>,
        tag: u64,
        handler: Handler<S>,
    ) {
        self.claim(path);
        let (narg, nret) = window(path, params, result);
        self.syscalls
            .push(SyscallEntry { path, tag, narg, nret, handler, result });
    }

    /// Adds the native `path` to the module `native`.
    pub(crate) fn push_native(&mut self, path: &'static str, ptr: NativeFn, params: &[Ty], result: &Ty, tag: u64) {
        self.claim(path);
        let (narg, nret) = window(path, params, result);
        let function = u16::try_from(self.functions.len()).expect("fewer than 65536 natives");
        self.functions.push(Function {
            ty: FnType::Native { ptr },
            narg,
            nret,
            nreg: narg.max(nret),
            handlers: HandlerSpan::default(),
        });
        self.exports.push(Export { name: path, func: function, sig: tag });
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

/// Adds a library's syscalls and natives, each by its path in the
/// library's package, such as `time::sleep`: the path its declaration
/// `#[syscall] fn sleep(ms: int);` in `time.hxl` has.
pub struct PackageBuilder<'b, S> {
    builder: &'b mut Builder<S>,
    package: &'static str,
}

impl<S> PackageBuilder<'_, S> {
    /// Adds the syscall `path`, answered by `glue`.
    pub fn syscall(&mut self, path: &'static str, glue: SyscallGlue<S>) -> &mut Self {
        if self.check(path) {
            (glue.sig.reach)(&mut self.builder.types);
            self.builder
                .push_syscall(path, glue.sig.params, glue.sig.result, glue.sig.tag, glue.handler);
        }
        self
    }

    /// Adds the native `path`.
    pub fn native(&mut self, path: &'static str, glue: NativeGlue) -> &mut Self {
        if self.check(path) {
            (glue.sig.reach)(&mut self.builder.types);
            self.builder
                .push_native(path, glue.ptr, glue.sig.params, glue.sig.result, glue.sig.tag);
        }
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
        let index = u32::try_from(self.builder.finalizers.len()).expect("fewer than 2^32 resources");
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

/// The registers a call of a function with these types takes and gives. A
/// value passed in memory takes one register, its address, and a result
/// in memory is passed as an address before the arguments.
fn window(name: &str, params: &[Ty], result: &Ty) -> (u8, u8) {
    let result = abi::words(result);
    let narg = u32::from(result.is_none())
        + params
            .iter()
            .map(|param| u32::from(abi::words(param).unwrap_or(1)))
            .sum::<u32>();
    let narg = u8::try_from(narg).unwrap_or_else(|_| panic!("`{name}` takes more than 255 registers"));
    (narg, result.unwrap_or(0))
}

/// The FNV-1a hash of every syscall's path, tag and counts, in syscode
/// order: equal for two builds that give every syscode the same meaning.
fn fingerprint<S>(syscalls: &[SyscallEntry<S>]) -> u64 {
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

/// The installed libraries, checked: their packages, the module `native`,
/// and the syscalls the runtime dispatches, the runtime's own first.
pub struct Libraries<S> {
    packages: Vec<Package>,
    pub(crate) syscalls: Vec<SyscallEntry<S>>,
    /// The resources' finalizers, by the index their `FINAL` shapes name.
    pub(crate) finalizers: Vec<FinalizerEntry<S>>,
    functions: Vec<Function>,
    exports: Vec<Export<'static>>,
    /// Every type the handlers' and natives' signatures reach, and every
    /// type named by `allocates`, for their shapes.
    pub(crate) types: LibraryTypes,
    fingerprint: u64,
}

impl<S> Default for Libraries<S> {
    /// The runtime's own functions, with no library.
    fn default() -> Self {
        Builder::new().build().expect("the runtime's own paths are its own")
    }
}

impl<S> Libraries<S> {
    /// The libraries' Hexlang packages, which the compiler makes visible to
    /// every package of the program.
    pub fn packages(&self) -> &[Package] {
        &self.packages
    }

    /// The module `native`, to verify and link with the program.
    pub fn raw(&self) -> RawModule<'_> {
        RawModule {
            name: NATIVE_MODULE,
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

    /// The module `native`, verified.
    pub fn module(&self) -> Result<Module<'_>, VerifyError> {
        Module::verify_alloc(self.raw())
    }

    /// The path of each resource, which linking checks against the `#[resource]`
    /// declarations.
    pub fn resources(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.finalizers.iter().map(|entry| entry.path)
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

/// Syscalls by path, each with its position as its syscode.
impl<S> Syscalls for Libraries<S> {
    fn find(&self, name: &str) -> Option<SyscallInfo> {
        let code = self.syscalls.iter().position(|entry| entry.path == name)?;
        let entry = &self.syscalls[code];
        Some(SyscallInfo {
            // Below `Syscode::MAX + 1` entries: checked by `build`.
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
