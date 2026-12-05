//! Host and native functions: Rust functions a Hexlang program calls,
//! declared there as `#[host]` and linked from the module `host`.
//!
//! Both are plain Rust functions with typed parameters and a typed result:
//!
//! ```text
//! fn spawn(cx: &mut Context<World>, at: Vec2) -> Result<i64, Trap>   // host
//! fn length(mem: &mut Memory, v: Vec2) -> Result<f32, Trap>          // native
//!
//! host.add("spawn", host_fn!(spawn));
//! host.native("length", native_fn!(length));
//! ```
//!
//! A host function gets a `Context`: the embedder's state, lent for the
//! call, and VM memory. It runs as a syscall, `HOST_BASE` and up in the
//! order added; lower syscodes are the runtime's own, and may suspend the
//! VM. A native function gets VM memory only, is called directly by the VM,
//! without the syscall's dispatch, and never suspends. Both can allocate,
//! and collect when the heap is full.
//!
//! Neither touches registers. The VM gives both the same `Ctx`: the
//! register file, memory and the call window. The glue around each
//! function, generated from its signature, reads the arguments out of the
//! window by the calling convention (`hex_vm::abi`), lends the register
//! file to `Memory` as the roots of a collection, and writes the result
//! back. Each export's
//! signature tag is the function's typed tag, computed at compile time, so
//! linking fails if a Hexlang declaration does not match its Rust function.
//!
//! The glue is a plain function per Rust function, which the runtime's and
//! the VM's tables store as a `fn` pointer. `host_fn!` and `native_fn!` make
//! it: a closure that calls the Rust function by its path, so it captures
//! nothing and is a plain `fn`.
//!
//! - `memory`: `Memory` and `Context`.
//! - `shapes`: shapes for the objects these functions allocate.

pub mod memory;
pub mod shapes;

use hex_vm::{
    Ctx, Export, FnType, Function, HandlerSpan, Module, NativeFn, RawModule, Trap, VerifyError,
    abi::{self, Ty},
    word,
};

pub use self::{
    memory::{Context, Elements, Memory},
    shapes::HostTypes,
};
use crate::types::{HexType, signature, span, span_mut};

/// The module host and native functions are linked from.
pub const NAME: &str = "host";

/// The first syscode of a host function; the ones below are the runtime's.
pub const HOST_BASE: u16 = 16;

/// The glue a host function is called through.
pub(crate) type Handler<S> = fn(&mut S, Ctx<'_>) -> Result<(), Trap>;

/// A Rust function a host function can be made of: `fn(&mut Context<S>, A,
/// B, ...) -> Result<R, Trap>`, for up to eight arguments. `Args` tells the
/// shapes apart; it is the tuple of the argument types.
pub trait HostFn<S, Args> {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut HostTypes);

    fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Result<(), Trap>;
}

/// A Rust function a native function can be made of: `fn(&mut Memory, A, B,
/// ...) -> Result<R, Trap>`, for up to eight arguments.
pub trait NativeHandler<Args>: Copy + 'static {
    const PARAMS: &'static [Ty<'static>];
    const RESULT: &'static Ty<'static>;
    const SIG: u64 = signature(Self::PARAMS, Self::RESULT);

    /// Adds the argument and result types, and everything reachable from
    /// them, to `types`.
    fn reach(types: &mut HostTypes);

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

/// Puts the result where the caller expects it.
fn give<R: HexType>(result: &R, registers: &mut [word], base: usize, memory: &mut [u8]) -> Result<(), Trap> {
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
        impl<S, R, F, $($ty),*> HostFn<S, ($($ty,)*)> for F
        where
            F: Fn(&mut Context<S>, $($ty),*) -> Result<R, Trap> + Copy + 'static,
            R: HexType,
            $($ty: HexType),*
        {
            const PARAMS: &'static [Ty<'static>] = &[$(*$ty::TY),*];
            const RESULT: &'static Ty<'static> = R::TY;

            fn reach(types: &mut HostTypes) {
                $($ty::reach(types);)*
                R::reach(types);
            }

            #[allow(unused_mut, unused_variables)]
            fn invoke(self, state: &mut S, ctx: Ctx<'_>) -> Result<(), Trap> {
                let base = ctx.arg_base();
                let Ctx { regs, mem, .. } = ctx;
                let mut at = first_arg::<R>(base);

                $(
                #[allow(non_snake_case)]
                let $ty: $ty = take(regs, &mut at, mem)?;
                )*

                let result = {
                    let mut cx = Context { state, memory: Memory::new(mem, regs) };
                    self(&mut cx, $($ty),*)?
                };
                give(&result, regs, base, mem)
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

            fn reach(types: &mut HostTypes) {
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

/// Runs the host function `f` on a syscall's context. `host_fn!` calls this
/// from the plain function it makes.
#[doc(hidden)]
pub fn run_host<S, A, F: HostFn<S, A>>(f: F, state: &mut S, ctx: Ctx<'_>) -> Result<(), Trap> {
    f.invoke(state, ctx)
}

/// Runs the native function `f` on the VM's native call. `native_fn!` calls
/// this from the plain function it makes.
#[doc(hidden)]
pub fn run_native<A, F: NativeHandler<A>>(f: F, ctx: Ctx<'_>) -> hex_vm::Flow {
    match f.invoke(ctx) {
        Ok(()) => hex_vm::Flow::Continue,
        Err(trap) => hex_vm::Flow::Trap(trap),
    }
}

/// A host function ready to add: the glue the runtime calls and the
/// function's signature. Made by `host_fn!`.
pub struct HostGlue<S> {
    handler: Handler<S>,
    sig: Sig,
}

/// A function's parameter and result types, its signature tag, and what
/// adds the types it may allocate.
struct Sig {
    params: &'static [Ty<'static>],
    result: &'static Ty<'static>,
    tag: u64,
    reach: fn(&mut HostTypes),
}

impl<S> HostGlue<S> {
    /// The glue `handler`, which calls `f`.
    #[doc(hidden)]
    pub fn new<A, F: HostFn<S, A>>(_: F, handler: Handler<S>) -> Self {
        let sig = Sig {
            params: F::PARAMS,
            result: F::RESULT,
            tag: F::SIG,
            reach: F::reach,
        };
        HostGlue { handler, sig }
    }
}

/// A native function ready to add: the plain function the VM calls and the
/// function's signature. Made by `native_fn!`.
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

/// The host function made of the Rust function `f`, for `HostModule::add`.
/// The glue is a closure that names `f` by its path and captures nothing,
/// so it is a plain `fn`.
#[macro_export]
macro_rules! host_fn {
    ($f:path) => {
        $crate::host::HostGlue::new($f, |state, ctx| $crate::host::run_host($f, state, ctx))
    };
}

/// The native function made of the Rust function `f`, for
/// `HostModule::native`. The glue is a closure that names `f` by its path
/// and captures nothing, so it is the plain `fn` the VM calls.
#[macro_export]
macro_rules! native_fn {
    ($f:path) => {
        $crate::host::NativeGlue::new($f, |ctx| $crate::host::run_native($f, ctx))
    };
}

/// The module `host`: the embedder's host and native functions.
pub struct HostModule<S> {
    functions: Vec<Function>,
    exports: Vec<Export<'static>>,
    pub(crate) handlers: Vec<Handler<S>>,
    /// Every type the functions' signatures reach, and every type named by
    /// `allocates`, for their shapes.
    pub(crate) types: HostTypes,
}

impl<S> Default for HostModule<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S> HostModule<S> {
    pub fn new() -> Self {
        HostModule {
            functions: Vec::new(),
            exports: Vec::new(),
            handlers: Vec::new(),
            types: HostTypes::default(),
        }
    }

    /// Adds the host function `name`.
    pub fn add(&mut self, name: &'static str, glue: HostGlue<S>) {
        let syscode = HOST_BASE + u16::try_from(self.handlers.len()).expect("fewer than 65520 host functions");
        self.push(name, FnType::Host { syscode }, glue.sig);
        self.handlers.push(glue.handler);
    }

    /// Adds the native function `name`.
    pub fn native(&mut self, name: &'static str, glue: NativeGlue) {
        self.push(name, FnType::Native { ptr: glue.ptr }, glue.sig);
    }

    /// Lets host and native functions allocate `T`, which no signature
    /// reaches.
    pub fn allocates<T: HexType>(&mut self) {
        T::reach(&mut self.types);
    }

    /// The module, to verify and link with the program.
    pub fn raw(&self) -> RawModule<'_> {
        RawModule {
            name: NAME,
            instructions: &[],
            functions: &self.functions,
            handlers: &[],
            imports: &[],
            exports: &self.exports,
            data: &[],
            relocations: &[],
        }
    }

    /// The module, verified.
    pub fn module(&self) -> Result<Module<'_>, VerifyError> {
        Module::verify_alloc(self.raw())
    }

    fn push(&mut self, name: &'static str, ty: FnType, sig: Sig) {
        // A value passed in memory takes one register, its address.
        let result = abi::words(sig.result);
        let in_memory = result.is_none();
        let narg = u32::from(in_memory)
            + sig
                .params
                .iter()
                .map(|param| u32::from(abi::words(param).unwrap_or(1)))
                .sum::<u32>();
        let narg = u8::try_from(narg).unwrap_or_else(|_| panic!("`{name}` takes more than 255 registers"));
        let nret = result.unwrap_or(0);
        let function = u16::try_from(self.functions.len()).expect("fewer than 65536 functions");

        self.functions.push(Function {
            ty,
            narg,
            nret,
            nreg: narg.max(nret),
            handlers: HandlerSpan::default(),
        });

        self.exports.push(Export { name, func: function, sig: sig.tag });
        (sig.reach)(&mut self.types);
    }
}
