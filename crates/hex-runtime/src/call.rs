//! Calling a Hexlang function from Rust with Rust values.
//!
//! ```text
//! let step: HexFn<(Vec2, f32), Vec2> = runtime.function("game", "step")?;
//! let p = runtime.call(&mut world, step, (Vec2 { x: 0.0, y: 0.0 }, 0.016))?;
//! ```
//!
//! [`Runtime::function`] finds the export and checks its signature tag
//! against the Rust types, so a call can never pass the wrong words.
//! [`Runtime::call`] passes the arguments by the calling convention: values
//! that fit in registers in registers, and wider ones as the address of a
//! copy on the shadow stack, where the space for a wide result goes too.
//!
//! A call a syscall suspends stops with [`Error::Suspended`]. Once
//! [`Runtime::resume`] has run it to the end, [`Runtime::result`] gives its
//! result.

use core::marker::PhantomData;

use hex_vm::{Frame, FunctionId, ModuleId, Trap, word};

use crate::{
    Error, Runtime, Slab,
    gc::Gc,
    types::{HexType, HexValues, Visit, signature, span, span_mut},
};

/// A Hexlang function taking `A` and giving `R`, found and checked by
/// [`Runtime::function`].
pub struct HexFn<A, R> {
    module: ModuleId,
    function: FunctionId,
    types: PhantomData<fn(A) -> R>,
}

impl<A, R> Clone for HexFn<A, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A, R> Copy for HexFn<A, R> {}

/// `sp` moved down past `size` bytes, kept 8-aligned.
fn carve(sp: u64, size: u64) -> u64 {
    (sp - size) & !7
}

/// The registers a call's arguments are passed in, built a value at a
/// time: in registers when they fit, otherwise as the address of a copy
/// carved from the shadow stack at `sp`.
struct Pass<'m> {
    words: [word; 255],
    len: usize,
    sp: u64,
    /// The bottom of the shadow stack.
    lo: u64,
    memory: &'m mut [u8],
    /// The first failure; later values are skipped.
    result: Result<(), Trap>,
}

impl Pass<'_> {
    /// The next `count` registers.
    fn next(&mut self, count: usize) -> Result<&mut [word], Trap> {
        let start = self.len;
        self.len += count;
        self.words.get_mut(start..self.len).ok_or(Trap::MemoryOOB)
    }

    /// A copy of `size` bytes on the shadow stack, and its address in the
    /// next register.
    fn carve(&mut self, size: u64) -> Result<u64, Trap> {
        self.sp = carve(self.sp, size);
        if self.sp < self.lo {
            return Err(Trap::StackOverflow);
        }
        let sp = self.sp;
        self.next(1)?[0] = sp;
        Ok(sp)
    }

    fn pass<T: HexType>(&mut self, value: &T) -> Result<(), Trap> {
        match T::FORM.words {
            Some(count) => value.store(self.next(usize::from(count))?),
            None => {
                let size = T::FORM.layout.size;
                let at = self.carve(size)?;
                value.write(span_mut(self.memory, at, size)?);
            }
        }
        Ok(())
    }
}

impl Visit for Pass<'_> {
    fn visit<T: HexType>(&mut self, value: &T) {
        if self.result.is_ok() {
            self.result = self.pass(value);
        }
    }
}

impl<S, R: Slab<word>, F: Slab<Frame>, M: Slab<u8>> Runtime<'_, S, R, F, M> {
    /// The function `name` exported by `module`, which must take `A` and
    /// give `R`.
    pub fn function<A: HexValues, T: HexType>(&self, module: &str, name: &str) -> Result<HexFn<A, T>, Error> {
        let missing = || Error::NoFunction { module: module.to_string(), name: name.to_string() };
        let id = self.program.find(module).ok_or_else(missing)?;
        let export = self
            .program
            .module(id)?
            .exports()
            .iter()
            .find(|export| export.name == name)
            .ok_or_else(missing)?;
        if export.sig != const { signature(A::TYS, T::TY) } {
            return Err(Error::Signature { module: module.to_string(), name: name.to_string() });
        }
        Ok(HexFn {
            module: id,
            function: export.func,
            types: PhantomData,
        })
    }

    /// Calls `f` with `args`, lending it `state`, and gives its result.
    pub fn call<A: HexValues, T: HexType>(&mut self, state: &mut S, f: HexFn<A, T>, args: A) -> Result<T, Error> {
        self.call_result = None;
        let stack = Gc::open(self.memory.as_mut())?.stack()?;
        let mut pass = Pass {
            words: [0; 255],
            len: 0,
            sp: stack.hi as u64,
            lo: stack.lo as u64,
            memory: self.memory.as_mut(),
            result: Ok(()),
        };
        let result_at = match T::FORM.words {
            Some(_) => None,
            None => Some(pass.carve(T::FORM.layout.size).map_err(Error::Trapped)?),
        };
        args.each(&mut pass);
        pass.result.map_err(Error::Trapped)?;
        let (words, len, sp) = (pass.words, pass.len, pass.sp);
        Gc::open(self.memory.as_mut())?.set_stack(stack, sp as usize)?;
        self.call_result = result_at;
        self.run(state, f.module, f.function, &words[..len])?;
        self.result(f)
    }

    /// The result of the last [`Runtime::call`], of `f`, once it has finished, after
    /// [`Runtime::resume`] when a syscall suspended it.
    pub fn result<A: HexValues, T: HexType>(&self, _: HexFn<A, T>) -> Result<T, Error> {
        let result = match (self.call_result, T::FORM.words) {
            (Some(addr), _) => span(self.memory.as_ref(), addr, T::FORM.layout.size).and_then(T::read),
            (None, Some(count)) => T::load(&self.vm.registers.as_ref()[..usize::from(count)]),
            (None, None) => unreachable!("a result not in registers has an address"),
        };
        result.map_err(Error::Trapped)
    }
}
