//! Calling a Hexlang function from Rust with Rust values.
//!
//! ```text
//! let step: HexFn<(Vec2, f32), Vec2> = runtime.function("game", "step")?;
//! let p = runtime.call(&mut world, step, (Vec2 { x: 0.0, y: 0.0 }, 0.016))?.value();
//! ```
//!
//! [`Runtime::function`] finds the export and checks its signature tag
//! against the Rust types, so a call can never pass the wrong words.
//! [`Runtime::call`] passes the arguments by the calling convention: values
//! that fit in registers in registers, and wider ones as the address of a
//! copy on the shadow stack, where the space for a wide result goes too.
//!
//! A call a syscall suspends gives [`Run::Suspended`] with the handler's
//! value; [`Runtime::resume`] gives the syscall its result and goes on, and
//! gives the call's own result once it finishes.

use core::marker::PhantomData;

use hex_vm::{Frame, FunctionId, ModuleId, Trap, word};

use crate::{
    Error, Run, Runtime, Slab, State,
    gc::Gc,
    types::{Bytes, BytesMut, HexType, HexValues, Visit, Words, WordsMut, signature, span, span_mut},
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

/// `sp` moved down past `size` bytes, kept 8-aligned, or `None` below 0.
fn carve(sp: u64, size: u64) -> Option<u64> {
    Some(sp.checked_sub(size)? & !7)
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
        self.sp = carve(self.sp, size)
            .filter(|&sp| sp >= self.lo)
            .ok_or(Trap::StackOverflow)?;
        let sp = self.sp;
        self.next(1)?[0] = sp;
        Ok(sp)
    }

    fn pass<T: HexType>(&mut self, value: &T) -> Result<(), Trap> {
        match T::FORM.words {
            Some(count) => value.store(WordsMut::new(self.next(usize::from(count))?)),
            None => {
                let size = T::FORM.layout.size;
                let at = self.carve(size)?;
                value.write(BytesMut::new(span_mut(self.memory, at, size)?))
            }
        }
    }
}

impl Visit for Pass<'_> {
    fn visit<T: HexType>(&mut self, value: &T) {
        if self.result.is_ok() {
            self.result = self.pass(value);
        }
    }
}

impl<S: State, R: Slab<word>, F: Slab<Frame>, M: Slab<u8>> Runtime<'_, S, R, F, M> {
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

    /// Calls `f` with `args`, lending it `state`, and runs it until it finishes, giving its
    /// result, or a syscall suspends it, giving the handler's value; then
    /// [`Runtime::resume`] goes on.
    pub fn call<A: HexValues, T: HexType>(
        &mut self,
        state: &mut S,
        f: HexFn<A, T>,
        args: A,
    ) -> Result<Run<T, S::Suspend>, Error> {
        self.calling = None;
        let stack = Gc::open(self.memory.as_mut())?.stack()?;
        let mut pass = Pass {
            words: [0; 255],
            len: 0,
            sp: stack.hi as u64,
            lo: stack.lo as u64,
            memory: self.memory.as_mut(),
            result: Ok(()),
        };
        // A result passed in memory has its space carved first, and its
        // address passed before the arguments.
        let result = match T::FORM.words {
            Some(count) => Results::Registers(count),
            None => Results::Memory(pass.carve(T::FORM.layout.size)?),
        };
        args.each(&mut pass);
        pass.result?;
        let (words, len, sp) = (pass.words, pass.len, pass.sp);
        Gc::open(self.memory.as_mut())?.set_stack(stack, sp as usize)?;
        let run = self.run(state, f.module, f.function, &words[..len])?;
        self.calling = Some(Calling { module: f.module, function: f.function, result });
        self.finish(f, run)
    }

    /// Gives the syscall that suspended the call of `f` its result, `result`, and goes on
    /// running, lending it `state`, as [`Runtime::call`] does.
    pub fn resume<A: HexValues, T: HexType, V: HexType>(
        &mut self,
        state: &mut S,
        f: HexFn<A, T>,
        result: V,
    ) -> Result<Run<T, S::Suspend>, Error> {
        let calling = self.calling.ok_or(Error::NotSuspended)?;
        if (calling.module, calling.function) != (f.module, f.function) {
            return Err(Error::NotSuspended);
        }
        self.give_suspended(result)?;
        let run = self.drive(state)?;
        self.finish(f, run)
    }

    /// The call of `f`'s result once `run` has finished it.
    fn finish<A: HexValues, T: HexType>(
        &self,
        _: HexFn<A, T>,
        run: Run<(), S::Suspend>,
    ) -> Result<Run<T, S::Suspend>, Error> {
        Ok(match run {
            Run::Finished(()) => Run::Finished(self.result::<T>()?),
            Run::Suspended(value) => Run::Suspended(value),
        })
    }

    /// The result of the call [`Runtime::call`] made, which has finished: in the first
    /// registers, or at the address carved for it.
    fn result<T: HexType>(&self) -> Result<T, Error> {
        let calling = self.calling.ok_or(Error::NotSuspended)?;
        let value = match calling.result {
            Results::Memory(addr) => T::read(Bytes::new(span(self.memory.as_ref(), addr, T::FORM.layout.size)?))?,
            Results::Registers(count) => {
                let registers = self.vm.registers.as_ref();
                let words = registers
                    .get(..usize::from(count))
                    .ok_or(hex_vm::Error::RegisterFileTooSmall { have: registers.len(), need: usize::from(count) })?;
                T::load(Words::new(words))?
            }
        };
        Ok(value)
    }
}

/// The call [`Runtime::call`] is running: the function, and where its result is.
#[derive(Clone, Copy)]
pub(crate) struct Calling {
    module: ModuleId,
    function: FunctionId,
    result: Results,
}

/// Where a call's result is: in that many registers from the first, or in memory at the
/// address carved for it.
#[derive(Clone, Copy)]
enum Results {
    Registers(u8),
    Memory(u64),
}
