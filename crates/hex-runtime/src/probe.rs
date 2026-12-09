//! The host's side of calls, reached without the VM, for `hex-fuzz`, which
//! calls each of the runtime's syscalls and natives with arguments of its
//! choosing, on memory it may have changed, and checks that every call
//! gives a value or a trap. Only with the `fuzz` feature.

use hex_vm::{Ctx, Flow, FnType, Frame, NativeFn, Trap, word};

use crate::{
    Runtime, Slab, State,
    library::{Libraries, Memory},
};

/// One of the libraries' syscalls or natives: its path, and the registers
/// its window takes for its arguments and its result.
pub struct HostCall {
    pub path: &'static str,
    pub narg: u8,
    pub nret: u8,
    kind: Kind,
}

enum Kind {
    /// The syscall with this syscode.
    Syscall(usize),
    Native(NativeFn),
}

/// How a host call ended.
#[derive(Debug)]
pub enum Called {
    /// It returned these result registers.
    Returned(Vec<word>),
    /// It asked the run to stop.
    Suspended,
    Trapped(Trap),
}

impl<S: State> Libraries<S> {
    /// Every syscall, then every native, the libraries install.
    pub fn host_calls(&self) -> Vec<HostCall> {
        let syscalls = self.syscalls.iter().enumerate().map(|(code, entry)| HostCall {
            path: entry.path,
            narg: entry.narg,
            nret: entry.nret,
            kind: Kind::Syscall(code),
        });
        let natives = self.exports.iter().filter_map(|export| {
            let function = self.functions.get(usize::from(export.func))?;
            let FnType::Native { ptr } = function.ty else { return None };
            Some(HostCall {
                path: export.name,
                narg: function.narg,
                nret: function.nret,
                kind: Kind::Native(ptr),
            })
        });
        syscalls.chain(natives).collect()
    }
}

impl<'m, S: State, R: Slab<word>, F: Slab<Frame>, M: Slab<u8>> Runtime<'m, S, R, F, M> {
    /// Calls `call` as the VM would, with its window at register 0 holding
    /// `args`, on this runtime's memory, which the call may change. `None`
    /// when the register file is too small for the window, which the VM
    /// never calls a function with.
    pub fn call_host(&mut self, state: &mut S, call: &HostCall, args: &[word]) -> Option<Called> {
        let registers = self.vm.registers.as_mut();
        let window = usize::from(call.narg.max(call.nret));
        let regs = registers.get_mut(..window)?;
        for (reg, &arg) in regs.iter_mut().zip(args) {
            *reg = arg;
        }
        let ctx = Ctx::new(registers, self.memory.as_mut(), 0, call.narg, call.nret)?;
        let flow = match call.kind {
            Kind::Syscall(code) => {
                let entry = self.libraries.syscalls.get(code)?;
                (entry.handler)(state, ctx)
            }
            Kind::Native(ptr) => match ptr(ctx) {
                Flow::Continue => Flow::Continue,
                Flow::Trap(trap) => Flow::Trap(trap),
            },
        };
        Some(match flow {
            Flow::Continue => {
                let results = self.vm.registers.as_ref().get(..usize::from(call.nret))?;
                Called::Returned(results.to_vec())
            }
            Flow::Suspend(_) => Called::Suspended,
            Flow::Trap(trap) => Called::Trapped(trap),
        })
    }

    /// The runtime's memory, laid out by `new`, for a fuzzer to change.
    pub fn memory_mut(&mut self) -> &mut [u8] {
        self.memory.as_mut()
    }

    /// Runs `f` with the view of memory a native is lent.
    pub fn with_memory<T>(&mut self, f: impl FnOnce(&mut Memory<'_>) -> T) -> T {
        let mut memory = Memory::new(self.memory.as_mut(), self.vm.registers.as_ref());
        f(&mut memory)
    }
}
