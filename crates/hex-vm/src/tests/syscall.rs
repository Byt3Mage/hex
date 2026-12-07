//! Syscalls: linking a module's syscall table by name and tag, `SYSCALL`
//! answered by the host, suspension, and the verifier's syscall rules.

use alloc::{vec, vec::Vec};

use crate::{
    Ctx, Error, Flow, FnType, Frame, Function, HandlerSpan, Host, Module, ModuleSetBuf, RawModule, RunOutcome, Syscall,
    SyscallInfo, Syscalls, Syscode, VM, VerifyErrorKind, loadi, ret, run, syscall,
};

/// The host's syscodes for its two syscalls.
const ADD: Syscode = 7;
const PAUSE: Syscode = 9;

/// Answers `test.add`, which returns the sum of its two arguments, and
/// `test.pause`, which suspends with its argument and returns nothing.
struct TestHost;

impl Syscalls for TestHost {
    fn find(&self, name: &str) -> Option<SyscallInfo> {
        match name {
            "test::add" => Some(SyscallInfo { code: ADD, sig: 1, narg: 2, nret: 1 }),
            "test::pause" => Some(SyscallInfo { code: PAUSE, sig: 2, narg: 1, nret: 0 }),
            _ => None,
        }
    }

    fn fingerprint(&self) -> u64 {
        0x7e57
    }
}

impl Host for TestHost {
    type Suspend = u64;

    fn syscall(&mut self, code: Syscode, mut ctx: Ctx) -> Result<Flow<u64>, Error> {
        match code {
            ADD => {
                let sum = ctx.arg::<u64>(0)? + ctx.arg::<u64>(1)?;
                ctx.ret(0, sum)?;
                Ok(Flow::Continue)
            }
            PAUSE => Ok(Flow::Suspend(ctx.arg::<u64>(0)?)),
            other => Err(Error::UnknownSys(other)),
        }
    }
}

/// r0 = 3, r1 = 4, pause(r1), r0 = add(r0, r1), return r0.
fn code() -> Vec<u32> {
    let mut code = vec![loadi(0, 3), loadi(1, 4)];
    code.extend(syscall(1, 1, 0, 1));
    code.extend(syscall(0, 2, 1, 0));
    code.push(ret());
    code
}

const FUNCTIONS: [Function; 1] = [Function {
    ty: FnType::Hxvm { entry_pc: 0 },
    narg: 0,
    nret: 1,
    nreg: 2,
    handlers: HandlerSpan { start: 0, end: 0 },
}];

fn raw<'m>(code: &'m [u32], syscalls: &'m [Syscall<'m>]) -> RawModule<'m> {
    RawModule {
        name: "m",
        instructions: code,
        functions: &FUNCTIONS,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls,
        data: &[],
        relocations: &[],
    }
}

const SYSCALLS: [Syscall<'static>; 2] = [
    Syscall { name: "test::add", sig: 1, narg: 2, nret: 1 },
    Syscall { name: "test::pause", sig: 2, narg: 1, nret: 0 },
];

#[test]
fn syscalls_link_by_name_and_suspend_at_the_next_instruction() {
    let code = code();
    let module = Module::verify_alloc(raw(&code, &SYSCALLS)).unwrap();
    let buf = ModuleSetBuf::link(vec![module], &TestHost, 8).unwrap();
    let set = buf.view();
    assert_eq!(set.syscodes(0).unwrap(), &[ADD, PAUSE]);
    assert_eq!(set.host(), 0x7e57);

    let mut regs = [0; 8];
    let mut frames = [Frame::default(); 4];
    let mut vm = VM::new(&mut regs, &mut frames, ());
    vm.set_entry(set, 0, 0, &[]).unwrap();
    let mut memory = [0u8; 8];

    let outcome = run(vm.runner(), set, &mut TestHost, &mut memory).unwrap();
    assert!(matches!(outcome, RunOutcome::Suspended(4)));
    let outcome = run(vm.runner(), set, &mut TestHost, &mut memory).unwrap();
    assert!(matches!(outcome, RunOutcome::Completed));
    assert_eq!(vm.registers[0], 7);
}

#[test]
fn linking_needs_every_syscall_with_its_tag() {
    let code = code();
    let unknown = [SYSCALLS[0], Syscall { name: "test::missing", sig: 2, narg: 1, nret: 0 }];
    let module = Module::verify_alloc(raw(&code, &unknown)).unwrap();
    assert!(matches!(
        ModuleSetBuf::link(vec![module], &TestHost, 8),
        Err(Error::UnresolvedSyscall { module: 0, syscall: 1 })
    ));

    let mistagged = [Syscall { name: "test::add", sig: 5, narg: 2, nret: 1 }, SYSCALLS[1]];
    let module = Module::verify_alloc(raw(&code, &mistagged)).unwrap();
    assert!(matches!(
        ModuleSetBuf::link(vec![module], &TestHost, 8),
        Err(Error::SyscallMismatch { module: 0, syscall: 0 })
    ));

    // The table entry and its SYSCALL agree on three arguments, which the
    // host's `test::add` does not take.
    let mut wide = vec![loadi(0, 3)];
    wide.extend(syscall(0, 3, 1, 0));
    wide.push(ret());
    let functions = [Function { nreg: 3, ..FUNCTIONS[0] }];
    let miscounted = [Syscall { name: "test::add", sig: 1, narg: 3, nret: 1 }];
    let module = Module::verify_alloc(RawModule { functions: &functions, ..raw(&wide, &miscounted) }).unwrap();
    assert!(matches!(
        ModuleSetBuf::link(vec![module], &TestHost, 8),
        Err(Error::SyscallMismatch { module: 0, syscall: 0 })
    ));
}

#[test]
fn verifier_checks_syscall_indexes_and_windows() {
    let code = code();
    let err = Module::verify_alloc(raw(&code, &SYSCALLS[..1])).unwrap_err();
    assert_eq!(err.kind, VerifyErrorKind::Syscall(1));

    let mut wide = vec![loadi(0, 3)];
    wide.extend(syscall(1, 2, 1, 0));
    wide.push(ret());
    let err = Module::verify_alloc(raw(&wide, &SYSCALLS)).unwrap_err();
    assert_eq!(err.kind, VerifyErrorKind::CallWindow { base: 1, narg: 2, nreg: 2 });

    let mut miscounted = vec![loadi(0, 3)];
    miscounted.extend(syscall(0, 1, 1, 0));
    miscounted.push(ret());
    let err = Module::verify_alloc(raw(&miscounted, &SYSCALLS)).unwrap_err();
    assert_eq!(err.kind, VerifyErrorKind::SyscallCounts(0));
}
