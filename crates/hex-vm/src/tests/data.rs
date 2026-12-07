//! Static data: layout across modules, loading with relocations, `DADDR`,
//! and the verifier's data rules.

use alloc::vec;

use crate::{
    DATA_ALIGN, Error, FnType, Frame, Function, HandlerSpan, Host, Module, ModuleSet, ModuleSetBuf, RawModule,
    RelocTarget, Relocation, RunOutcome, Syscalls, VM, VerifyErrorKind, daddr, load, load8u, pack_fn_ref, ret, run,
    word,
};

/// One bytecode function: r0 = address of data+8, r1 = the word stored
/// there, r2 = the byte that word points at, r3 = the word at data+16.
fn code() -> vec::Vec<u32> {
    let mut code = vec::Vec::new();
    code.extend(daddr(0, 8));
    code.push(load(1, 0, 0));
    code.push(load8u(2, 1, 0));
    code.push(load(3, 0, 8));
    code.push(ret());
    code
}

const FUNCTIONS: [Function; 1] = [Function {
    ty: FnType::Hxvm { entry_pc: 0 },
    narg: 0,
    nret: 4,
    nreg: 4,
    handlers: HandlerSpan { start: 0, end: 0 },
}];

/// "hi", padding to 8, then two relocated words: data+1 and function 0.
const DATA: [u8; 24] = {
    let mut d = [0u8; 24];
    d[0] = b'h';
    d[1] = b'i';
    d
};

const RELOCATIONS: [Relocation; 2] = [
    Relocation { offset: 8, target: RelocTarget::Data { offset: 1 } },
    Relocation {
        offset: 16,
        target: RelocTarget::Function { function: 0 },
    },
];

fn raw<'m>(name: &'m str, code: &'m [u32], data: &'m [u8], relocations: &'m [Relocation]) -> RawModule<'m> {
    RawModule {
        name,
        instructions: code,
        functions: &FUNCTIONS,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &[],
        data,
        relocations,
    }
}

struct NoHost;

impl Host for NoHost {
    type Suspend = !;

    fn syscall(&mut self, _: crate::Syscode, _: crate::Ctx) -> Result<crate::Flow<Self::Suspend>, Error> {
        unreachable!("NoHost has no syscall")
    }
}

struct NoSyscalls;

impl Syscalls for NoSyscalls {
    fn find(&self, _: &str) -> Option<crate::SyscallInfo> {
        None
    }

    fn fingerprint(&self) -> u64 {
        0
    }
}

#[test]
fn daddr_reads_relocated_data() {
    let code = code();
    let module = Module::verify_alloc(raw("m", &code, &DATA, &RELOCATIONS)).unwrap();
    let set = ModuleSet::single(&module, &64).unwrap();
    assert_eq!(set.data_end(), 64 + 24);

    let mut memory = vec![0u8; 128];
    set.load_data(&mut memory).unwrap();

    let mut regs = [0; 16];
    let mut frames = [Frame::default(); 16];
    let mut vm = VM::new(&mut regs, &mut frames, ());
    vm.set_entry(set, 0, 0, &[]).unwrap();

    let outcome = run(vm.runner(), set, &mut NoHost, &mut memory).unwrap();

    assert!(matches!(outcome, RunOutcome::Completed));
    assert_eq!(&vm.registers[..4], &[72, 65, b'i' as word, pack_fn_ref(0, 0)]);
}

#[test]
fn modules_get_aligned_disjoint_data() {
    let code = code();
    let a = Module::verify_alloc(raw("a", &code, &DATA[..9], &[])).unwrap();
    let b = Module::verify_alloc(raw("b", &code, &DATA, &RELOCATIONS)).unwrap();
    let buf = ModuleSetBuf::link(vec![a, b], &NoSyscalls, 8).unwrap();
    let set = buf.view();

    assert_eq!(set.data_base(0).unwrap(), DATA_ALIGN);
    assert_eq!(set.data_base(1).unwrap(), 2 * DATA_ALIGN);
    assert_eq!(set.data_end(), (2 * DATA_ALIGN) + 24);

    let mut memory = vec![0u8; 128];
    set.load_data(&mut memory).unwrap();

    let mut regs = [0; 16];
    let mut frames = [Frame::default(); 16];
    let mut vm = VM::new(&mut regs, &mut frames, ());
    vm.set_entry(set, 1, 0, &[]).unwrap();

    run(vm.runner(), set, &mut NoHost, &mut memory).unwrap();
    let base = 2 * DATA_ALIGN;
    assert_eq!(
        &vm.registers[..4],
        &[base + 8, base + 1, b'i' as word, pack_fn_ref(1, 0)]
    );
}

#[test]
fn load_data_needs_room() {
    let code = code();
    let module = Module::verify_alloc(raw("m", &code, &DATA, &[])).unwrap();
    let set = ModuleSet::single(&module, &64).unwrap();
    let mut memory = vec![0u8; 80];
    assert!(matches!(
        set.load_data(&mut memory),
        Err(Error::DataOutOfMemory { need: 88, have: 80 })
    ));
}

#[test]
fn overlapping_layout_is_rejected() {
    let code = code();
    let m = Module::verify_alloc(raw("m", &code, &DATA, &[])).unwrap();
    let n = Module::verify_alloc(raw("n", &code, &DATA, &[])).unwrap();
    let modules = [m, n];
    let bases: [word; 2] = [16, 32];
    assert!(matches!(
        ModuleSet::new(&modules, &[], &[0, 0], &[], &[0, 0], 0, &bases),
        Err(Error::DataLayout)
    ));
}

#[test]
fn verifier_checks_data_references() {
    let code = code();
    let short = Module::verify_alloc(raw("m", &code, &DATA[..4], &[])).unwrap_err();
    assert_eq!(short.kind, VerifyErrorKind::DataOffset(8));

    let past_end = [Relocation {
        offset: 20,
        target: RelocTarget::Data { offset: 0 },
    }];
    let err = Module::verify_alloc(raw("m", &code, &DATA, &past_end)).unwrap_err();
    assert_eq!(err.kind, VerifyErrorKind::Relocation(0));

    let bad_fn = [Relocation {
        offset: 0,
        target: RelocTarget::Function { function: 1 },
    }];
    let err = Module::verify_alloc(raw("m", &code, &DATA, &bad_fn)).unwrap_err();
    assert_eq!(err.kind, VerifyErrorKind::Relocation(0));
}
