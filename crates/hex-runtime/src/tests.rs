use hex_vm::{
    FnType, Function, HandlerSpan, Imm8, Instruction, Module, ModuleSetBuf, RawModule, Syscall, add, addi, and, call,
    copy, jeq, jmp, jne, load, loadi, loadw, ret, store, subi, syscall, throw, word,
};

use hex_link::Shape;

use crate::{
    Config, Error, Run, Runtime, State, gc,
    library::{Binder, Builder, Context, Libraries, Library, Outcome, Source},
    syscall_fn,
    types::signature,
};

/// The tests' state is a counter their syscalls add to; their programs
/// print nothing, so output is discarded.
impl State for i64 {
    type Suspend = u64;
}

const ALLOC: Instruction = 1;

/// The syscall table of both collector tests: `core::runtime::gc_collect`, at index 0.
const COLLECT_TABLE: [Syscall<'static>; 1] = [Syscall {
    name: "core::runtime::gc_collect",
    sig: signature(&[], &hex_vm::abi::Ty::Struct(&[])),
    narg: 0,
    nret: 0,
}];

/// Allocates `count` nodes in a heap far smaller than their total size. Each node links to
/// the previous one, and the chain is cut whenever the remaining count is a multiple of 64,
/// so only the newest chain stays reachable. Allocation failures go through `core::runtime::gc_collect` and
/// one retry, as compiled code does; a second failure throws.
///
/// At the end it walks the surviving chain and returns the sum of the node values in r0.
fn churn(count: u64, node: i64) -> Vec<Instruction> {
    let mut code = Vec::new();
    code.extend(loadw(0, count)); // r0: remaining
    code.push(loadi(1, 0)); // r1: newest node
    code.push(loadi(5, 63)); // r5: mask for chain cuts
    code.push(loadi(7, 0)); // r7: zero

    let top = code.len() as Instruction;
    code.push(and(6, 0, 5));
    let to_link = code.len();
    code.extend(jne(6, 7, 0));
    code.push(loadi(1, 0));
    code[to_link + 1] = code.len() as Instruction;

    code.push(loadi(2, 16));
    code.push(loadi(3, node));
    code.push(call(2, ALLOC));
    let to_ok = code.len();
    code.extend(jne(2, 7, 0));
    code.extend(syscall(4, 0, 0, 0));
    code.push(loadi(2, 16));
    code.push(loadi(3, node));
    code.push(call(2, ALLOC));
    let to_fail = code.len();
    code.extend(jeq(2, 7, 0));

    code[to_ok + 1] = code.len() as Instruction;
    code.push(store(2, 0, 1)); // node.next = newest
    code.push(store(2, 8, 0)); // node.value = remaining
    code.push(copy(1, 2));
    code.push(subi(0, 0, Imm8::from_int(1).unwrap()));
    code.extend(jne(0, 7, top));

    // r0 = sum of values along the chain from r1.
    let walk = code.len() as Instruction;
    let to_done = code.len();
    code.extend(jeq(1, 7, 0));
    code.push(load(6, 1, 8));
    code.push(add(0, 0, 6));
    code.push(load(1, 1, 0));
    code.push(jmp(walk));
    code[to_done + 1] = code.len() as Instruction;
    code.push(ret());

    code[to_fail + 1] = code.len() as Instruction;
    code.push(throw(7));
    code
}
/// Allocates one node holding 42, keeps it only on the shadow stack, collects, then
/// allocates more nodes of the same size, which would reuse its slot had it been freed.
/// Pops it and returns its value in r0.
fn stack_root(node: i64) -> Vec<Instruction> {
    let one = Imm8::from_int(1).unwrap();
    let eight = Imm8::from_int(8).unwrap();
    let mut code = vec![
        loadi(7, 0),                  // r7: zero
        loadi(5, gc::ADDR_SP as i64), // r5: address of the stack pointer
        loadi(2, 16),
        loadi(3, node),
        call(2, ALLOC),
        loadi(4, 42),
        store(2, 8, 4), // node.value = 42
        // Push the node, then forget it in registers.
        load(6, 5, 0),
        subi(6, 6, eight),
        store(6, 0, 2),
        store(5, 0, 6),
        loadi(2, 0),
        loadi(6, 0),
    ];
    code.extend(syscall(4, 0, 0, 0));
    code.push(loadi(0, 64));
    let top = code.len() as Instruction;
    code.push(loadi(2, 16));
    code.push(loadi(3, node));
    code.push(call(2, ALLOC));
    code.push(subi(0, 0, one));
    code.extend(jne(0, 7, top));

    // Pop the node and read its value.
    code.push(load(6, 5, 0));
    code.push(load(1, 6, 0));
    code.push(load(0, 1, 8));
    code.push(addi(6, 6, eight));
    code.push(store(5, 0, 6));
    code.push(ret());
    code
}

/// The function table both tests use: function 0 runs the test's code, and function 1 is
/// the collector's allocator. `core::runtime::gc_collect` is the syscall at index 0.
fn functions() -> [Function; 2] {
    [
        Function {
            ty: FnType::Hxvm { entry_pc: 0 },
            narg: 0,
            nret: 1,
            nreg: 8,
            handlers: HandlerSpan::default(),
        },
        Function {
            ty: FnType::Native {
                ptr: crate::native_fn!(crate::builtins::gc_alloc).ptr(),
            },
            narg: 2,
            nret: 1,
            nreg: 2,
            handlers: HandlerSpan::default(),
        },
    ]
}

/// The shape id of a node in `node_shapes`.
const NODE: i64 = 1;

/// The program shapes of the collector tests: a node of two words, the
/// first a pointer to the next node, as shape `NODE`.
fn node_shapes() -> [Shape; 2] {
    [
        Shape::Leaf,
        Shape::Struct {
            size: 16,
            pointers: Box::new([0]),
            unions: Box::new([]),
            arrays: Box::new([]),
        },
    ]
}

#[test]
fn collections_reclaim_memory_under_churn() {
    let shapes = node_shapes();
    let code = churn(200_000, NODE);
    let functions = functions();
    let raw = RawModule {
        name: "churn",
        instructions: &code,
        functions: &functions,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &COLLECT_TABLE,
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let libraries = Libraries::runtime().unwrap();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &shapes, &libraries).unwrap();
    runtime.execute(&mut (), 0, 0, &[]).unwrap().value();

    // The last chain holds the nodes created with remaining = 64..=1.
    assert_eq!(runtime.results(1), Some(&[(1..=64).sum::<u64>()][..]));
    let stats = runtime.gc().unwrap().stats().unwrap();
    assert!(stats.used < (200_000 * 16), "used {} bytes", stats.used);
}

// rule: 10.4.8
#[test]
fn shadow_stack_keeps_objects_alive() {
    let shapes = node_shapes();
    let code = stack_root(NODE);
    let functions = functions();
    let raw = RawModule {
        name: "stack",
        instructions: &code,
        functions: &functions,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &COLLECT_TABLE,
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let libraries = Libraries::runtime().unwrap();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &shapes, &libraries).unwrap();
    runtime.execute(&mut (), 0, 0, &[]).unwrap().value();

    assert_eq!(runtime.results(1), Some(&[42][..]));
    let gc = runtime.gc().unwrap();
    assert_eq!(gc.stack_pointer().unwrap(), gc.stack().unwrap().hi);
}

/// A library of two syscalls on a counter in the embedder's state: `test::add`, which adds
/// its argument to the counter and gives the new count, and `test::wait`, which suspends with
/// the count and gives the value the run is resumed with.
struct Counter;

impl Library<i64> for Counter {
    const PACKAGE: Source = Source { name: "test", files: &[] };

    fn bind(b: &mut Binder<i64>) {
        b.syscall("test::add", syscall_fn!(add_to))
            .syscall("test::wait", syscall_fn!(wait));
    }
}

fn add_to(cx: &mut Context<i64>, n: i64) -> Outcome<i64, u64> {
    *cx.state += n;
    Outcome::Continue(*cx.state)
}

fn wait(cx: &mut Context<i64>) -> Outcome<i64, u64> {
    Outcome::Suspend(*cx.state as u64)
}

// rule: 10.1.4, 10.8.1, 12.3.9
#[test]
fn library_syscalls_run_suspend_and_resume() {
    let libraries = Builder::new().with::<Counter>().build().unwrap();
    // r0 = add(5); r1 = wait(); r0 = r0 + r1; return r0.
    let mut code = vec![loadi(0, 5)];
    code.extend(syscall(0, 1, 1, 0));
    code.extend(syscall(1, 0, 1, 1));
    code.push(add(0, 0, 1));
    code.push(ret());
    let functions = [Function {
        ty: FnType::Hxvm { entry_pc: 0 },
        narg: 0,
        nret: 1,
        nreg: 2,
        handlers: HandlerSpan::default(),
    }];
    let i64_ty = hex_vm::abi::Ty::Int(hex_vm::abi::Int::I64);
    let syscalls = [
        Syscall {
            name: "test::add",
            sig: signature(&[i64_ty], &i64_ty),
            narg: 1,
            nret: 1,
        },
        Syscall {
            name: "test::wait",
            sig: signature(&[], &i64_ty),
            narg: 0,
            nret: 1,
        },
    ];
    let raw = RawModule {
        name: "counter",
        instructions: &code,
        functions: &functions,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &syscalls,
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &[], &libraries).unwrap();

    let mut count = 10;
    assert!(matches!(runtime.execute(&mut count, 0, 0, &[]), Ok(Run::Suspended(15))));
    assert!(matches!(
        runtime.resume_execute(&mut count, true),
        Err(Error::ResumeType)
    ));
    assert!(matches!(
        runtime.resume_execute(&mut count, 100i64),
        Ok(Run::Finished(()))
    ));
    assert_eq!(runtime.results(1), Some(&[115][..]));
    assert!(matches!(
        runtime.resume_execute(&mut count, 1i64),
        Err(Error::NotSuspended)
    ));
}

// rule: 12.3.10, 12.4.1
#[test]
fn library_paths_are_their_own() {
    struct Clash;
    impl Library<i64> for Clash {
        const PACKAGE: Source = Source { name: "test", files: &[] };

        fn bind(_: &mut Binder<i64>) {}
    }
    struct Outside;
    impl Library<i64> for Outside {
        const PACKAGE: Source = Source { name: "outside", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.syscall("core::add", syscall_fn!(add_to));
        }
    }
    struct Reserved;
    impl Library<i64> for Reserved {
        const PACKAGE: Source = Source { name: "core", files: &[] };

        fn bind(_: &mut Binder<i64>) {}
    }
    use crate::library::LibraryError;
    let error = |libraries: Result<Libraries<i64>, LibraryError>| libraries.err();
    assert_eq!(
        error(Builder::new().with::<Counter>().with::<Clash>().build()),
        Some(LibraryError::DuplicatePackage("test"))
    );
    assert_eq!(
        error(Builder::new().with::<Outside>().build()),
        Some(LibraryError::OutsidePackage { package: "outside", path: "core::add" })
    );
    assert_eq!(
        error(Builder::new().with::<Reserved>().build()),
        Some(LibraryError::ReservedPackage("core"))
    );
    struct Native;
    impl Library<i64> for Native {
        const PACKAGE: Source = Source { name: "native", files: &[] };

        fn bind(_: &mut Binder<i64>) {}
    }
    assert_eq!(
        error(Builder::new().with::<Native>().build()),
        Some(LibraryError::ReservedPackage("native"))
    );
    struct Twice;
    impl Library<i64> for Twice {
        const PACKAGE: Source = Source { name: "twice", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.syscall("twice::add", syscall_fn!(add_to))
                .syscall("twice::add", syscall_fn!(add_to));
        }
    }
    assert_eq!(
        error(Builder::new().with::<Twice>().build()),
        Some(LibraryError::DuplicatePath("twice::add"))
    );

    // The runtime's own syscalls come first, and libraries' follow in order.
    use hex_vm::Syscalls;
    let libraries = Builder::new().with::<Counter>().build().unwrap();
    let code = |path| libraries.find(path).map(|found| found.code);
    assert_eq!(code("core::runtime::gc_collect"), Some(0));
    assert_eq!(code("core::runtime::write"), Some(1));
    assert_eq!(code("test::wait"), Some(3));
    assert_ne!(
        libraries.fingerprint(),
        Libraries::<i64>::runtime().unwrap().fingerprint()
    );
}

// rule: 12.4.1
#[test]
fn a_set_runs_only_under_the_libraries_it_was_linked_against() {
    let libraries = Builder::new().with::<Counter>().build().unwrap();
    let functions = [Function {
        ty: FnType::Hxvm { entry_pc: 0 },
        narg: 0,
        nret: 0,
        nreg: 0,
        handlers: HandlerSpan::default(),
    }];
    let code = [ret()];
    let raw = RawModule {
        name: "empty",
        instructions: &code,
        functions: &functions,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &[],
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let other = Libraries::<i64>::runtime().unwrap();
    assert!(matches!(
        Runtime::new(set.view(), config.clone(), &[], &other),
        Err(Error::LibrariesMismatch)
    ));
    let rebuilt = Builder::new().with::<Counter>().build().unwrap();
    assert!(Runtime::new(set.view(), config, &[], &rebuilt).is_ok());
}

// rule: 12.3.12, 12.3.18
#[test]
fn resources_are_plain_and_their_own() {
    use crate::{
        finalizer_fn,
        library::{LibraryError, Owned, Resource},
        types::{HexString, HexType},
    };

    #[derive(Clone, Copy, HexType)]
    #[hex(name = "res::Handle")]
    struct Handle {
        id: i64,
    }
    impl Resource for Handle {}
    #[derive(Clone, Copy, HexType)]
    #[hex(name = "res::Named")]
    struct Named {
        name: HexString,
    }
    impl Resource for Named {}
    #[derive(Clone, Copy, HexType)]
    #[hex(name = "other::Elsewhere")]
    struct Elsewhere {
        id: i64,
    }
    impl Resource for Elsewhere {}
    fn drop_handle(_: &mut i64, _: Owned<Handle>) {}
    fn drop_named(_: &mut i64, _: Owned<Named>) {}
    fn drop_elsewhere(_: &mut i64, _: Owned<Elsewhere>) {}

    struct Good;
    impl Library<i64> for Good {
        const PACKAGE: Source = Source { name: "res", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.resource(finalizer_fn!(drop_handle));
        }
    }
    struct Holding;
    impl Library<i64> for Holding {
        const PACKAGE: Source = Source { name: "res", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.resource(finalizer_fn!(drop_named));
        }
    }
    struct Outside;
    impl Library<i64> for Outside {
        const PACKAGE: Source = Source { name: "res", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.resource(finalizer_fn!(drop_elsewhere));
        }
    }
    struct Twice;
    impl Library<i64> for Twice {
        const PACKAGE: Source = Source { name: "res", files: &[] };

        fn bind(b: &mut Binder<i64>) {
            b.resource(finalizer_fn!(drop_handle))
                .resource(finalizer_fn!(drop_handle));
        }
    }
    let error = |libraries: Result<Libraries<i64>, LibraryError>| libraries.err();
    let libraries = Builder::new()
        .with::<Good>()
        .build()
        .expect("`Handle` is plain data of its package");
    assert_eq!(
        hex_link::Bindings::resources(&libraries).collect::<Vec<_>>(),
        ["res::Handle"]
    );
    assert_eq!(
        error(Builder::new().with::<Holding>().build()),
        Some(LibraryError::ResourceHoldsAddresses("res::Named"))
    );
    assert_eq!(
        error(Builder::new().with::<Outside>().build()),
        Some(LibraryError::OutsidePackage { package: "res", path: "other::Elsewhere" })
    );
    assert_eq!(
        error(Builder::new().with::<Twice>().build()),
        Some(LibraryError::DuplicatePath("res::Handle"))
    );
}

#[test]
fn memory_handles_from_the_program_never_overflow() {
    // A slice the program hands a handler may hold any address and length.
    let mut memory = vec![0u8; 4096];
    let registers = [0u64; 8];
    let mut m = crate::library::Memory::new(&mut memory, &registers);
    let far = crate::types::SliceMut::<i64>::from_parts(u64::MAX - 8, 4).unwrap();
    assert!(matches!(m.set(far, 3, 1), Err(hex_vm::Trap::MemoryOOB)));
    let wide = crate::types::Slice::<u8>::from_parts(16, u64::MAX).unwrap();
    assert!(matches!(m.bytes(wide), Err(hex_vm::Trap::MemoryOOB)));
    let fine = crate::types::SliceMut::<u8>::from_parts(16, 4).unwrap();
    assert!(matches!(m.bytes_mut(fine).map(|bytes| bytes.len()), Ok(4)));
}

#[test]
fn outcomes_carry_a_steps_stop_on() {
    fn halves(n: i64) -> crate::library::Outcome<i64, u64> {
        match n {
            0 => crate::library::Outcome::Suspend(7),
            n if n < 0 => crate::library::Outcome::Trap(hex_vm::Trap::Host(9)),
            n => crate::library::Outcome::Continue(n / 2),
        }
    }
    fn quarters(n: i64) -> crate::library::Outcome<i64, u64> {
        let half = crate::hex_try!(halves(n));
        let checked: Result<i64, hex_vm::Trap> = Ok(half);
        crate::library::Outcome::Continue(crate::hex_try!(checked) / 2)
    }
    assert!(matches!(quarters(8), crate::library::Outcome::Continue(2)));
    assert!(matches!(quarters(0), crate::library::Outcome::Suspend(7)));
    assert!(matches!(
        quarters(-1),
        crate::library::Outcome::Trap(hex_vm::Trap::Host(9))
    ));
}
