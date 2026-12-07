use hex_vm::{
    FnType, Function, HandlerSpan, Imm8, Instruction, Module, ModuleSetBuf, RawModule, Syscall, add, addi, and, call,
    copy, jeq, jmp, jne, load, loadi, loadw, ret, store, subi, syscall, throw, word,
};

use crate::{
    Config, Error, Runtime,
    gc::{self, ShapeTable},
    library::{Builder, Context, Libraries, Library, Reply},
    syscall_fn,
    types::signature,
    vm::Trap,
};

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
            ty: FnType::Native { ptr: gc::gc_alloc },
            narg: 2,
            nret: 1,
            nreg: 2,
            handlers: HandlerSpan::default(),
        },
    ]
}

#[test]
fn collections_reclaim_memory_under_churn() {
    let mut shapes = ShapeTable::new();
    let node = shapes.add_struct(16, &[0], &[]);

    let code = churn(200_000, node.0 as i64);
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
    let libraries = Libraries::default();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &shapes, &libraries).unwrap();
    runtime.execute(&mut (), 0, 0, &[]).unwrap();

    // The last chain holds the nodes created with remaining = 64..=1.
    assert_eq!(runtime.results(1), &[(1..=64).sum::<u64>()]);
    let stats = runtime.gc().unwrap().stats().unwrap();
    assert!(stats.used < (200_000 * 16), "used {} bytes", stats.used);
}

#[test]
fn shadow_stack_keeps_objects_alive() {
    let mut shapes = ShapeTable::new();
    let node = shapes.add_struct(16, &[0], &[]);

    let code = stack_root(node.0 as i64);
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
    let libraries = Libraries::default();
    let set = ModuleSetBuf::link(vec![module], &libraries, gc::RESERVED as word).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &shapes, &libraries).unwrap();
    runtime.execute(&mut (), 0, 0, &[]).unwrap();

    assert_eq!(runtime.results(1), &[42]);
    let gc = runtime.gc().unwrap();
    assert_eq!(gc.stack_pointer().unwrap(), gc.stack().unwrap().hi);
}

/// A library of two syscalls on a counter in the embedder's state: `test::add`, which adds
/// its argument to the counter and gives the new count, and `test::wait`, which suspends with
/// the count and gives the value the run is resumed with.
struct Counter;

impl Library<i64> for Counter {
    fn install(b: &mut Builder<i64>) {
        b.package("test", &[])
            .syscall("test::add", syscall_fn!(add_to))
            .syscall("test::wait", syscall_fn!(wait));
    }
}

fn add_to(cx: &mut Context<i64>, n: i64) -> Result<i64, Trap> {
    *cx.state += n;
    Ok(*cx.state)
}

fn wait(cx: &mut Context<i64>) -> Result<Reply<i64>, Trap> {
    Ok(Reply::Suspend(*cx.state as u64))
}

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
    let mut runtime = Runtime::new(set.view(), config, &ShapeTable::new(), &libraries).unwrap();

    let mut count = 10;
    assert!(matches!(
        runtime.execute(&mut count, 0, 0, &[]),
        Err(Error::Suspended(15))
    ));
    assert!(matches!(runtime.resume(&mut count, true), Err(Error::ResumeType)));
    runtime.resume(&mut count, 100i64).unwrap();
    assert_eq!(runtime.results(1), &[115]);
    assert!(matches!(runtime.resume(&mut count, 1i64), Err(Error::NotSuspended)));
}

#[test]
fn library_paths_are_their_own() {
    struct Clash;
    impl Library<i64> for Clash {
        fn install(b: &mut Builder<i64>) {
            b.package("clash", &[]).syscall("clash::add", syscall_fn!(add_to));
            b.package("test", &[]);
        }
    }
    struct Outside;
    impl Library<i64> for Outside {
        fn install(b: &mut Builder<i64>) {
            b.package("outside", &[]).syscall("core::add", syscall_fn!(add_to));
        }
    }
    struct Reserved;
    impl Library<i64> for Reserved {
        fn install(b: &mut Builder<i64>) {
            b.package("core", &[]);
        }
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

    // The runtime's own syscalls come first, and libraries' follow in order.
    use hex_vm::Syscalls;
    let libraries = Builder::new().with::<Counter>().build().unwrap();
    let code = |path| libraries.find(path).map(|found| found.code);
    assert_eq!(code("core::runtime::gc_collect"), Some(0));
    assert_eq!(code("core::runtime::write"), Some(1));
    assert_eq!(code("test::wait"), Some(3));
    assert_ne!(libraries.fingerprint(), Libraries::<i64>::default().fingerprint());
}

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
    let other = Libraries::<i64>::default();
    assert!(matches!(
        Runtime::new(set.view(), config.clone(), &ShapeTable::new(), &other),
        Err(Error::LibrariesMismatch)
    ));
    let rebuilt = Builder::new().with::<Counter>().build().unwrap();
    assert!(Runtime::new(set.view(), config, &ShapeTable::new(), &rebuilt).is_ok());
}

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
        fn install(b: &mut Builder<i64>) {
            b.package("res", &[]).resource(finalizer_fn!(drop_handle));
        }
    }
    struct Holding;
    impl Library<i64> for Holding {
        fn install(b: &mut Builder<i64>) {
            b.package("res", &[]).resource(finalizer_fn!(drop_named));
        }
    }
    struct Outside;
    impl Library<i64> for Outside {
        fn install(b: &mut Builder<i64>) {
            b.package("res", &[]).resource(finalizer_fn!(drop_elsewhere));
        }
    }
    struct Twice;
    impl Library<i64> for Twice {
        fn install(b: &mut Builder<i64>) {
            b.package("res", &[])
                .resource(finalizer_fn!(drop_handle))
                .resource(finalizer_fn!(drop_handle));
        }
    }
    let error = |libraries: Result<Libraries<i64>, LibraryError>| libraries.err();
    let libraries = Builder::new()
        .with::<Good>()
        .build()
        .expect("`Handle` is plain data of its package");
    assert_eq!(libraries.resources().collect::<Vec<_>>(), ["res::Handle"]);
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
