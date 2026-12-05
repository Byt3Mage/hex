use hex_vm::{
    FnType, Function, HandlerSpan, Imm8, Instruction, Module, ModuleSet, RawModule, add, addi, and, call, copy, jeq,
    jmp, jne, load, loadi, loadw, ret, store, subi, throw, word,
};

use crate::{
    Config, Runtime,
    gc::{self, ShapeTable},
    host::HostModule,
    syscode,
};

const ALLOC: Instruction = 1;
const COLLECT: Instruction = 2;

/// Allocates `count` nodes in a heap far smaller than their total size. Each node links to
/// the previous one, and the chain is cut whenever the remaining count is a multiple of 64,
/// so only the newest chain stays reachable. Allocation failures go through `GC_COLLECT` and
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
    code.push(call(4, COLLECT));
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
        call(4, COLLECT),
        loadi(0, 64),
    ];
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

/// The function table both tests use: function 0 runs the test's code, function 1 is the
/// collector's allocator, and function 2 is `GC_COLLECT`.
fn functions() -> [Function; 3] {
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
        Function {
            ty: FnType::Host { syscode: syscode::GC_COLLECT },
            narg: 0,
            nret: 0,
            nreg: 0,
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
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSet::single(&module, &(gc::RESERVED as word)).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set, config, &shapes, &HostModule::new()).unwrap();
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
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSet::single(&module, &(gc::RESERVED as word)).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set, config, &shapes, &HostModule::new()).unwrap();
    runtime.execute(&mut (), 0, 0, &[]).unwrap();

    assert_eq!(runtime.results(1), &[42]);
    let gc = runtime.gc().unwrap();
    assert_eq!(gc.stack_pointer().unwrap(), gc.stack().unwrap().hi);
}
