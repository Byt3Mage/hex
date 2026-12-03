use hex_vm::{
    FnType, Function, HandlerSpan, Imm8, Instruction, Module, ModuleSet, RawModule, add, and, call, copy, jeq, jmp,
    jne, load, loadi, loadw, ret, store, subi, throw,
};

use crate::{
    Config, Runtime,
    gc::{self, ShapeTable},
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

#[test]
fn collections_reclaim_memory_under_churn() {
    let mut shapes = ShapeTable::new();
    let node = shapes.add_struct(16, &[0], &[]);

    let code = churn(200_000, node.0 as i64);
    let functions = [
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
    ];
    let raw = RawModule {
        name: "churn",
        instructions: &code,
        functions: &functions,
        handlers: &[],
        imports: &[],
        exports: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSet::single(&module).unwrap();

    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set, config, &shapes);
    runtime.execute(0, 0, &[]).unwrap();

    let (_, task) = runtime.host.scheduler.tasks.iter().next().unwrap();
    // The last chain holds the nodes created with remaining = 64..=1.
    assert_eq!(task.vm.registers(..1), &[(1..=64).sum::<u64>()]);
    let stats = gc::Gc::open(&mut runtime.memory).unwrap().stats().unwrap();
    assert!(stats.used < (200_000 * 16), "used {} bytes", stats.used);
}
