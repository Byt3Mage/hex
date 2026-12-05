use std::hint::black_box;

use criterion::{Criterion, criterion_group, criterion_main};
use hex_vm::{
    FnType, Frame, Function, FunctionId, HandlerSpan, Host, Imm8, Instruction, Module, ModuleSet, RawModule,
    RunOutcome, add, args, call, jslt, loadi, ret, subi, word,
};

type Regs = [word; 1024];
type Frames = [Frame; 1024];
type VM<'a> = hex_vm::VM<&'a mut Regs, &'a mut Frames>;

const FIB: FunctionId = 0;

const fn imm(v: i64) -> Imm8 {
    match Imm8::from_int(v) {
        Some(i) => i,
        None => panic!("immediate out of range"),
    }
}

/// pc of the `ret` that ends `fib`.
const END: Instruction = 8;
const BRANCH: [Instruction; 2] = jslt(0, 1, END);

/// fib(n): R0 = n on entry, R0 = result on return.
///
/// ```text
/// 0     loadi R1, $2
/// 1..2  jslt  R0, R1, @8      n < 2 -> return n
/// 3     subi  R1, R0, $1
/// 4     call  R1, #fib        R1 = fib(n - 1)
/// 5     subi  R2, R0, $2
/// 6     call  R2, #fib        R2 = fib(n - 2)
/// 7     add   R0, R1, R2
/// 8     ret
/// ```
static CODE: [Instruction; 9] = [
    loadi(1, 2),
    BRANCH[0],
    BRANCH[1],
    subi(1, 0, imm(1)),
    call(1, FIB as Instruction),
    subi(2, 0, imm(2)),
    call(2, FIB as Instruction),
    add(0, 1, 2),
    ret(),
];

static FUNCTIONS: [Function; 1] = [Function {
    ty: FnType::Hxvm { entry_pc: 0 },
    narg: 1,
    nret: 1,
    nreg: 3,
    handlers: HandlerSpan { start: 0, end: 0 },
}];

fn run_fib(vm: &mut VM, set: ModuleSet<'_>, host: &mut impl Host<Suspend = !>, mem: &mut [u8], n: i64) -> i64 {
    vm.set_entry(set, 0, FIB, args![n]).expect("valid entry");
    match hex_vm::run(vm.runner(), set, host, mem).expect("run without error") {
        RunOutcome::Completed => vm.registers[0] as i64,
        other => panic!("unexpected outcome: {other:?}"),
    }
}

fn fib_bench(c: &mut Criterion) {
    let module = Module::verify_alloc(RawModule {
        name: "fib",
        instructions: &CODE,
        functions: &FUNCTIONS,
        handlers: &[],
        imports: &[],
        exports: &[],
        data: &[],
        relocations: &[],
    })
    .expect("fib module verifies");
    let set = ModuleSet::single(&module, &0).expect("single-module set");

    let mut regs: Box<Regs> = Box::new([0; 1024]);
    let mut frames: Box<Frames> = Box::new([Frame::default(); 1024]);
    let mut vm = hex_vm::VM::new(&mut *regs, &mut *frames, ());
    let mut mem: [u8; 0] = [];

    assert_eq!(run_fib(&mut vm, set, &mut (), &mut mem, 30), 832_040);

    c.bench_function("fib(30)", |b| {
        b.iter(|| run_fib(&mut vm, set, &mut (), &mut mem, black_box(30)))
    });
}

criterion_group!(benches, fib_bench);
criterion_main!(benches);
