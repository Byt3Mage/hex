//! Checked arithmetic: `ADDO`..`UMULO` give the result, or throw the word
//! that follows them when it leaves the 64-bit range, as `THROW` would.

use alloc::vec::Vec;

use crate::{
    Error, FnType, Frame, Function, HandlerSpan, Host, Instruction, Module, ModuleSet, RawModule, RunOutcome, Trap, VM,
    addo, loadw, mulo, ret, run, subo, uaddo, umulo, usubo, word,
};

/// The checked opcodes' encoders, each taking `dst, a, b, thrown`.
type Encoder = fn(u8, u8, u8, u32) -> [Instruction; 2];

const FUNCTIONS: [Function; 1] = [Function {
    ty: FnType::Hxvm { entry_pc: 0 },
    narg: 0,
    nret: 1,
    nreg: 3,
    handlers: HandlerSpan { start: 0, end: 0 },
}];

struct NoHost;

impl Host for NoHost {
    type Suspend = !;

    fn syscall(&mut self, _: crate::Syscode, _: crate::Ctx) -> Result<crate::Flow<Self::Suspend>, Error> {
        unreachable!("NoHost has no syscall")
    }
}

/// Runs `r0 = a op b`, throwing 7 on overflow, and gives the outcome and
/// `r0`.
fn compute(op: Encoder, a: word, b: word) -> (RunOutcome<!>, word) {
    let mut code: Vec<u32> = Vec::new();
    code.extend(loadw(1, a));
    code.extend(loadw(2, b));
    code.extend(op(0, 1, 2, 7));
    code.push(ret());
    let raw = RawModule {
        name: "m",
        instructions: &code,
        functions: &FUNCTIONS,
        handlers: &[],
        imports: &[],
        exports: &[],
        syscalls: &[],
        data: &[],
        relocations: &[],
    };
    let module = Module::verify_alloc(raw).unwrap();
    let set = ModuleSet::single(&module, &0).unwrap();
    let mut regs = [0; 8];
    let mut frames = [Frame::default(); 4];
    let mut vm = VM::new(&mut regs, &mut frames, ());
    vm.set_entry(set, 0, 0, &[]).unwrap();
    let mut memory = [0u8; 8];
    let outcome = run(vm.runner(), set, &mut NoHost, &mut memory).unwrap();
    (outcome, vm.registers[0])
}

/// Whether `outcome` is the throw of 7.
fn threw(outcome: RunOutcome<!>) -> bool {
    matches!(outcome, RunOutcome::Trapped(Trap::UncaughtThrow(7)))
}

#[test]
fn results_in_range_are_written() {
    let min = i64::MIN as word;
    let cases: [(Encoder, word, word, word); 6] = [
        (addo, (-5i64) as word, 3, (-2i64) as word),
        (subo, min + 1, 1, min),
        (mulo, (-4i64) as word, 5, (-20i64) as word),
        (uaddo, u64::MAX - 1, 1, u64::MAX),
        (usubo, 9, 9, 0),
        (umulo, 1 << 32, (1 << 31) + 1, (1 << 63) + (1 << 32)),
    ];
    for (op, a, b, expected) in cases {
        let (outcome, value) = compute(op, a, b);
        assert!(matches!(outcome, RunOutcome::Completed));
        assert_eq!(value, expected);
    }
}

#[test]
fn results_out_of_range_throw_the_next_word() {
    let (max, min) = (i64::MAX as word, i64::MIN as word);
    let cases: [(Encoder, word, word); 7] = [
        (addo, max, 1),
        (subo, min, 1),
        (mulo, min, (-1i64) as word),
        (mulo, 1 << 32, 1 << 31),
        (uaddo, u64::MAX, 1),
        (usubo, 0, 1),
        (umulo, 1 << 32, 1 << 32),
    ];
    for (op, a, b) in cases {
        assert!(threw(compute(op, a, b).0));
    }
}
