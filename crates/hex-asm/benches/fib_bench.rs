use criterion::{Criterion, criterion_group, criterion_main};
use hex_vm::{Frame, Host, Module, word};

type Regs = [word; 1024];
type Frames = [Frame; 1024];
type VM<'a> = hex_vm::VM<&'a mut Regs, &'a mut Frames>;

fn run_fib(vm: &mut VM, program: &Module, host: &mut impl Host, mem: &mut [u8], n: i64) -> i64 {
    todo!()
}

fn fib_bench(c: &mut Criterion) {}

criterion_group!(benches, fib_bench);
criterion_main!(benches);
