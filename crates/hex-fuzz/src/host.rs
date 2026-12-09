//! The host's side of calls, given arguments and memory no compiled program
//! would give it, for checking that it never panics: every syscall and
//! native the runtime installs, every built-in `HexType` and the `Memory`
//! handlers read through must give a value or a trap, whatever the
//! registers hold and however memory was changed.
//!
//! A case runs a generated program's `main` first, so the heap holds the
//! objects a real run leaves, then calls the host with words drawn from
//! edges, small numbers and addresses inside memory, and between calls
//! changes bytes of memory, the collector's own words included.

use hex_runtime::{
    Config, Runtime,
    library::Libraries,
    probe::HostCall,
    types::{Bytes, HexList, HexString, HexType, Ref, RefMut, Slice, SliceMut, Str, Words},
    vm::{Trap, word},
};

use crate::mutate::Rng;

/// Host calls made in one case.
const CALLS: usize = 400;

/// What a fuzzed host call may run: the program's output is dropped.
pub type State = Vec<u8>;

/// Makes `CALLS` host calls on `runtime`, whose memory is `memory_len`
/// bytes, changing memory between them, and reads values of every
/// built-in type from words and bytes drawn the same way.
pub fn fuzz(rng: &mut Rng, runtime: &mut Runtime<'_, State>, libraries: &Libraries<State>) {
    let calls: Vec<HostCall> = libraries.host_calls();
    let memory_len = runtime.memory_mut().len();
    let mut state = State::new();
    for n in 0..CALLS {
        if rng.below(4) == 0 {
            corrupt(rng, runtime.memory_mut());
        }
        if let Some(call) = calls.get(rng.below(calls.len().max(1))) {
            let args: Vec<word> = (0..call.narg).map(|_| arg(rng, memory_len)).collect();
            eprintln!("call {n}: {} {args:?}", call.path);
            let _ = runtime.call_host(&mut state, call, &args);
        }
        let words: Vec<word> = (0..rng.below(6)).map(|_| arg(rng, memory_len)).collect();
        let bytes: Vec<u8> = (0..rng.below(48)).map(|_| rng.next() as u8).collect();
        eprintln!("values {n}: {words:?} {bytes:?}");
        values(&words, &bytes);
        handles(runtime, &words);
    }
}

/// A word for an argument: an edge, a small number, an address inside
/// memory or near its end, or any word.
fn arg(rng: &mut Rng, memory_len: usize) -> word {
    let len = memory_len as word;
    match rng.below(6) {
        0 => *rng.pick(&[0, 1, 7, 8, u64::MAX, i64::MIN as u64, i64::MAX as u64]),
        1 => rng.next() % 64,
        2 | 3 => rng.next() % len.max(1),
        4 => len.wrapping_sub(rng.next() % 64),
        _ => rng.next(),
    }
}

/// Changes a few bytes of memory, more often among the low addresses that
/// hold the collector's words and the shape table.
fn corrupt(rng: &mut Rng, memory: &mut [u8]) {
    if memory.is_empty() {
        return;
    }
    for _ in 0..(1 + rng.below(4)) {
        let at = match rng.below(2) {
            0 => rng.below(memory.len().min(4096)),
            _ => rng.below(memory.len()),
        };
        memory[at] = match rng.below(3) {
            0 => 0,
            1 => 0xFF,
            _ => rng.next() as u8,
        };
    }
}

/// Every built-in type, loaded from `words` and read from `bytes`.
fn values(words: &[word], bytes: &[u8]) {
    fn both<T: HexType>(words: &[word], bytes: &[u8]) {
        let _ = T::load(Words::new(words));
        let _ = T::read(Bytes::new(bytes));
        let _ = Words::new(words).load::<T>(1);
        let _ = Bytes::new(bytes).read::<T>(3);
    }
    both::<i8>(words, bytes);
    both::<u16>(words, bytes);
    both::<i32>(words, bytes);
    both::<u64>(words, bytes);
    both::<()>(words, bytes);
    both::<bool>(words, bytes);
    both::<char>(words, bytes);
    both::<f32>(words, bytes);
    both::<f64>(words, bytes);
    both::<[i16; 3]>(words, bytes);
    both::<Option<i32>>(words, bytes);
    both::<Option<bool>>(words, bytes);
    both::<Option<Ref<u8>>>(words, bytes);
    both::<Option<Str>>(words, bytes);
    both::<Ref<i64>>(words, bytes);
    both::<RefMut<i64>>(words, bytes);
    both::<Str>(words, bytes);
    both::<Slice<i64>>(words, bytes);
    both::<SliceMut<u8>>(words, bytes);
    both::<HexList<i64>>(words, bytes);
    both::<HexString>(words, bytes);
    both::<Option<[Option<char>; 2]>>(words, bytes);
}

/// Handles loaded from `words`, read and written through `Memory` as a
/// native reads and writes them.
fn handles(runtime: &mut Runtime<'_, State>, words: &[word]) {
    let load = |at: usize| Words::new(words.get(at..).unwrap_or_default());
    runtime.with_memory(|memory| {
        // Each gives a value or a trap; which one is not checked.
        let _: [Result<(), Trap>; 12] = [
            Ref::<i64>::load(load(0)).and_then(|r| memory.read(r).map(drop)),
            Ref::<HexString>::load(load(0)).and_then(|r| memory.read(r).map(drop)),
            RefMut::<i32>::load(load(1)).and_then(|r| memory.write(r, 7)),
            Str::load(load(0)).and_then(|s| memory.str(s).map(drop)),
            Slice::<i64>::load(load(1)).and_then(|s| memory.get(s, 2).map(drop)),
            Slice::<Option<char>>::load(load(0))
                .and_then(|s| memory.iter(s).map(|items| items.take(64).for_each(drop))),
            SliceMut::<u16>::load(load(2)).and_then(|s| memory.set(s, 0, 9)),
            HexString::load(load(0)).and_then(|s| memory.text(s).map(drop)),
            Slice::<u8>::load(load(1)).and_then(|s| memory.bytes(s).map(drop)),
            memory.new_string("hex", ()).map(drop),
            memory.new_list(&[1i64, 2, 3], ()).map(drop),
            memory.alloc(5i64, ()).map(drop),
        ];
    });
}

/// A runtime for `modules`, `image`'s program linked with `libraries`,
/// after the `main` of package `name` ran, if it has one, in 4 MiB of
/// memory, so changed bytes often land among live objects; `None` when the
/// runtime cannot be set up.
pub fn runtime<'m>(
    modules: &'m hex_runtime::vm::ModuleSetBuf<'m>,
    image: &hex_link::Image,
    libraries: &'m Libraries<State>,
    name: &str,
) -> Option<Runtime<'m, State>> {
    let config = Config { memory_size: 4 << 20, ..Config::default() };
    let mut runtime = Runtime::new(modules.view(), config, image.shapes(), libraries).ok()?;
    let mut state = State::new();
    if let Ok(main) = runtime.function::<(), i64>(name, "main") {
        let _ = runtime.call(&mut state, main, ());
    } else if let Ok(main) = runtime.function::<(), ()>(name, "main") {
        let _ = runtime.call(&mut state, main, ());
    }
    Some(runtime)
}
