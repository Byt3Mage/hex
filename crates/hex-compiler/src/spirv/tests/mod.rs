//! Shaders that are made, checked by `spirv-val` where that is installed, and run by a machine of
//! our own (`machine`). What is right is worked out at compile time by the same code.

mod machine;

use std::{
    io::Write,
    process::{Command, Stdio},
};

use crate::{
    bodies::tests::file,
    library::tests::{add_libraries, add_library},
};
use machine::{Machine, START};

/// The shaders of a program that uses `gpu`, or its errors with their notes, as messages
fn shaders_of(text: &str) -> Result<Vec<Vec<u32>>, Vec<String>> {
    shaders_for(text, false)
}

/// The same, for a debug build or a release build
fn shaders_for(text: &str, is_debug: bool) -> Result<Vec<Vec<u32>>, Vec<String>> {
    let mut p = file(text);
    p.db.is_debug = is_debug;
    let app = p.app;
    let gpu = add_library(&mut p.db, "gpu");
    let math = add_library(&mut p.db, "math");
    let [base, std] = add_libraries(&mut p.db);
    for library in [gpu, math, base, std] {
        p.db.add_dependency(app, library).expect("no cycle");
    }
    let found = p.db.diagnostics(app);
    if !found.is_empty() {
        return Err(found.iter().map(|error| error.kind.to_string()).collect());
    }
    assert!(p.db.diagnostics(gpu).is_empty());
    let made: Vec<Vec<u32>> = p.db.shaders().iter().map(|shader| shader.words.clone()).collect();
    made.iter().for_each(|words| is_valid(words));
    Ok(made)
}

/// Asks `spirv-val`, where there is one.
fn is_valid(words: &[u32]) {
    let mut command = Command::new("spirv-val");
    command.args(["--target-env", "vulkan1.3", "--scalar-block-layout", "-"]);
    let started = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let Ok(mut running) = started else { return };
    let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    running
        .stdin
        .take()
        .expect("it is piped")
        .write_all(&bytes)
        .expect("it reads all");
    let done = running.wait_with_output().expect("it ends");
    let said = String::from_utf8_lossy(&[done.stdout, done.stderr].concat()).into_owned();
    // One from before 2026 does not know `OpAbortKHR`.
    assert!(done.status.success() || said.contains("5120"), "{said}");
}

/// Runs the only shader of the program for so many threads. It is given a `SliceMut` and a
/// `Slice(u32)` with `given`, and the words that it wrote are returned, `words` for each thread.
fn run(text: &str, threads: u32, words: u32, given: &[u32]) -> Vec<Vec<u32>> {
    run_in_waves(u32::MAX, text, threads, words, given)
}

/// The same on a GPU that runs so many threads of a group together
fn run_in_waves(wave: u32, text: &str, threads: u32, words: u32, given: &[u32]) -> Vec<Vec<u32>> {
    let made = shaders_of(text).expect("no errors");
    let [shader] = &made[..] else { panic!("{} shaders", made.len()) };
    let machine = ran(shader, wave, threads, words, given);
    let all: Vec<u32> = machine.memory[..((threads * words * 4) as usize)]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&word| u32::from_le_bytes(word))
        .collect();
    all.chunks(words as usize).map(<[u32]>::to_vec).collect()
}

/// The machine that has run `shader` so
fn ran(shader: &[u32], wave: u32, threads: u32, words: u32, given: &[u32]) -> Machine {
    let size = threads * words * 4;
    // What nothing was written to is easy to see.
    let mut memory = vec![0xaa; size as usize];
    memory.extend(given.iter().flat_map(|word| word.to_le_bytes()));
    let mut machine = Machine::new(shader, memory);
    machine.wave = wave;
    let high = (START >> 32) as u32;
    machine.run(threads, &[0, high, threads, 0, size, high, given.len() as u32, 0]);
    machine
}

/// The line and the column where `part` is first in `text`
fn place_of(text: &str, part: &str) -> (usize, usize) {
    let at = text.find(part).expect("it is there");
    let before = &text[..at];
    let line = before.matches('\n').count() + 1;
    (line, at - before.rfind('\n').map_or(0, |at| at + 1) + 1)
}

/// What `gpu::trap_in` makes of a report, as it is shown
fn read(report: &[u8]) -> String {
    let text = format!(
        "fn show() {{
            trap := gpu::trap_in(&{report:?}) catch @panic(\"nothing\");
            @panic(\"{{trap}}\");
        }}
        const SHOWN: void = show();"
    );
    let found = shaders_of(&text).expect_err("it panics");
    let said = found[0].strip_prefix("panic: ").expect("a panic");
    said.split(", while computing")
        .next()
        .expect("a first part")
        .to_string()
}

/// Whether `work` of the case gives in a shader what it gives at compile time.
fn is_same(case: &str, words: u32) {
    const THREADS: u32 = 24;
    let text = format!(
        "{case}
use gpu::{{compute, Compute, Slice, SliceMut, ThreadId}};
const GIVEN: [u32; 5] = [3, 14, 159, 26, 5];
const WANT: [[u32; WORDS]; {THREADS}] = {{
    mut all := [[0u32 ** WORDS] ** {THREADS}];
    for i in 0..{THREADS}usize {{ all[i] = work(i as u32, &GIVEN); }}
    all
}};
struct Args {{ out: SliceMut(struct {{ [u32; WORDS], [u32; WORDS] }}), given: Slice(u32) }}
fn shade(mut args: Args, id: ThreadId) {{
    if id.x >= args.out.len() {{ return; }}
    args.out[id] = .{{ work(id.x, &args.given), WANT[id.x] }};
}}
const SHADE: Compute(Args) = compute(shade, [8]);
pub fn main() {{ _ := &SHADE; }}
"
    );
    for (thread, all) in run(&text, THREADS, 2 * words, &[3, 14, 159, 26, 5]).iter().enumerate() {
        let (made, want) = all.split_at(words as usize);
        assert_eq!(made, want, "in the thread {thread}");
    }
}

// rule: 14.9.1, 14.9.2, 14.9.15, 14.9.17, 11.16.23, 11.17.1
#[test]
fn shaders_do_what_the_program_says() {
    is_same(include_str!("../cases/flow.hxl"), 24);
    is_same(include_str!("../cases/numbers.hxl"), 40);
    is_same(include_str!("../cases/values.hxl"), 40);
    is_same(include_str!("../cases/paths.hxl"), 8);
    is_same(include_str!("../cases/math.hxl"), 48);
}

// rule: 14.9.13
#[test]
fn memory_has_every_form_of_value() {
    const THREADS: u32 = 20;
    let case = include_str!("../cases/memory.hxl");
    let text = format!(
        "{case}
use gpu::{{compute, Compute, SliceMut, ThreadId}};
const WANT: [[u32; WORDS]; {THREADS}] = {{
    mut all := [[0u32 ** WORDS] ** {THREADS}];
    for i in 0..{THREADS}u32 {{
        mut slot := Slot {{ weird: weird(0), words: [0 ** WORDS] }};
        work(i, &mut slot);
        more(i, &mut slot);
        all[i] = slot.words;
    }}
    all
}};
struct Args {{ out: SliceMut(struct {{ Slot, [u32; WORDS] }}) }}
fn shade(mut args: Args, id: ThreadId) {{
    if id.x >= args.out.len() {{ return; }}
    work(id.x, &mut args.out[id].0);
    fence(.acq_rel);
    more(id.x, &mut args.out[id].0);
    args.out[id].1 = WANT[id.x];
}}
const SHADE: Compute(Args) = compute(shade, [4]);
pub fn main() {{ _ := &SHADE; }}
"
    );
    // A `Slot` has 116 words, the last 32 of which say what it holds.
    for (thread, all) in run(&text, THREADS, 148, &[]).iter().enumerate() {
        assert_eq!(all[84..116], all[116..], "in the thread {thread}");
    }
}

const START_OF_ALL: &str = "
    use core::atomic::Atomic;
    use gpu::{compute, compute_unchecked, Compute, Ptr, PtrMut, Slice, SliceMut, ThreadId, ThreadId2, ThreadId3};
    struct A { out: SliceMut([u32; 2]), given: Slice(u32) }
";

/// `body`, the body of `fn shade(mut a: A, id: ThreadId)`, after `decls`, in a program
fn shader(decls: &str, body: &str) -> String {
    format!(
        "{START_OF_ALL}{decls}
        fn shade(mut a: A, id: ThreadId) {{ {body} }}
        const SHADE: Compute(A) = compute(shade, [4]);
        pub fn main() {{ _ := &SHADE; }}"
    )
}

// rule: 14.9.23
#[test]
fn a_check_that_fails_ends_the_thread() {
    const KEPT: u32 = 0xaaaa_aaaa;
    // The first word is written before the check, and the second after it. 5 of 8 threads go on.
    let tries = [
        "xs := [1u32 ** 5]; x := xs[id.x];",
        "x := a.given[id.x];",
        "x := 0xffff_fffb +  id.x; x := x;",
        "x := 4 - id.x;",
        "x := (4 - (id.x as i32)) as u32; if (x as i32) < 0 { @panic(\"below 0\"); }",
        "x := 10 / (if id.x > 4 { 0u32 } else { 1 });",
        "x := 1u32 << (if id.x > 4 { 32u32 } else { id.x });",
        "x := (0x3fff_ffff * id.x);",
        "x := a.given[((id.x + 1) as usize)..5].len() as u32;",
        "x := (251u8 + (id.x as u8)) as u32;",
        // The loop would never end with a 0 from outside the slice.
        "mut x := id.x; while x < 5 { x += a.given[x]; } if id.x > 4 { _ := a.given[id.x]; }",
    ];
    for body in tries {
        let body = body.replace("x := x;", "");
        let text = shader("", &format!("a.out[id][0] = 1; {body} a.out[id][1] = x;"));
        let text = text.replace(
            "mut a: A, id: ThreadId) {",
            "mut a: A, id: ThreadId) { if id.x >= a.out.len() { return; }",
        );
        let made = run(&text, 8, 2, &[1, 1, 1, 1, 1]);
        for (thread, words) in made.iter().enumerate() {
            assert_eq!(words[0], 1, "{body}");
            assert_eq!(
                words[1] != KEPT,
                thread < 5,
                "{body}: the thread {thread} has {}",
                words[1]
            );
        }
    }
}

// rule: 14.9.24
#[test]
fn a_shader_may_have_no_checks() {
    let decls = "
        fn open(mut a: A, id: ThreadId) { a.out[id] = [id.x +% 1, id.x - 1]; if id.x == 3 { @panic(\"it stays\"); } a.out[id][0] = 9; }
        // SAFETY: none of it is true, and the machine has no undefined numbers.
        const OPEN: Compute(A) = unsafe { compute_unchecked(open, [4]) };
    ";
    let text = format!("{START_OF_ALL}{decls} pub fn main() {{ _ := &OPEN; }}");
    let made = run(&text, 4, 2, &[]);
    assert_eq!(made, [[9, u32::MAX], [9, 0], [9, 1], [4, 2]]);
}

// rule: 14.9.9
#[test]
fn threads_have_their_numbers() {
    let text = format!(
        "{START_OF_ALL}
        fn shade(mut a: A, id: ThreadId) {{ a.out[id] = [(id.group * 100) + id.local, id.x]; }}
        const SHADE: Compute(A) = compute(shade, [3]);
        const GROUPS: [u32; 1] = SHADE.groups_for([7]);
        const TWO: [u32; 2] = plane().groups_for([1920, 1080]);
        fn plane(): Compute(A) {{ .{{ code: &[], debug_code: .none, group: [8, 8, 1] }} }}
        comptime {{ if (GROUPS[0] != 3) or (TWO[0] != 240) or (TWO[1] != 135) {{ @panic(\"groups\"); }} }}
        pub fn main() {{ _ := &SHADE; }}"
    );
    assert_eq!(run(&text, 5, 2, &[]), [[0, 0], [1, 1], [2, 2], [100, 3], [101, 4]]);
}

// rule: 14.9.14
#[test]
fn atomics_change_memory() {
    let decls = "struct Count { n: Atomic(u32), most: u32 }";
    let text = shader(decls, "")
        .replace(
            "struct A { out: SliceMut([u32; 2]), given: Slice(u32) }",
            "struct A { out: SliceMut([u32; 2]), count: Ptr(Count) }",
        )
        .replace(
            "{  }",
            "{ n := a.count.n.fetch_add(3, .relaxed); a.out[id] = [n, a.count.most]; }",
        );
    assert_eq!(run(&text, 3, 2, &[10, 77]), [[10, 77], [13, 77], [16, 77]]);
}

/// A program that uses phases, whose shader `make` makes
fn phases(decls: &str, make: &str) -> String {
    format!(
        "use core::atomic::Atomic;
        use gpu::{{compute, compute_shared, compute_shared_unchecked, compute_unchecked, Compute, GroupSliceMut, Slice, SliceMut, ThreadId, ThreadId2}};
        struct A {{ out: SliceMut([u32; 2]), given: Slice(u32) }}
        {decls}
        const SHADE: Compute(A) = {make};
        pub fn main() {{ _ := &SHADE; }}"
    )
}

// rule: 14.9.10, 14.9.11, 11.16.2, 11.16.3, 11.16.5
#[test]
fn phases_give_values_to_the_next() {
    let decls = "
        struct Two { value: f64, is_even: bool }
        impl Copy for Two {}
        impl Clone for Two { fn clone(x: &Self): Self { *x } }
        fn first(a: A, id: ThreadId): Two { .{ value: a.given[id.x] as f64, is_even: (id.x % 2) == 0 } }
        fn second(_: A, all: &[Two; 4], id: ThreadId): u32 {
            other := all[3 - id.local];
            (other.value as u32) + (if other.is_even { 100 } else { 0 })
        }
        fn third(mut a: A, all: &[u32; 4], id: ThreadId) {
            if id.x >= a.out.len() { return; }
            mut total := 0u32;
            for x in all.iter() { total += *x; }
            a.out[id] = [total, all[id.local]];
        }
    ";
    let given = [1, 2, 3, 4, 10, 20, 30, 40];
    let want = [
        [210, 4],
        [210, 103],
        [210, 2],
        [210, 101],
        [300, 40],
        [300, 130],
        [300, 20],
        [300, 110],
    ];
    let make = "compute(first, [4]).then(second).then(third)";
    assert_eq!(run(&phases(decls, make), 8, 2, &given), want);
    let make = "unsafe { compute_unchecked(first, [4]) }.then(second).then(third)";
    assert_eq!(run(&phases(decls, make), 8, 2, &given), want);
}

// rule: 14.9.11, 11.16.4, 11.16.5
#[test]
fn threads_of_a_group_share() {
    let decls = "
        struct Shares { bins: [Atomic(u32); 3], most: Atomic(i32) }
        fn count(a: A, id: ThreadId, s: &Shares) {
            s.bins[(a.given[id.x] % 3) as usize].fetch_add(1, .relaxed);
            s.most.fetch_sub(a.given[id.x] as i32, .relaxed);
        }
        fn show(mut a: A, id: ThreadId, s: &Shares) {
            a.out[id] = [s.bins[(id.local % 3) as usize].load(.relaxed), (-s.most.load(.relaxed)) as u32];
        }
    ";
    for make in [
        "compute_shared([count, show], [4])",
        "unsafe { compute_shared_unchecked([count, show], [4]) }",
    ] {
        let made = run(&phases(decls, make), 8, 2, &[3, 1, 6, 0, 4, 7, 1, 15]);
        assert_eq!(made[..4], [[3, 10], [1, 10], [0, 10], [3, 10]]);
        assert_eq!(made[4..], [[1, 27], [3, 27], [0, 27], [1, 27]]);
    }
}

// rule: 14.9.23
#[test]
fn a_check_that_fails_ends_the_phases_of_the_group() {
    const KEPT: u32 = 0xaaaa_aaaa;
    // A thread of the second group fails in the first phase, and one of the third in the second. One
    // of the fourth fails in the last, which only ends it.
    let decls = "
        fn first(a: A, id: ThreadId): u32 { a.given[if id.x == 3 { 9 } else { 0 }] }
        fn second(a: A, all: &[u32; 2], id: ThreadId): u32 { all[id.local] / (if id.x == 4 { 0 } else { a.given[0] }) }
        fn third(mut a: A, all: &[u32; 2], id: ThreadId) {
            if id.x == 7 { _ := a.given[id.x]; }
            a.out[id] = [all[0], all[1]];
        }
    ";
    let made = run(
        &phases(decls, "compute(first, [2]).then(second).then(third)"),
        8,
        2,
        &[5],
    );
    let did: Vec<bool> = made.iter().map(|words| words[0] != KEPT).collect();
    assert_eq!(did, [true, true, false, false, false, false, true, false]);
}

/// The words that each thread of a shader with the phases `make` wrote, in groups of 8, which are the
/// same for waves of every size. A group is `None` when none of its threads wrote any.
fn reduced<const WORDS: usize>(decls: &str, make: &str, given: &[i32]) -> Vec<Option<[u32; WORDS]>> {
    let given: Vec<u32> = given.iter().map(|&x| x as u32).collect();
    let text = phases(decls, make).replace("[u32; 2]", &format!("[u32; {WORDS}]"));
    let threads = given.len() as u32;
    let of_waves = [1, 3, 5, 8].map(|wave| {
        let made = run_in_waves(wave, &text, threads, WORDS as u32, &given);
        let of_group = |group: &[Vec<u32>]| {
            assert!(
                group.iter().all(|words| *words == group[0]),
                "the threads of a group have the same"
            );
            let words: [u32; WORDS] = group[0][..].try_into().expect("so many words");
            (words != [0xaaaa_aaaa; WORDS]).then_some(words)
        };
        made.chunks(8).map(of_group).collect::<Vec<_>>()
    });
    assert!(of_waves.iter().all(|made| *made == of_waves[0]), "{of_waves:?}");
    of_waves.into_iter().next().unwrap_or_default()
}

// rule: 14.9.30, 11.16.3, 11.16.21, 11.16.22
#[test]
fn a_group_reduces_its_values() {
    let decls = "
        struct All {
            sum: i32, bits: u32, small: i8, wide: i64, float: f32,
            least: i32, most: u32, low: f32, high: f32, flags: [bool; 4],
        }
        fn first(a: A, id: ThreadId): i32 { a.given[id.x] as i32 }
        fn make(v: &gpu::Values(i32, 8)): All {
            .{
                sum: v.sum(|x| *x),
                bits: v.sum(|x| 1u32 << ((*x & 7) as u32)),
                small: v.sum(|x| (*x % 10) as i8),
                wide: v.sum(|x| (*x as i64) << 32),
                float: v.sum(|x| *x as f32),
                least: v.min(|x| *x),
                most: v.max(|x| *x as u32),
                low: v.min(|x| if *x == 2 { f32::from_bits(0x7fc0_0000) } else { *x as f32 }),
                high: v.max(|x| if *x == 2 { f32::from_bits(0x7fc0_0000) } else { *x as f32 }),
                flags: [v.any(|x| *x == 7), v.any(|x| *x > 1000), v.all(|x| *x != 1000), v.all(|x| *x > 2)],
            }
        }
        fn store(mut a: A, all: All, id: ThreadId) {
            mut flags := 0u32;
            for i in 0..4usize { if all.flags[i] { flags |= 1 << i; } }
            a.out[id] = [
                all.sum as u32, all.bits, all.small as u32, (all.wide >> 32) as u32, all.float.to_bits(),
                all.least as u32, all.most, all.low.to_bits(), all.high.to_bits(), flags,
            ];
        }
    ";
    let given = [3, 2, 9, 4, 7, 6, 5, 8, -3, -20, 2, 1000, 40, -5, 60, 70];
    let want = |values: &[i32], flags: u32| {
        let float = |of: fn(f32, f32) -> f32| {
            let known = values.iter().filter(|&&x| x != 2).map(|&x| x as f32);
            known.reduce(of).expect("there are some").to_bits()
        };
        let sum: i32 = values.iter().sum();
        Some([
            sum as u32,
            values.iter().map(|x| 1 << (x & 7)).sum(),
            values.iter().map(|x| x % 10).sum::<i32>() as u32,
            sum as u32,
            (sum as f32).to_bits(),
            values.iter().copied().min().expect("there are some") as u32,
            values.iter().map(|&x| x as u32).max().expect("there are some"),
            float(f32::min),
            float(f32::max),
            flags,
        ])
    };
    let want = [want(&given[..8], 0b0101), want(&given[8..], 0b0000)];
    for make in [
        "compute(first, [8]).reduce(make, store)",
        "unsafe { compute_unchecked(first, [8]) }.reduce(make, store)",
        // A closure is given what it takes.
        "compute(first, [8]).reduce(|v| make(v), store)",
        // And the phase before gives the values.
        "compute(first, [8]).reduce(|v| v.sum(|x| *x), |a, _, id| a.given[id.x] as i32).reduce(make, store)",
    ] {
        assert_eq!(reduced(decls, make, &given), want, "{make}");
    }
}

// rule: 14.9.23, 14.9.30, 11.16.21
#[test]
fn a_sum_that_does_not_fit_ends_the_group() {
    let decls = "
        fn first(a: A, id: ThreadId): u32 { a.given[id.x] }
        fn store(mut a: A, sum: u64, id: ThreadId) { a.out[id] = [sum as u32, (sum >> 32) as u32]; }
    ";
    let sums = |ty: &str, groups: [[i32; 8]; 2]| {
        let make = format!("compute(first, [8]).reduce(|v| v.sum(|x| *x as {ty}) as u64, store)");
        let made: Vec<Option<[u32; 2]>> = reduced(decls, &make, groups.as_flattened());
        let whole = |words: Option<[u32; 2]>| words.map(|[low, high]| i64::from(low) | (i64::from(high) << 32));
        [whole(made[0]), whole(made[1])]
    };
    let group = |first: [i32; 3]| [first[0], first[1], first[2], 0, 0, 0, 0, 0];
    // What only some of them add up to does not count.
    let made = sums("i32", [group([i32::MAX, 1, -1]), group([i32::MAX, 1, 0])]);
    assert_eq!(made, [Some(i32::MAX.into()), None]);
    let made = sums("i32", [group([i32::MIN, 1, -1]), group([i32::MIN, 1, -2])]);
    assert_eq!(made, [Some(i32::MIN.into()), None]);
    let made = sums("u32", [group([-2, 1, 0]), group([-2, 1, 1])]);
    assert_eq!(made, [Some(u32::MAX.into()), None]);
    assert_eq!(
        sums("u8", [group([200, 50, 5]), group([200, 50, 6])]),
        [Some(255), None]
    );
    assert_eq!(sums("i16", [[-4096; 8], [-4097; 8]]), [Some(-32768), None]);
    let made = sums("i64", [[i32::MIN; 8], [-1; 8]]);
    assert_eq!(made, [Some(8 << 31), Some(8 * i64::from(u32::MAX))]);
    let high = "compute(first, [8]).reduce(|v| v.sum(|x| (*x as u64) << 32), store)";
    let made: Vec<Option<[u32; 2]>> = reduced(decls, high, [group([-2, 1, 0]), group([-2, 1, 1])].as_flattened());
    assert_eq!(made, [Some([0, u32::MAX]), None]);
}

// rule: 11.16.21
#[test]
fn values_are_reduced_more_than_once() {
    let decls = "
        fn first(a: A, id: ThreadId): u32 { a.given[id.x] }
        fn store(mut a: A, below: u32, id: ThreadId) { a.out[id] = [below, 1]; }
    ";
    let make = "compute(first, [8]).reduce(|v| { most := v.max(|x| *x); v.sum(|x| most - *x) }, store)";
    let given = [1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9, 9, 10];
    assert_eq!(reduced(decls, make, &given), [Some([28, 1]), Some([7, 1])]);
}

// rule: 14.9.23, 14.9.30
#[test]
fn a_debug_build_says_which_check_of_a_group_failed() {
    let text = phases(
        "
        fn first(a: A, id: ThreadId): u32 { a.given[id.x] }
        fn total(v: &gpu::Values(u32, 2)): u32 {
            v.sum(|x| 100 / *x) + v.sum(|x| *x)
        }
        fn store(mut a: A, sum: u32, id: ThreadId) { a.out[id] = [sum, 1]; }",
        "compute(first, [2]).reduce(total, store)",
    );
    let made = shaders_for(&text, true).expect("no errors");
    for (given, place, what) in [
        ([1, 0], "100 / *x", "division by zero"),
        ([u32::MAX, 5], "v.sum(|x| *x)", "integer overflow"),
    ] {
        let report = ran(&made[1], u32::MAX, 2, 2, &given).report.expect("something is said");
        let (line, column) = place_of(&text, place);
        let said = read(&report);
        let want = format!("app.hxl:{line}:{column}: {what}, in thread ");
        assert!(said.starts_with(&want), "{said}");
    }
}

// rule: 14.9.23, 14.9.24, 14.9.30
#[test]
fn a_check_that_fails_as_a_group_reduces_ends_it() {
    let decls = "
        fn first(a: A, id: ThreadId): u32 { a.given[id.x] }
        fn store(mut a: A, sum: u32, id: ThreadId) { a.out[id] = [sum, 1]; }
        fn known(x: u32): u32 { if x == 0 { @panic(\"there is none\"); } x }
    ";
    let given = [1, 2, 4, 5, 10, 20, 25, 50, 1, 1, 1, 1, 1, 0, 1, 1];
    let divided = given[..8].iter().map(|x| 100 / x).sum::<i32>() as u32;
    let sum = given[..8].iter().sum::<i32>() as u32;
    for (make, want) in [
        ("compute(first, [8]).reduce(|v| v.sum(|x| 100 / *x), store)", divided),
        ("compute(first, [8]).reduce(|v| v.sum(|x| known(*x)), store)", sum),
        (
            "unsafe { compute_unchecked(first, [8]) }.reduce(|v| v.sum(|x| known(*x)), store)",
            sum,
        ),
    ] {
        assert_eq!(reduced(decls, make, &given), [Some([want, 1]), None], "{make}");
    }
}

// rule: 14.9.10, 14.9.15, 11.16.7, 11.16.8, 11.16.13
#[test]
fn one_thread_has_the_id_of_the_group() {
    let decls = "
        fn first(a: A, id: ThreadId): u32 { _ := a; id.x }
        fn sum(mut a: A, all: &[u32; 4], id: ThreadId) {
            if group! := id.first_in_group() {
                mut total := 0u32;
                for x in all.iter() { total += *x; }
                a.sums[group] = [total, group.x];
            }
        }
    ";
    let text = phases(decls, "compute(first, [4]).then(sum)").replace(
        "struct A { out: SliceMut([u32; 2])",
        "struct A { sums: GroupSliceMut([u32; 2])",
    );
    let made = run(&text, 8, 2, &[]);
    assert_eq!(made[..2], [[6, 0], [22, 1]]);
    assert!(made[2..].iter().flatten().all(|&word| word == 0xaaaa_aaaa));
}

// rule: 14.9.10, 14.9.11, 14.9.12, 11.16.16
#[test]
fn phases_that_do_not_fit_are_errors() {
    let first = |decls: &str, make: &str| shaders_of(&phases(decls, make)).expect_err("an error")[0].clone();
    let decls = "
        fn load(a: A, id: ThreadId): f32 { _ := a; id.x as f32 }
        fn add(a: A, all: &[f32; 4], id: ThreadId) { _ := a; _ := all; _ := id; }
        fn ints(a: A, all: &[u32; 4], id: ThreadId) { _ := a; _ := all; _ := id; }
        fn leak(a: A, id: ThreadId): ThreadId { _ := a; id }
        fn texts(a: A, id: ThreadId): &'static str { _ := a; _ := id; \"a\" }
        fn read(a: A, all: &[&'static str; 4], id: ThreadId) { _ := a; _ := all; _ := id; }
        fn optional(a: A, id: ThreadId, s: &?u32) { _ := a; _ := id; _ := s; }
        fn not_zero(a: A, id: ThreadId, s: &[u32 is 1..; 2]) { _ := a; _ := id; _ := s; }
        fn cell(a: A, id: ThreadId, s: &core::cell::UnsafeCell(u32)) { _ := a; _ := id; _ := s; }
    ";
    let all = [
        (
            "compute(load, [4])",
            "expected `Compute(A)`, and this is `Phase(A, f32, ThreadId, 4, 1)`",
        ),
        (
            "compute(load, [4]).then(ints)",
            "expected `fn(A, &[f32; 4], ThreadId): _`, and this is `fn(A, &[u32; 4], ThreadId): void`",
        ),
        (
            "compute(load, [8]).then(add)",
            "expected `fn(A, &[f32; 8], ThreadId): _`, and this is `fn(A, &[f32; 4], ThreadId): void`",
        ),
        ("compute(leak, [4]).then(add)", "`ThreadId` does not implement `Send`"),
        (
            "compute(texts, [4]).then(read)",
            "a `[Uninit(&str); 4]` has a reference or a pointer in it, which leads nowhere in another phase or thread",
        ),
        (
            "compute_shared([optional], [4])",
            "each number that the threads of a group share begins as 0, which may be no value of `?u32`",
        ),
        (
            "compute_shared([not_zero], [4])",
            "each number that the threads of a group share begins as 0, which may be no value of `u32 is 1..`",
        ),
        (
            "compute_shared([cell], [4])",
            "`UnsafeCell(u32)` does not implement `Sync`",
        ),
    ];
    for (make, want) in all {
        assert_eq!(first(decls, make), want, "{make}");
    }
}

// rule: 14.9.23, 11.16.19, 11.16.20
#[test]
fn a_debug_build_says_which_check_failed() {
    let decls = "
        fn checked(x: u32): u32 { if x == 30 { @panic(\"{x} is no number\"); } x }
        #[at_caller] fn known(x: ?u32): u32 { x catch @panic(\"it is none\") }
        fn load(a: A, id: ThreadId): u32 {
            x := a.given[id.x];
            match x {
                10 => a.given[x],
                11 => x - 12,
                12 => 7 / (x - 12),
                13 => { @panic(\"no more\") }
                14 => { @panic(\"{x:>5}, {x:#x}, {-3i8}, {-1i16:x}, {x as f32 / 4.0}, {x == 14}, {'b'}, {{}}, {id.x}\") }
                15 => { @assert(x < 15); 0 }
                16 => { @assert_eq(x + 1, 3); 0 }
                17 => known(.none),
                18 => { what := \"it\"; @panic(\"{x as i64 - 20:+} and {(x as f64) * 0.5:.2} of {what}\") }
                30 => checked(x),
                _ => x,
            }
        }
        fn store(mut a: A, all: &[u32; 2], id: ThreadId) {
            if (all[0] == 40) and (id.x == 1) { _ := all[a.given[0]]; }
            a.out[id] = [all[id.local], 0];
        }
    ";
    let text = phases(decls, "compute(load, [2]).then(store)");
    let made = shaders_for(&text, true).expect("no errors");
    let [code, debug_code] = &made[..] else { panic!("{} shaders", made.len()) };
    assert_eq!(*code, shaders_of(&text).expect("no errors")[0]);
    let all = [
        (10, "index out of range"),
        (11, "integer overflow"),
        (12, "division by zero"),
        (13, "no more"),
        (14, "   14, 0xe, -3, ffff, 3.5, true, b, {}, 1"),
        (15, "assertion failed: x < 15"),
        (16, "assertion failed: x + 1 == 3, with 17 and 3"),
        (17, "it is none"),
        (18, "-2 and 9.00 of {what}"),
        (30, "30 is no number"),
        (40, "index out of range"),
    ];
    let lines = [
        "a.given[x]",
        "x - 12,",
        "7 / (x - 12)",
        "@panic(\"no more\")",
        "@panic(\"{x:>5}",
        "@assert(",
        "@assert_eq(",
        "known(.none)",
        "@panic(\"{x as i64",
        "@panic(\"{x} is",
        "all[a.given[0]]",
    ];
    for ((given, what), place) in all.into_iter().zip(lines) {
        // The thread before is right, and has written nothing yet.
        let given = if given == 40 { [40, 0] } else { [1, given] };
        let machine = ran(debug_code, u32::MAX, 2, 2, &given);
        let report = machine.report.unwrap_or_else(|| panic!("nothing is said for {what}"));
        let (line, column) = place_of(&text, place);
        assert_eq!(
            read(&report),
            format!("app.hxl:{line}:{column}: {what}, in thread (1, 0, 0)"),
        );
    }
    // Nothing is wrong.
    let machine = ran(debug_code, u32::MAX, 2, 2, &[1, 1]);
    assert!(machine.report.is_none());
    assert_eq!(machine.memory[..4], [1, 0, 0, 0]);
}

// rule: 14.9.24
#[test]
fn a_debug_build_has_all_checks() {
    let decls = "fn f(mut a: A, id: ThreadId) { a.out[id] = [a.given[id.x], 0]; }";
    let checked = phases(decls, "compute(f, [4])");
    let unchecked = phases(decls, "unsafe { compute_unchecked(f, [4]) }");
    assert_ne!(shaders_for(&checked, false), shaders_for(&unchecked, false));
    assert_eq!(shaders_for(&checked, true), shaders_for(&unchecked, true));
}

// rule: 11.16.20
#[test]
fn reports_may_be_of_others() {
    let text = "
        const A: bool = match gpu::trap_in(&[]) { .none => true, _ => false };
        const B: bool = match gpu::trap_in(&[4, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0, 200]) { .none => true, _ => false };
        const C: bool = match gpu::trap_in(&([255 ** 8] ++ [0 ** 60])) { .none => true, _ => false };
        const ALL: void = { @assert(A and B and C); };";
    assert_eq!(shaders_of(text), Ok(Vec::new()));
}

/// The errors of `shader(decls, body)`, and what is said of where they come from
#[track_caller]
fn fails(decls: &str, body: &str, want: &[&str]) {
    let found = shaders_of(&shader(decls, body)).expect_err("an error");
    assert_eq!(found, want);
}

// rule: 14.9.3, 14.9.12, 14.9.13, 14.9.17
#[test]
fn what_a_shader_cannot_have_is_an_error() {
    const IN: &str = "this is in the shader of `app::SHADE`";
    const WAY: &str = "this is on the way there";
    fails(
        "fn f(x: u32): u32 { if x == 0 { 1 } else { f(x - 1) } }",
        "a.out[id][0] = f(3);",
        &["`app::f` calls itself, and a shader has no recursion", WAY, IN],
    );
    fails(
        "static N: u32 = 5;",
        "a.out[id][0] = N;",
        &["a shader cannot use `app::N`, which is a static", IN],
    );
    fails(
        "extern \"C\" { fn now(): u32; }",
        "// SAFETY: it is never called.\n a.out[id][0] = unsafe { now() };",
        &[
            "a shader cannot call `app::impl::now`, which is not written in Hexlang",
            IN,
        ],
    );
    fails(
        "trait T { fn v(t: &Self): u32; } impl T for u32 { fn v(t: &Self): u32 { *t } }",
        "x := id.x; t: &any(T) = &x; a.out[id][0] = t.v();",
        &["a shader cannot call `app::T::v` through an `any(...)`", IN],
    );
    fails(
        "",
        "x := id.x; y := 5u32; r := if x > 3 { &x } else { &y }; a.out[id][0] = *r;",
        &[
            "a reference may lead to one variable of the thread or to another, and a GPU has no addresses for these; copy \
             the value, or keep both in one array and choose the index",
            IN,
        ],
    );
    fails(
        "",
        "x := Atomic::new(1u32); a.out[id][0] = x.load(.seq_cst);",
        &[
            "a shader has no `.seq_cst`, for which Vulkan has nothing; use `.acq_rel`",
            WAY,
            IN,
        ],
    );
    let usize_in_memory =
        shader("", "a.out[id][0] = a.given[0] as u32;").replace("given: Slice(u32)", "given: Slice(usize)");
    let found = shaders_of(&usize_in_memory).expect_err("an error");
    assert_eq!(
        found[0],
        "a `usize` cannot be in memory that the CPU and the GPU share: its size is not the same on both"
    );
}

// rule: 14.9.6, 14.9.9
#[test]
fn an_error_of_the_library_shows_the_constant() {
    let large = shader("", "_ := id; _ := &mut a;").replace("given: Slice(u32)", "given: [u32; 70]");
    let found = shaders_of(&large).expect_err("an error");
    assert_eq!(
        found[0],
        "the arguments of a shader take at most 256 bytes; put some of them behind a `Ptr`"
    );
    assert_eq!(
        found.last().map(String::as_str),
        Some("this is for the value of `app::SHADE`")
    );
    let group = shader("", "_ := id; _ := &mut a;").replace("[4]", "[300]");
    let found = shaders_of(&group).expect_err("an error");
    assert!(
        found[0].starts_with("panic: a group has at most 256 threads"),
        "{found:?}"
    );
    assert_eq!(
        found.last().map(String::as_str),
        Some("this is for the value of `app::SHADE`")
    );
}

#[test]
fn the_library_has_no_errors() {
    let mut p = file("");
    let gpu = add_library(&mut p.db, "gpu");
    let found: Vec<String> =
        p.db.diagnostics(gpu)
            .iter()
            .map(|error| error.kind.to_string())
            .collect();
    assert_eq!(found, [""; 0]);
}
