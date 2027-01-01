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
    let mut p = file(text);
    let app = p.app;
    let gpu = add_library(&mut p.db, "gpu");
    let [base, std] = add_libraries(&mut p.db);
    for library in [gpu, base, std] {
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
    let said = [done.stdout, done.stderr].concat();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&said));
}

/// Runs the only shader of the program for so many threads. It is given a `SliceMut` and a
/// `Slice(u32)` with `given`, and the words that it wrote are returned, `words` for each thread.
fn run(text: &str, threads: u32, words: u32, given: &[u32]) -> Vec<Vec<u32>> {
    let made = shaders_of(text).expect("no errors");
    let [shader] = &made[..] else { panic!("{} shaders", made.len()) };
    let size = threads * words * 4;
    // What nothing was written to is easy to see.
    let mut memory = vec![0xaa; size as usize];
    memory.extend(given.iter().flat_map(|word| word.to_le_bytes()));
    let mut machine = Machine::new(shader, memory);
    let high = (START >> 32) as u32;
    machine.run(threads, &[0, high, threads, 0, size, high, given.len() as u32, 0]);
    let all: Vec<u32> = machine.memory[..(size as usize)]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&word| u32::from_le_bytes(word))
        .collect();
    all.chunks(words as usize).map(<[u32]>::to_vec).collect()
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

// rule: 14.9.1, 14.9.2, 14.9.15, 14.9.17
#[test]
fn shaders_do_what_the_program_says() {
    is_same(include_str!("../cases/flow.hxl"), 24);
    is_same(include_str!("../cases/numbers.hxl"), 40);
    is_same(include_str!("../cases/values.hxl"), 40);
    is_same(include_str!("../cases/paths.hxl"), 8);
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
        fn plane(): Compute(A) {{ .{{ code: &[], group: [8, 8, 1] }} }}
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
