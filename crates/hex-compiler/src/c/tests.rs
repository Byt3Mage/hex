//! Programs that are built with the C compiler of this machine and run. Without
//! one, only what is written is checked.

use std::{
    collections::BTreeSet,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
    sync::{
        Mutex,
        atomic::{AtomicU32, Ordering},
    },
};

use super::{Fault, ROUTINE_FLAGS, Written, flags, link_flags, routines::called, write};
use crate::{
    asm,
    bodies::tests::file_for,
    library::tests::{add_libraries, add_library},
    mir::Trap,
    target::{Arch, Os, Target},
};

/// What a program did: what it wrote to its output and its error stream, and its
/// status, which is `None` when it ended at a trap.
pub(crate) struct Ran {
    pub out: String,
    pub err: String,
    pub status: Option<i32>,
}

fn written(text: &str) -> Result<Written, Vec<Fault>> {
    written_for(Target::HOST, text)
}

fn written_for(target: Target, text: &str) -> Result<Written, Vec<Fault>> {
    let mut p = file_for(target, text);
    let app = p.app;
    let [base, std] = add_libraries(&mut p.db);
    let math = add_library(&mut p.db, "math");
    for library in [base, std, math] {
        p.db.add_dependency(app, library).expect("no cycle");
    }
    let mut found = p.db.diagnostics(app);
    found.extend(p.db.diagnostics(std));
    assert!(
        found.is_empty(),
        "{:?}",
        found.iter().map(|error| error.kind.to_string()).collect::<Vec<_>>()
    );
    let program = p.db.program(app).expect("a start and a `main`");
    write(&mut p.db, &program)
}

fn compiler() -> String {
    std::env::var("CC").unwrap_or("cc".to_string())
}

/// The object file of `Written::routines` for `target`. `None` when there is no C compiler. Next to every
/// program has the same, which is compiled once.
fn routines_object(target: Target, text: &str) -> Option<PathBuf> {
    static KNOWN: Mutex<Vec<(Target, String, PathBuf)>> = Mutex::new(Vec::new());
    let mut known = KNOWN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some((.., object)) = known.iter().find(|(own, known, _)| (*own == target) && (known == text)) {
        return Some(object.clone());
    }
    let base = std::env::temp_dir().join(format!("hex_routines_{}_{}", std::process::id(), known.len()));
    let (source, object) = (base.with_extension("c"), base.with_extension("o"));
    std::fs::write(&source, text).expect("a file can be written");
    let mut command = Command::new(compiler());
    command
        .args(flags(target))
        .args(ROUTINE_FLAGS)
        .arg("-o")
        .args([&object, &source]);
    let built = command.output().ok()?;
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    known.push((target, text.to_string(), object.clone()));
    Some(object)
}

/// Builds and runs the program. `None` when there is no C compiler.
pub(crate) fn run(text: &str, more: &str) -> Option<Ran> {
    run_for(Target::HOST, text, more, &[], "")
}

/// The same with arguments for the program, and what it reads as its input
pub(crate) fn run_with(text: &str, args: &[&str], input: &str) -> Option<Ran> {
    run_for(Target::HOST, text, "", args, input)
}

/// The same, for the processors that `target` says, which this one has to be one of.
fn run_for(target: Target, text: &str, more: &str, args: &[&str], input: &str) -> Option<Ran> {
    static COUNT: AtomicU32 = AtomicU32::new(0);
    let Written { text, links, routines } = written_for(target, text).unwrap_or_else(|faults| panic!("{faults:#?}"));
    let number = COUNT.fetch_add(1, Ordering::Relaxed);
    let base = std::env::temp_dir().join(format!("hex_c_{}_{number}", std::process::id()));
    let source = base.with_extension("c");
    std::fs::write(&source, format!("{text}\n{more}")).expect("a file can be written");
    let object = routines_object(target, &routines)?;
    let built = Command::new(compiler())
        .args(flags(target))
        .args(link_flags(target, &links))
        .args(["-O1", "-o"])
        .args([&base, &source, &object])
        .args(links.iter().map(|name| format!("-l{name}")))
        .output();
    let ran = built.ok().map(|built| {
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let mut program = Command::new(&base)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("what is built can run");
        // A program that does not read it may be done already.
        let _ = program.stdin.take().expect("it is piped").write_all(input.as_bytes());
        let ran = program.wait_with_output().expect("it ends");
        Ran {
            out: String::from_utf8_lossy(&ran.stdout).into_owned(),
            err: String::from_utf8_lossy(&ran.stderr).into_owned(),
            status: ran.status.code(),
        }
    });
    let _ = std::fs::remove_file(&source);
    let _ = std::fs::remove_file(&base);
    ran
}

/// Runs a program whose `main` gives 0 when all is right.
pub(crate) fn is_right(text: &str) {
    if let Some(ran) = run(text, "") {
        assert_eq!(ran.status, Some(0), "{}{}", ran.out, ran.err);
    }
}

/// The program traps with `message`, at this line and column.
fn traps(text: &str, message: &str) {
    if let Some(ran) = run(text, "") {
        assert_ne!(ran.status, Some(0), "it ran to its end");
        assert_eq!(ran.err.trim_end(), message);
    }
}

/// Each function gives when the program runs what it gave at compile time.
fn same(items: &str, calls: &[(&str, &str)]) {
    let mut text = items.to_string();
    let mut main = String::new();
    for (index, (ty, call)) in calls.iter().enumerate() {
        text.push_str(&format!("const C{index}: {ty} = {call};\n"));
        text.push_str(&format!("fn k{index}(): {ty} {{ {call} }}\n"));
        main.push_str(&format!("    if k{index}() != C{index} {{ return {}; }}\n", index + 1));
    }
    let text = format!("{text}pub fn main(): i32 {{\n{main}    0\n}}\n");
    if let Some(ran) = run(&text, "") {
        let wrong = ran
            .status
            .filter(|&status| status > 0)
            .map(|status| calls[(status - 1) as usize].1);
        assert_eq!(ran.status, Some(0), "{wrong:?} {}", ran.err);
    }
}

// rule: 9.3.2, 9.3.5, 9.5.1, 13.2.2, 13.2.3
#[test]
fn numbers() {
    same(
        "
        fn add(a: i7, b: i7): i7 { a +% b }
        fn narrow(a: i32): i5 { a as i5 }
        fn wraps(a: i7, b: i7): i7 { a *% b }
        fn most(a: u3, b: u3): u3 { a +| b }
        fn least(a: i64, b: i64): i64 { a -| b }
        fn product(a: i33, b: i33): i33 { a *| b }
        fn shifted(a: i32, n: u32): i32 { a <<| n }
        fn wide(a: u64, n: u32): u64 { a <<| n }
        fn down(a: i13, n: u32): i13 { a >> n }
        fn part(a: i32, b: i32): i32 { a % b }
        fn whole(a: f64): i8 { a as i8 }
        fn bit(a: f32): i1 { a as i1 }
        fn small(a: f64): f32 { a as f32 }
        fn from(a: u64): f32 { a as f32 }
        fn flipped(a: u5): u5 { ~a }
        ",
        &[
            ("i7", "add(63, 5)"),
            ("i5", "narrow(-1234567)"),
            ("i7", "wraps(-64, -1)"),
            ("u3", "most(5, 6)"),
            ("i64", "least(-9223372036854775807, 5)"),
            ("i33", "product(-4294967296, 3)"),
            ("i32", "shifted(-3, 31)"),
            ("i32", "shifted(-3, 4)"),
            ("u64", "wide(18446744073709551615, 64)"),
            ("i13", "down(-4096, 12)"),
            ("i32", "part(-2147483648, -1)"),
            ("i8", "whole(-1.0e30)"),
            ("i8", "whole(0.0 / 0.0)"),
            ("i8", "whole(-127.9)"),
            ("i1", "bit(127.5)"),
            ("f32", "small(0.1)"),
            ("f32", "small(1.0e-40)"),
            ("f32", "from(18446744073709551615)"),
            ("u5", "flipped(9)"),
        ],
    );
}

// rule: 5.3.7, 5.7.3, 5.8.1, 10.17.8
#[test]
fn values() {
    is_right(
        "
        struct Mixed { a: u8, b: u64, c: u16, d: [u32; 0], e: [u8; 3] }
        union Shape { circle: f32, rect: struct { f32, f32 }, none }
        union(u8) Color { red = 7, green, blue }
        raw union Word { small: u8, all: u32 }
        fn area(s: &Shape): f32 {
            match s { .{ circle: r } => *r * *r, .{ rect: v } => v.0 * v.1, .none => 0.5 }
        }
        fn pick(xs: &[i32], n: i32): ?&i32 {
            for i in 0..xs.len() { if xs[i] == n { return &xs[i]; } }
            .none
        }
        fn twice(o: ??i32): i32 { match o { .none => 1, .{ some: .none } => 2, .{ some: .{ some: n } } => n } }
        fn ends(xs: &[i32]): i32 { match xs { [] => 0, [a] => *a, [a, .., b] => (*a * 10) + *b } }
        pub fn main(): i32 {
            m := Mixed { a: 1, b: 2, c: 3, d: [], e: [4, 5, 6] };
            if ((m.a as u64) + m.b + (m.c as u64) + (m.e[2] as u64)) != 12 { return 1; }
            if (area(&.{ circle: 3.0 }) != 9.0) or (area(&.{ rect: .{ 2.0, 4.0 } }) != 8.0) { return 2; }
            if area(&.none) != 0.5 { return 3; }
            c: Color = .blue;
            if (c as i32) != 9 { return 4; }
            w: Word = .{ small: 0xff };
            if unsafe { w.all } != 0xff { return 5; }
            xs := [4, 8, 15];
            if (*(pick(&xs, 15) catch @panic(\"no value\")) != 15) or (pick(&xs, 16) != .none) { return 6; }
            if (twice(.none) != 1) or (twice(.{ some: .none }) != 2) or (twice(.{ some: .{ some: 5 } }) != 5) { return 7; }
            if (ends(&xs) != 55) or (ends(&xs[0..1]) != 4) or (ends(&xs[1..1]) != 0) { return 8; }
            0
        }
        ",
    );
}

// rule: 8.2.1, 8.2.2, 8.6.2, 10.14.4, 12.4.2
#[test]
fn trait_objects_and_closures() {
    is_right(
        "
        trait Named { fn name(s: &Self): i32; }
        trait Speaks is type(Named) { fn say(s: &Self, n: i32): i32; }
        struct Dog { age: i32 }
        struct Cat { lives: *own i32 }
        impl Named for Dog { fn name(s: &Self): i32 { 100 } }
        impl Speaks for Dog { fn say(s: &Self, n: i32): i32 { s.age * n } }
        impl Named for Cat { fn name(s: &Self): i32 { 200 } }
        impl Speaks for Cat { fn say(s: &Self, n: i32): i32 { *s.lives + n } }
        fn named(x: &any(Named)): i32 { x.name() }
        fn twice(f: &mut any(mut fn(i32): i32)): i32 { f(1); f(2) }
        fn thrice<F: type(fn(i32): i32)>(f: F): i32 { f(f(f(1))) }
        fn double(x: i32): i32 { x * 2 }
        pub fn main(): i32 {
            all: [*own any(Speaks); 2] = [alloc(Dog { age: 3 }), alloc(Cat { lives: alloc(9) })];
            mut sum := 0;
            for i in 0..2 { s: &any(Speaks) = &*all[i]; sum += s.say(2) + named(s); }
            if sum != 317 { return 1; }
            mut total := 10;
            mut add := |n: i32| { total += n; total };
            if twice(&mut add) != 13 { return 2; }
            by := 5;
            if (thrice(|x| x + by) != 16) or (thrice(double) != 8) { return 3; }
            mut f: fn(i32): i32 = double;
            f = |x| x - 1;
            if f(8) != 7 { return 4; }
            0
        }
        ",
    );
}

// rule: 10.4.4, 10.4.9
#[test]
fn drops_run_in_order() {
    let ran = run(
        "
        struct Loud { c: i32 }
        impl Drop for Loud { fn drop(x: &mut Self) { std::print(char::from_u32(x.c as u32) catch 'X'); } }
        struct Two { a: Loud, b: Loud }
        fn give(c: i32): Loud { Loud { c } }
        pub fn main() {
            a := give(97);
            mut b := give(98);
            b = give(99);
            { t := Two { a: give(100), b: give(101) }; moved := t.b; }
            boxed: *own any(Debug) = alloc(1);
            c: [Loud; 2] = [give(102), give(103)];
        }
        ",
        "",
    );
    if let Some(ran) = ran {
        assert_eq!((ran.out.as_str(), ran.status), ("bedfgca", Some(0)));
    }
}

// rule: 12.1.1, 13.1.1, 14.6.1
#[test]
fn traps_say_where() {
    traps(
        "fn add(a: i32): i32 {\n    a + 1\n}\npub fn main() { add(2147483647); }",
        "app.hxl:2:5: integer overflow",
    );
    traps(
        "fn at(xs: &[i32], i: usize): i32 { xs[i] }\npub fn main() { at(&[1, 2], 2); }",
        "app.hxl:1:36: index out of range",
    );
    traps(
        "fn at(xs: &[i32], i: i8): i32 { xs[i] }\npub fn main() { at(&[1, 2], -1); }",
        "app.hxl:1:33: index out of range",
    );
    traps(
        "fn at(xs: &[i32], i: u32): &[i32] { &xs[i..] }\npub fn main() { at(&[1, 2], 3); }",
        "app.hxl:1:38: index out of range",
    );
    traps(
        "fn div(a: i32, b: i32): i32 { a / b }\npub fn main() { div(1, 0); }",
        "app.hxl:1:31: division by zero",
    );
    traps(
        "fn get(o: ?i32): i32 { o catch @panic(\"no value\") }\npub fn main() { get(.none); }",
        "app.hxl:1:32: no value",
    );
    traps("pub fn main() { @panic(\"the end\"); }", "app.hxl:1:17: the end");
    traps(
        "fn find(id: u32) { what := \"player\";\n@panic(\"{{no}} {what} {id:>4}\"); }\npub fn main() { find(7); }",
        "app.hxl:2:1: {no} player    7",
    );
    // What has a value in it is cut after 512 bytes, before a character that is not all there.
    let cut = format!("app.hxl:1:27: {}", "a".repeat(511));
    traps("pub fn main() { e := 'é'; @panic(\"{e:a>512}\"); }", &cut);
}

/// What C calls on its own is asked by name, and compared with what the interpreter has for
/// the same, which is from another library, or with loops over single bytes.
// rule: 14.3.2, 14.3.4
#[test]
fn routines() {
    is_right(
        r#"
        extern "C" {
            fn memcpy(to: *mut u8, from: *u8, n: usize): *mut u8;
            fn memmove(to: *mut u8, from: *u8, n: usize): *mut u8;
            fn memset(to: *mut u8, value: i32, n: usize): *mut u8;
            fn memcmp(a: *u8, b: *u8, n: usize): i32;
            fn floor(x: f64): f64; fn ceil(x: f64): f64; fn trunc(x: f64): f64; fn round(x: f64): f64;
            fn floorf(x: f32): f32; fn ceilf(x: f32): f32; fn truncf(x: f32): f32; fn roundf(x: f32): f32;
            fn fmod(x: f64, y: f64): f64; fn fmodf(x: f32, y: f32): f32;
            fn fma(x: f64, y: f64, z: f64): f64; fn fmaf(x: f32, y: f32, z: f32): f32;
        }

        fn next(state: &mut u64): u64 {
            *state ^= *state << 13; *state ^= *state >> 7; *state ^= *state << 17;
            *state *% 0x2545_F491_4F6C_DD1D
        }

        // ---- Floats

        const ODD: [f64; 16] = [
            0.0, -0.0, 0.5, -0.5, 1.5, 2.5, -2.5, 0.49999999999999994, 4503599627370495.5, 4503599627370497.0,
            5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, 9.0, -3.0, 1e16,
        ];
        /// One of many kinds: any bits, near 1, very small, with few digits, or an odd one
        fn long(state: &mut u64): f64 {
            bits := next(state);
            x := match (next(state) >> 60) as u32 {
                0..6 => bits,
                6..10 => (bits & 0x800F_FFFF_FFFF_FFFF) | ((1000 + ((bits >> 52) & 63)) << 52),
                10 => bits & 0x800F_FFFF_FFFF_FFFF,
                11 | 12 => bits & 0xFFFE_0000_0000_0003,
                13 => (0x7FFu64 + ((bits >> 63) << 11)) << 52,
                _ => ODD[bits & 15].to_bits(),
            };
            f64::from_bits(x)
        }
        fn short(state: &mut u64): f32 {
            bits := next(state) as u32;
            x := match (next(state) >> 61) as u32 {
                0..3 => bits,
                3 | 4 => (bits & 0x807F_FFFF) | ((120 + ((bits >> 23) & 31)) << 23),
                5 => bits & 0x807F_FFFF,
                6 => bits & 0xFFF0_0003,
                _ => (ODD[bits & 7] as f32).to_bits(),
            };
            f32::from_bits(x)
        }
        /// Often about what makes the whole sum small
        fn third(state: &mut u64, product: f64): f64 {
            match (next(state) >> 62) as u32 {
                0 => -product,
                1 => f64::from_bits((-product).to_bits() ^ 1),
                _ => long(state),
            }
        }

        const MANY: usize = 3000;
        const LONGS: [[u64; 6]; MANY] = {
            mut all: [[u64; 6]; MANY] = [[0 ** 6] ** MANY];
            mut state := 88172645463325252u64;
            for i in 0..MANY {
                x := long(&mut state); y := long(&mut state); z := third(&mut state, x * y);
                all[i] = [of(x.floor()), of(x.ceil()), of(x.trunc()), of(x.round()), of(x % y), of(x.mul_add(y, z))];
            }
            all
        };
        const SHORTS: [[u32; 6]; MANY] = {
            mut all: [[u32; 6]; MANY] = [[0 ** 6] ** MANY];
            mut state := 1234567u64;
            for i in 0..MANY {
                x := short(&mut state); y := short(&mut state); z := third(&mut state, (x * y) as f64) as f32;
                all[i] = [off(x.floor()), off(x.ceil()), off(x.trunc()), off(x.round()), off(x % y), off(x.mul_add(y, z))];
            }
            all
        };
        /// Every NaN is one.
        fn of(x: f64): u64 { if x == x { x.to_bits() } else { 1 << 63 | 1 << 62 } }
        fn off(x: f32): u32 { if x == x { x.to_bits() } else { 1 << 31 | 1 << 30 } }

        fn floats(): i32 {
            mut state := 88172645463325252u64;
            for i in 0..MANY {
                x := long(&mut state); y := long(&mut state); z := third(&mut state, x * y);
                // SAFETY: they take any floats.
                got := unsafe { [of(floor(x)), of(ceil(x)), of(trunc(x)), of(round(x)), of(fmod(x, y)), of(fma(x, y, z))] };
                for j in 0..6 { if got[j] != LONGS[i][j] { return 10 + (j as i32); } }
            }
            state = 1234567;
            for i in 0..MANY {
                x := short(&mut state); y := short(&mut state); z := third(&mut state, (x * y) as f64) as f32;
                // SAFETY: they take any floats.
                got := unsafe { [off(floorf(x)), off(ceilf(x)), off(truncf(x)), off(roundf(x)), off(fmodf(x, y)), off(fmaf(x, y, z))] };
                for j in 0..6 { if got[j] != SHORTS[i][j] { return 20 + (j as i32); } }
            }
            0
        }

        // ---- Memory

        const ROOM: usize = 5000;
        /// The sizes at which something else is done, and those beside them
        const SIZES: [usize; 12] = [0, 2, 4, 8, 16, 32, 64, 128, 200, 1000, 1536, 2100];

        fn memory(): i32 {
            mut state := 99u64;
            mut a: [u8; ROOM] = [0 ** ROOM];
            for i in 0..ROOM { a[i] = next(&mut state) as u8; }
            mut b := a;
            for at in SIZES.iter() {
                size := *at;
                for more in 0usize..4 {
                    n := (size + more) -| 1;
                    for ends in [[0usize, 2500], [3, 2505], [2500, 1], [100, 101], [101, 100], [100, 117], [130, 100], [7, 7 + (n / 2)], [20 + n, 20]].iter() {
                        from := ends[0]; to := ends[1];
                        // One byte after the other, in the way that destroys nothing
                        if to < from { for i in 0..n { a[to + i] = a[from + i]; } } else { for i in 0..n { a[(to + n) - (i + 1)] = a[(from + n) - (i + 1)]; } }
                        // SAFETY: both ranges are in the array.
                        unsafe {
                            p := b.as_mut_ptr();
                            start := core::ptr::offset(p as *u8, from as isize);
                            end := core::ptr::offset_mut(p, to as isize);
                            is_apart := ((from + n) <= to) or ((to + n) <= from);
                            got := if is_apart { memcpy(end, start, n) } else { memmove(end, start, n) };
                            if got != end { return 30; }
                        }
                        for i in 0..ROOM { if a[i] != b[i] { return 31; } }
                    }
                    at := 40 + more;
                    for i in 0..n { a[at + i] = size as u8; }
                    // SAFETY: the range is in the array.
                    unsafe { _ := memset(core::ptr::offset_mut(b.as_mut_ptr(), at as isize), (size as i32) | 0x700, n); }
                    for i in 0..ROOM { if a[i] != b[i] { return 32; } }
                    // SAFETY: both ranges are in the arrays.
                    if unsafe { memcmp(a.as_ptr(), b.as_ptr(), n) } != 0 { return 33; }
                    for near_end in 0usize..3 {
                        if n <= near_end { continue; }
                        place := (n - 1) - near_end;
                        old := b[place];
                        b[place] ^= 0x80;
                        // SAFETY: both ranges are in the arrays.
                        order := unsafe { memcmp(a.as_ptr(), b.as_ptr(), n) };
                        if (order == 0) or ((order < 0) != (old < 0x80)) { return 34; }
                        b[place] = old;
                    }
                }
            }
            0
        }

        pub fn main(): i32 { wrong := floats(); if wrong != 0 { return wrong; } memory() }
        "#,
    );
}

/// They cannot trap, since the program's handler is not in their file, and C is told what it
/// needs of them once.
// rule: 7.7.34
#[test]
fn what_is_usual() {
    let text = "fn f(x: i32): i32 { if expect(x > 3, true) { 1 } else if expect(x > 1, false) { 2 } else { 3 } }
        pub fn main(): i32 { f(5) - 1 }";
    let written = written(text).expect("it can be written").text;
    let asked = |value: &str| {
        let lines = written.lines().filter(|line| line.contains("(u8)__builtin_expect("));
        lines.filter(|line| line.ends_with(&format!(", {value});"))).count()
    };
    assert_eq!((asked("1"), asked("0")), (1, 1));
    is_right(text);
}

// rule: 14.3.2
#[test]
fn routines_stand_alone() {
    let plain = "pub fn main() {}";
    let first = written(plain).expect("it can be written").routines;
    assert!(!first.contains("static const Place"), "one says where it traps");
    assert_eq!(first.matches("SYMBOL(\"").count(), 20);
    let other = "static N: i32 = 5; pub fn main(): i32 { x := 2.5f64; (x % 2.0) as i32 }";
    assert_eq!(written(other).expect("it can be written").routines, first);

    // One that the program has is the one. C knows what it should give, and may compute it.
    let own = "#[unsafe(export_name(\"fmod\"))] pub extern \"C\" fn mine(x: f64, y: f64): f64 { x }
               extern \"C\" { fn fmod(x: f64, y: f64): f64; }
               pub fn main(): i32 { unsafe { (fmod(1.0, 2.0) as i32) - 1 } }";
    let text = written(own).expect("it can be written").routines;
    assert!(!text.contains("SYMBOL(\"fmod\")") && text.contains("SYMBOL(\"fmodf\")"));
    is_right(own);
}

/// `core` has each that a C compiler may call, and none that no target calls.
// rule: 14.3.2
#[test]
fn routines_are_called_on_some_target() {
    let wide = [Arch::X86_64, Arch::Aarch64, Arch::Riscv64].map(|arch| Target::new(arch, Os::Freestanding));
    let small = [(Arch::Arm, "cortex-m7"), (Arch::Riscv32, "rv32gc")].map(|(arch, name)| {
        Target::new(arch, Os::Freestanding)
            .for_processor(name)
            .expect("it is one")
    });
    let called: BTreeSet<&str> = wide.into_iter().chain(small).flat_map(called).collect();
    let source = include_str!("../../library/core/routines.hxl");
    let named = source.split("export_name(\"").skip(1);
    let named: BTreeSet<&str> = named.map(|rest| rest.split('"').next().unwrap_or_default()).collect();
    assert_eq!(called, named);
}

// rule: 14.1.13
#[test]
fn floats_need_a_processor_with_them() {
    let with = "#[trap_handler] fn trapped(info: &core::trap::TrapInfo): never { loop {} }
        #[unsafe(start)] fn begin(stack: *usize, main: fn(): i32): never { _ := main(); loop {} }
        fn half(x: f64): f64 { x * 0.5 } fn third(x: f32): f32 { x / 3.0 }";
    let half = "pub fn main(): i32 { half(3.0) as i32 }";
    let third = "pub fn main(): i32 { third(3.0) as i32 }";
    let none = "const N: i32 = half(3.0) as i32; pub fn main(): i32 { N }";
    for (arch, processor, main, missing) in [
        (Arch::Arm, "cortex-m3", none, None),
        (Arch::Arm, "cortex-m3", third, Some("`f32`")),
        (Arch::Arm, "cortex-m4", third, None),
        (Arch::Arm, "cortex-m4", half, Some("`f64`")),
        (Arch::Arm, "cortex-m7", half, None),
        (Arch::Riscv32, "rv32imac", third, Some("`f32`")),
        (Arch::Riscv32, "rv32imafc", half, Some("`f64`")),
        (Arch::Riscv32, "rv32gc", half, None),
    ] {
        let target = Target::new(arch, Os::Freestanding).for_processor(processor);
        let mut p = file_for(target.expect("it is one"), &format!("{with}\n{main}"));
        assert_eq!(p.errors(p.app), [""; 0]);
        let program = p.db.program(p.app).expect("a start and a `main`");
        match (write(&mut p.db, &program), missing) {
            (Ok(_), None) => {}
            (Err(faults), Some(name)) => assert!(faults[0].what.starts_with(name), "{faults:#?}"),
            (result, _) => panic!("{processor}, {main}: {:?}", result.err()),
        }
    }
}

// rule: 14.8.3, 14.8.4, 14.8.5, 14.8.6, 14.8.7, 14.8.8
#[test]
#[cfg(target_arch = "x86_64")]
fn assembly_blocks() {
    is_right(
        r#"
        trait Known { const N: usize; }
        struct A {} impl Known for A { const N: usize = 3; }
        struct B {} impl Known for B { const N: usize = 40; }
        struct(u32) Bits { low: u5, high: u9, rest: u18 }
        union(u8) Kind { a, b, c }
        impl Copy for Kind {}
        static TABLE: [u64; 3] = [10, 20, 30];

        fn scaled<T: type(Known)>(x: u64): u64 {
            r: u64;
            unsafe { asm x86_64 [x: x, r: mut r] { imul r, x, (T::N); add r, (T::N + 1); } }
            r
        }
        fn by_index(i: u64): u64 {
            r: u64;
            unsafe { asm x86_64 [i: i, r: mut r] { lea r, [rip + TABLE]; mov r, [r + i*8]; } }
            r
        }
        fn is_seven(x: u32): bool {
            mut r: bool = false;
            unsafe { asm x86_64 [x: x, r: mut r] { cmp x, 7; jne no; mov r, 1; no: } }
            r
        }
        fn next(k: Kind): Kind { mut k := k; unsafe { asm x86_64 [k: mut k] { inc k; } } k }
        fn sum(a: f32, b: f64): f64 {
            mut b := b;
            unsafe { asm x86_64 [a: a, xmm4: mut b, t: _] { cvtss2sd xmm7, a; addsd xmm4, xmm7; mov t, 1; cvtsi2sd xmm7, t; addsd xmm4, xmm7; } }
            b
        }
        fn bits(a: f64): u64 { r: u64; unsafe { asm x86_64 [rax: a, r: mut r] { mov r, rax; } } r }
        fn float(a: u32): f32 { r: f32; unsafe { asm x86_64 [xmm3: a, r: mut r] { movss r, xmm3; } } r }
        fn parts(): u32 {
            mut b := Bits { low: 3, high: 100, rest: 7 };
            mut a: [u16; 3] = [1, 2, 3];
            mut i := 0usize;
            unsafe { asm x86_64 [h: mut b.high, e: mut a[{ i += 1; i }]] { add h, 1; add e, 40; } }
            (b.low as u32) + (b.high as u32) + (b.rest as u32) + ((a[1] as u32) * 1000)
        }
        fn unrolled(p: *u32): u32 {
            mut r: u32 = 0;
            comptime for i in 0usize..4 { unsafe { asm x86_64 [p: p, r: mut r] { add r, [p + i*4]; } } }
            r
        }
        // C keeps the array below the stack pointer, where the block pushes.
        #[inline(never)] fn pushes(x: u64): u64 {
            mut a: [u64; 6] = [x, x, x, x, x, x];
            unsafe { asm x86_64 [p: &mut a, t: 5u64] { push t; push t; push t; push t; mov [rsp], t; pop t; pop t; pop t; pop t; } }
            a[0] + a[1] + a[2] + a[3] + a[4] + a[5]
        }
        fn helper(x: u64): u64 { x * 3 }
        #[at_caller] fn told(x: u64): u64 { if x == 0 { @panic("zero"); } x + 1 }
        fn calls(x: u64): u64 {
            r: u64;
            unsafe { asm x86_64 [rax: mut r, rdi: x, rcx: _, rdx: _, rsi: _, r8: _, r9: _, r10: _, r11: _] {
                call helper;
                mov rdi, rax;
                call told;
            } }
            r
        }
        // It changes what a function of C may change, which its body does not say to C.
        #[naked] extern "C" fn double(x: u64): u64 {
            unsafe { asm x86_64 {
                mov rcx, -1; mov rdx, -1; mov rsi, -1; mov r8, -1; mov r9, -1; mov r10, -1; mov r11, -1;
                lea rax, [rdi + rdi];
                ret;
            } }
        }
        fn doubles(a: u64, b: u64, c: u64, d: u64): u64 {
            mut t := 0u64;
            for i in 0..3 { t += double(a + i) + (b * c) + (d ^ i); }
            t
        }

        pub fn main(): i32 {
            if (scaled<A>(2) != 10) or (scaled<B>(2) != 121) { return 1; }
            if by_index(2) != 30 { return 2; }
            mut n := 0;
            for i in 0..20u32 { if is_seven(i) { n += 1; } if is_seven(i * 7) { n += 10; } }
            if n != 11 { return 3; }
            if @tag(next(.b)) != .c { return 4; }
            if (sum(1.5, 2.25) != 4.75) or (bits(1.0) != 0x3FF0000000000000) or (float(0x3F800000) != 1.0) { return 5; }
            if parts() != 42111 { return 6; }
            w: [u32; 4] = [1, 2, 3, 4];
            if unrolled(w.as_ptr()) != 10 { return 7; }
            if pushes(7) != 42 { return 8; }
            if calls(5) != 16 { return 9; }
            if doubles(1, 2, 3, 4) != 45 { return 10; }
            0
        }
        "#,
    );
}

// rule: 7.7.44, 7.7.45
#[test]
fn asserts_say_what_failed() {
    let main =
        |text: &str| format!("fn next(n: &mut i32): i32 {{ *n += 1; *n }}\npub fn main() {{ mut n := 0; {text} }}");
    traps(&main("@assert(n == 1);"), "app.hxl:2:29: assertion failed: n == 1");
    traps(&main("@assert(n == 1, \"no {n + 1}\");"), "app.hxl:2:29: no 1");
    traps(&main("@assert(n == 1, \"not one\");"), "app.hxl:2:29: not one");
    traps(
        &main("@assert((n == 1) or\n    // why\n    (n == 2));"),
        "app.hxl:2:29: assertion failed: (n == 1) or (n == 2)",
    );
    traps(
        &main("@assert_eq(next(&mut n), next(&mut n));"),
        "app.hxl:2:29: assertion failed: next(&mut n) == next(&mut n), with 1 and 2",
    );
    traps(
        "#[at_caller] fn positive(n: i32) { @assert(n > 0); }\npub fn main() { positive(0); }",
        "app.hxl:2:17: assertion failed: n > 0",
    );
}

#[test]
fn traps_have_one_text() {
    let prelude = include_str!("prelude.h");
    for trap in [
        Trap::Overflow,
        Trap::DivideByZero,
        Trap::Bounds,
        Trap::CharBoundary,
        Trap::OutOfMemory,
    ] {
        assert!(prelude.contains(&format!("MESSAGE(\"{}\")", trap.text())), "{trap:?}");
    }
}

// rule: 4.6.28, 4.6.29
#[test]
fn traps_are_shown_at_the_caller() {
    let get = "#[at_caller] fn get(xs: &[i32], i: usize): i32 {\n    xs[i]\n}\n";
    let at = |text: &str, place: &str| traps(&format!("{get}{text}"), &format!("app.hxl:{place}"));
    at(
        "pub fn main() { _ := get(&[1], 0); _ := get(&[1], 1); }",
        "4:41: index out of range",
    );
    // Through one that has a caller's place itself, and one that has not
    at(
        "#[at_caller] fn next(i: usize): i32 { get(&[1], i + 1) }\npub fn main() { _ := next(2); }",
        "5:22: index out of range",
    );
    at(
        "fn next(i: usize): i32 { get(&[1], i + 1) }\npub fn main() { _ := next(2); }",
        "4:26: index out of range",
    );
    // Any check in it, and no more than its own
    at(
        "#[at_caller] fn sum(a: i32, b: i32): i32 { a + b }\npub fn main() { _ := sum(i32::MAX, 1); }",
        "5:22: integer overflow",
    );
    at(
        "#[at_caller] fn stop() { f := || { @panic(\"in it\"); }; f(); }\npub fn main() { stop(); }",
        "4:36: in it",
    );
    at(
        "#[at_caller] fn stop() { @panic(\"no {1 + 1}\"); }\npub fn main() { stop(); }",
        "5:17: no 2",
    );
    // An operator, a method for a parameter, and one of a macro
    at(
        "struct N { x: i32 }
         impl Add(N) for N { const Output: type = N; #[at_caller] fn add(a: N, b: N): N { @panic(\"full\") } }
         pub fn main() { _ := N { x: 1 } + N { x: 2 }; }",
        "6:31: full",
    );
    let method = "struct P { x: [i32; 2] } trait At { fn at(s: &Self, i: usize): i32; }
         impl At for P { #[at_caller] fn at(s: &Self, i: usize): i32 {\n s.x[i] } }\n";
    at(
        &format!(
            "{method}fn f<T: type(At)>(x: &T): i32 {{ x.at(5) }}\npub fn main() {{ _ := f(&P {{ x: [1, 2] }}); }}"
        ),
        "7:33: index out of range",
    );
    // As a value, it has no caller.
    at(
        "pub fn main() { f: fn(&[i32], usize): i32 = get; _ := f(&[1], 1); }",
        "2:5: index out of range",
    );
    at(
        "fn f<F: type(Call(struct { usize }, Output = i32))>(f: F): i32 { f(7) }
         #[at_caller] fn one(i: usize): i32 {\n get(&[1], i) }
         pub fn main() { _ := f(one); }",
        "6:2: index out of range",
    );
    at(
        &format!("{method}pub fn main() {{ x: &any(At) = &P {{ x: [1, 2] }}; _ := x.at(5); }}"),
        "6:2: index out of range",
    );
}

// rule: 12.1.2, 12.1.3, 12.1.4, 12.1.5, 12.1.6, 12.1.8
#[test]
fn each_trap_has_its_code() {
    let handler = "
        #[trap_handler] fn trapped(info: &core::trap::TrapInfo): never { std::exit(info.code as i32) }
        fn add(a: i32): i32 { a + 1 }
        fn div(a: i32, b: i32): i32 { a / b }
        fn at(xs: &[i32], i: usize): i32 { xs[i] }
        fn cut(text: &str, end: usize): &str { &text[..end] }
    ";
    let traps = [
        "add(2147483647);",
        "div(1, 0);",
        "at(&[1, 2], 2);",
        "cut(\"\\u{e9}\", 1);",
        "core::trap::out_of_memory();",
        "@panic(\"the end\");",
    ];
    for (code, trap) in (1..).zip(traps) {
        if let Some(ran) = run(&format!("{handler} pub fn main() {{ {trap} }}"), "") {
            assert_eq!(ran.status, Some(code), "{trap} {}", ran.err);
        }
    }
}

// rule: 10.22.1, 10.22.8, 10.22.15, 10.22.18, 4.6.21
#[test]
fn c_calls_and_is_called() {
    let ran = run(
        "
        extern \"C\" {
            fn from_c(x: i32, f: extern \"C\" fn(i32): i32): i32;
            static shared: i32;
        }
        extern \"C\" fn square(x: i32): i32 { x * x }
        extern \"C\" fn to_c(x: f32): f32 { x + 0.5 }
        #[unsafe(export_name(\"other_name\"))] fn renamed(): i32 { 4 }
        pub fn main(): i32 { unsafe { from_c(3, square) + shared } }
        ",
        "
        int shared = 7;
        float to_c(float);
        int other_name(void);
        int from_c(int x, int (*f)(int)) { return f(x) + (int)(to_c(1.5f) * 10) + other_name(); }
        ",
    );
    if let Some(ran) = ran {
        assert_eq!(ran.status, Some(9 + 20 + 4 + 7), "{}", ran.err);
    }
}

// rule: 10.14.9, 10.22.5, 10.22.17
#[test]
fn four_floats_go_as_c_has_them() {
    // Our own functions take them in one register, and those that C may call in two.
    let program = r#"
        #[repr(C)] struct Four { x: f32, y: f32, z: f32, w: f32 }
        #[repr(C)] struct Nested { xy: [f32; 2], zw: struct { f32, f32 } }
        #[repr(C)] struct Mixed { x: f32, y: f32, z: f32, n: u32 }
        impl Copy for Four {}
        extern "C" {
            fn c_turned(v: Four, by: f32): Four;
            fn c_calls(f: extern "C" fn(Four): Four, v: Four): Four;
        }
        extern "C" fn hex_turned(v: Four): Four { .{ x: v.w, y: v.x, z: v.y, w: v.z } }
        #[inline(never)] fn turned(v: Four): Four { hex_turned(v) }
        #[inline(never)] fn swapped(v: Nested): Nested { .{ xy: [v.zw.0, v.zw.1], zw: .{ v.xy[0], v.xy[1] } } }
        #[inline(never)] fn counted(v: Mixed): Mixed { .{ x: v.y, y: v.z, z: v.x, n: v.n + 1 } }
        #[inline(never)] fn twice<F: type(fn(Four): Four)>(f: F, v: Four): Four { f(f(v)) }
        trait Shape { fn moved(s: &Self, by: Four): Four; }
        struct Box { at: Four }
        impl Shape for Box { #[inline(never)] fn moved(s: &Self, by: Four): Four { added(s.at, by) } }
        #[inline(never)] fn added(a: Four, b: Four): Four { .{ x: a.x + b.x, y: a.y + b.y, z: a.z + b.z, w: a.w + b.w } }
        #[inline(never)] fn through(s: &any(Shape), by: Four): Four { s.moved(by) }
        #[inline(never)] fn by_pointer(f: fn(Four, Four): Four, v: Four): Four { f(v, v) }
        fn same(v: Four, x: f32, y: f32, z: f32, w: f32): bool { (v.x == x) and (v.y == y) and (v.z == z) and (v.w == w) }

        const EARLY: extern "C" fn(Four): Four = |v| .{ x: v.y, y: v.z, z: v.w, w: v.x };
        pub fn main(): i32 {
            v := Four { x: 1.0, y: 2.0, z: 3.0, w: 4.0 };
            if not same(turned(v), 4.0, 1.0, 2.0, 3.0) { return 1; }
            // SAFETY: both are below.
            unsafe {
                if not same(c_turned(v, 10.0), 14.0, 11.0, 12.0, 13.0) { return 2; }
                if not same(c_calls(hex_turned, v), 3.0, 4.0, 1.0, 2.0) { return 3; }
                back: extern "C" fn(Four): Four = |v| .{ x: v.y, y: v.z, z: v.w, w: v.x };
                if not same(c_calls(back, v), 3.0, 4.0, 1.0, 2.0) { return 4; }
                if not same(back(v), 2.0, 3.0, 4.0, 1.0) { return 5; }
                if not same(c_calls(EARLY, v), 3.0, 4.0, 1.0, 2.0) { return 6; }
            }
            n := swapped(.{ xy: [1.0, 2.0], zw: .{ 3.0, 4.0 } });
            if (n.xy[0] != 3.0) or (n.xy[1] != 4.0) or (n.zw.0 != 1.0) or (n.zw.1 != 2.0) { return 7; }
            m := counted(.{ x: 1.0, y: 2.0, z: 3.0, n: 7 });
            if (m.x != 2.0) or (m.y != 3.0) or (m.z != 1.0) or (m.n != 8) { return 8; }
            if not same(twice(turned, v), 3.0, 4.0, 1.0, 2.0) { return 9; }
            by := v.y;
            if not same(twice(|v| .{ x: v.x + by, y: v.y, z: v.z, w: v.w }, v), 5.0, 2.0, 3.0, 4.0) { return 10; }
            if not same(through(&Box { at: v }, v), 2.0, 4.0, 6.0, 8.0) { return 11; }
            if not same(by_pointer(added, v), 2.0, 4.0, 6.0, 8.0) { return 12; }
            0
        }
    "#;
    let c = "
        typedef struct { float x, y, z, w; } Four;
        Four turned_of_c(Four v, float by) __asm__(\"c_turned\");
        Four turned_of_c(Four v, float by) { return (Four){v.w + by, v.x + by, v.y + by, v.z + by}; }
        Four calls_of_c(Four (*f)(Four), Four v) __asm__(\"c_calls\");
        Four calls_of_c(Four (*f)(Four), Four v) { return f(f(v)); }
    ";
    if let Some(ran) = run(program, c) {
        assert_eq!(ran.status, Some(0), "{}{}", ran.out, ran.err);
    }
}

// rule: 10.15.9, 10.18.2, 10.18.7
#[test]
fn static_data() {
    is_right(
        "
        struct Node { value: i32, next: ?&'static Node }
        const LIST: Node = Node { value: 1, next: &Node { value: 2, next: .none } };
        static NAMES: [&str; 3] = [\"a\", \"\", \"three\"];
        static TABLE: [i64; 4] = [1, -2, 3, 0];
        const PI: f64 = 3.25;
        fn sum(n: &Node): i32 { n.value + (match n.next { .none => 0, m! => sum(m) }) }
        pub fn main(): i32 {
            if sum(&LIST) != 3 { return 1; }
            if (NAMES[2].len() != 5) or (NAMES[1].len() != 0) { return 2; }
            if ((TABLE[0] + TABLE[1]) + TABLE[2]) != 2 { return 3; }
            if (PI * 2.0) != 6.5 { return 4; }
            0
        }
        ",
    );
}

// rule: 4.6.20, 4.6.22
#[test]
fn where_the_code_is_placed() {
    let placed = "
        #[unsafe(link_section(\"own_code\"))] fn one(): i32 { 1 }
        #[unsafe(link_section(\"own_data\"))] static TWO: i32 = 2;
        pub fn main(): i32 { if (one() + TWO) == 3 { 0 } else { 1 } }
    ";
    let Written { text, .. } = written(placed).expect("it can be written");
    assert!(text.contains("section(\"own_code\")") && text.contains("section(\"own_data\")"));
    is_right(placed);
}

// rule: 4.6.22, 14.1.4, 14.1.5, 14.1.6, 14.1.7, 14.1.8
#[test]
#[cfg(target_arch = "x86_64")]
fn functions_for_some_processors() {
    let source = "
        use std::cpu;
        fn add(to: &mut [f32], from: &[f32], by: f32) {
            if cpu::has(.avx2) and cpu::has(.fma) {
                // SAFETY: the processor has both.
                unsafe { wide(to, from, by); }
            } else {
                for i in 0..to.len() { to[i] = from[i].mul_add(by, to[i]); }
            }
        }
        #[target_feature(avx2, fma)] fn wide(to: &mut [f32], from: &[f32], by: f32) {
            sum := |a: f32, b: f32| product(a, b, by);
            for i in 0..to.len() { to[i] = sum(from[i], to[i]); }
        }
        #[target_feature(fma)] fn product(a: f32, b: f32, by: f32): f32 { a.mul_add(by, b) }
        pub fn main(): i32 {
            mut to := [1.0f32 ** 37];
            from := [2.0f32 ** 37];
            add(&mut to, &from, 3.0);
            for x in to.iter() { if *x != 7.0 { return 1; } }
            std::print(cpu::features().to_bits());
            0
        }";
    let native = Target::HOST.for_processor("native").expect("there is one");
    for target in [Target::HOST, native] {
        let Some(ran) = run_for(target, source, "", &[], "") else { return };
        assert_eq!(ran.status, Some(0), "{}", ran.err);
        assert_eq!(ran.out, native.features.bits().to_string());
    }
    let text = written(source).expect("it can be written").text;
    let marked = "__attribute__((target(\"sse3,ssse3,sse4.1,sse4.2,avx,fma,avx2\"))) ";
    // The closure in `wide` is for the same processors.
    let is_marked = |line: &&str| line.contains(marked) && line.contains("_wide(") && line.ends_with(';');
    assert_eq!(text.lines().filter(is_marked).count(), 2);

    // What is always a part of its caller is so through a value and a closure too: the vector is
    // read in one register.
    let source = "
        #[target_feature(avx2)] fn wide(s: &[u8]): bool { is_same(s) }
        #[inline(always)] fn is_same(s: &[u8]): bool {
            load := simd(u8, 32)::load;
            next := || load(&s[32..]);
            (load(s) == next()).all()
        }
        pub fn main(): i32 { if unsafe { wide(&[7u8 ** 64]) } { 0 } else { 1 } }";
    let text = written(source).expect("it can be written").text;
    let reads = text.lines().filter(|line| line.contains("Loose *)at)["));
    assert_eq!(reads.filter(|line| line.contains("typedef u8x32 Loose")).count(), 1);
    assert!(!text.contains("typedef u8x16 Loose"));

    // Vectors go between functions with registers of other sizes, alone and in what holds them.
    is_right(
        "use core::vector::Mask;
        const Held: type = struct { u8, simd(f32, 16), ?simd(i64, 4) };
        #[inline(never)] fn plain(a: Held, m: Mask(f32, 16)): Held { .{ a.0, m.select(a.1 + splat(1.0), a.1), a.2 } }
        #[target_feature(avx2)] fn wide(a: Held): Held {
            twice := |x: simd(f32, 16)| x + x;
            b := plain(.{ a.0 + 1, twice(a.1), a.2 }, a.1 > splat(2.5));
            f: fn(Held, Mask(f32, 16)): Held = plain;
            f(b, b.1 == b.1)
        }
        pub fn main(): i32 {
            if not std::cpu::has(.avx2) { return 0; }
            mut x: simd(f32, 16) = splat(3.0);
            x[9] = 2.0;
            made := unsafe { wide(.{ 1, x, simd(i64, 4)::from_array([1, 2, 3, 4]) }) };
            is_kept := if n! := made.2 { n.reduce(.add) == 10 } else { false };
            if is_kept and (made.0 == 2) and (made.1[0] == 8.0) and (made.1[9] == 5.0) { 0 } else { 1 }
        }",
    );

    let faults = written("#[target_feature(crc)] fn f() {} pub fn main() { unsafe { f(); } }");
    assert_eq!(
        faults
            .expect_err("no such processor is for this")
            .first()
            .map(|fault| fault.what.as_str()),
        Some(
            "a function for processors with `crc` is reached in a program for `x86_64`, which has no such; \
             choose one with `comptime if` on `core::target::ARCH`"
        )
    );
}

// rule: 14.1.5, 14.1.6
#[test]
fn functions_for_some_processors_of_arm() {
    let source = "
        #[target_feature(crc, lse)] fn next(x: &core::atomic::Atomic(u32)): u32 { x.fetch_add(1, .relaxed) }
        pub fn main(): i32 {
            if not std::cpu::has(.crc) or not std::cpu::has(.lse) { return 1; }
            x := core::atomic::Atomic(u32)::new(5);
            // SAFETY: the processor has both.
            unsafe { (next(&x) as i32) - 5 }
        }";
    let own = Target::new(Arch::Aarch64, Os::Linux);
    for name in ["armv8-a", "armv8.4-a"] {
        let target = own.for_processor(name).expect("it is one");
        let Written { text, routines, .. } = written_for(target, source).unwrap_or_else(|faults| panic!("{faults:#?}"));
        asm::tests::runs(target, name, &text, &routines);
    }
}

// rule: 10.22.13
#[test]
fn libraries_are_linked_when_they_are_used() {
    let links = |main: &str| {
        let text = format!(
            "#[link(\"one\")] extern \"C\" {{ fn first(); static second: i32; }}
             #[link(\"two\")] extern \"C\" {{ fn third(); }}
             fn through() {{ unsafe {{ third(); }} }}
             pub fn main() {{ {main} }}"
        );
        let links = written(&text).expect("it can be written").links;
        links.into_iter().collect::<Vec<_>>().join(" ")
    };
    assert_eq!(links(""), "");
    assert_eq!(links("unsafe { first(); }"), "one");
    assert_eq!(links("x := unsafe { second };"), "one");
    assert_eq!(links("through();"), "two");
    assert_eq!(links("f: extern \"C\" fn() = first; through();"), "one two");
}

// rule: 7.7.29, 7.7.33, 10.21.9
#[test]
fn addresses_and_the_bytes_of_files() {
    is_right(
        "
        fn at(a: usize): ?*u32 { ptr_from_addr(a) }
        static ALL: &'static [u8] = @embed(\"app.hxl\");
        const LEN: usize = comptime @embed(\"app.hxl\").len();
        pub fn main(): i32 {
            mut x: u32 = 7;
            a := @raw_mut(x) as usize;
            p: *u32 = match at(a) { p! => p, .none => return 1 };
            unsafe { *(p as *mut u32) = 9; }
            if x != 9 { return 2; }
            if _! := at(a -% a) { return 3; }
            if (ALL.len() != LEN) or (ALL[0] != 10) or (ALL[9] != 'f' as u8) { return 4; }
            0
        }
        ",
    );
}

// rule: 7.2.5, 7.5.3
#[test]
fn instances_of_a_body_that_is_decided_for_each_argument() {
    is_right(
        "
        struct Held(T: type(Reflect)) { x: T, count: *mut i32 }
        impl<T: type(Reflect)> Drop for Held(T) {
            fn drop(h: &mut Self) { comptime if T == bool { unsafe { *h.count += 10; } } else { unsafe { *h.count += 1; } } }
        }
        trait Size { fn size(x: &Self): usize; }
        impl<T: type(Reflect)> Size for ?T { fn size(x: &Self): usize { comptime if T == i32 { 100 } else { sizeof(T) } } }
        fn sizes(a: &any(Size), b: &any(Size)): usize { a.size() + b.size() }
        fn pick<T: type(Reflect)>(x: T): fn(i32): i32 { comptime if T == i32 { |n| n + 1 } else { |n| n * 5 } }
        fn hold<T: type(Reflect)>(x: T): some(fn(): i32) { move || comptime if T == *own i32 { *x } else { 2 } }
        pub fn main(): i32 {
            a: ?i32 = 1; b: ?u16 = .none;
            if sizes(&a, &b) != 102 { return 1; }
            if (pick(1)(4) != 5) or (pick(true)(4) != 20) { return 2; }
            mut count: i32 = 0;
            { x := Held { x: true, count: &mut count }; y := Held { x: alloc(1), count: &mut count }; z := x; }
            if count != 11 { return 4; }
            if (hold(alloc(7))() != 7) or (hold('a')() != 2) { return 3; }
            0
        }
        ",
    );
}

// rule: 14.3.1, 14.4.1, 14.4.2, 14.4.3, 14.5.3
#[test]
fn a_program_needs_only_the_system() {
    let source = include_str!("cases/system.hxl");
    let Some(ran) = run(source, "") else { return };
    assert_eq!((ran.out.as_str(), ran.status), ("done\n", Some(0)), "{}", ran.err);
    for arch in [Arch::X86_64, Arch::Aarch64, Arch::Riscv64] {
        let Written { text, links, routines } =
            written_for(Target::new(arch, Os::Linux), source).unwrap_or_else(|faults| panic!("{faults:#?}"));
        assert!(links.is_empty(), "{links:?}");
        asm::tests::runs(Target::new(arch, Os::Linux), "system", &text, &routines);
    }
}

// rule: 14.4.3
#[test]
fn threads_share_the_heap() {
    is_right(include_str!("cases/threads.hxl"));
}

/// Such a program is made, where there is a compiler for it. It cannot run here.
#[test]
fn programs_for_windows() {
    // A frame of more than a page, and a thread-local static, are what C needs help for.
    let source = "
        #[thread_local] static N: core::atomic::Atomic(u32) = core::atomic::Atomic::new(1);
        #[inline(never)] fn large(n: usize): u8 { mut room := [0u8 ** 20000]; room[n] = 1; room[n / 2] }
        pub fn main(): i32 { std::println(\"é\"); (large(6) as i32) + (N.with(|n| n.load(.relaxed)) as i32) }";
    let without =
        &source[source.find("#[inline").expect("it is there")..].replace("(N.with(|n| n.load(.relaxed)) as i32)", "0");
    let target = Target::new(Arch::X86_64, Os::Windows);
    let clang: &[&str] = &["clang", "--target=x86_64-w64-mingw32", "-fuse-ld=lld"];
    let gcc: &[&str] = &["x86_64-w64-mingw32-gcc"];
    for (index, (tool, source)) in [(gcc, without), (clang, &source.to_string())].into_iter().enumerate() {
        let Written { text, links, routines } =
            written_for(target, source).unwrap_or_else(|faults| panic!("{faults:#?}"));
        assert_eq!(links.iter().collect::<Vec<_>>(), ["kernel32"]);
        let base = std::env::temp_dir().join(format!("hex_windows_{}_{index}", std::process::id()));
        let files = ["c", "r.c", "o", "exe"].map(|end| base.with_extension(end));
        let [own, apart, object, built] = &files;
        std::fs::write(own, text).expect("a file can be written");
        std::fs::write(apart, routines).expect("a file can be written");
        // The library of `kernel32` is the compiler's for Windows, which clang uses too.
        let is_there = Command::new(gcc[0]).arg("--version").output().is_ok()
            && Command::new(tool[0]).arg("--version").output().is_ok();
        let says = |own: &[&str], files: &[&PathBuf]| {
            let made = Command::new(tool[0])
                .args(&tool[1..])
                .args(flags(target))
                .args(own)
                .args(files)
                .arg("-lkernel32")
                .output()
                .expect("it runs");
            assert!(
                made.status.success(),
                "{tool:?}: {}",
                String::from_utf8_lossy(&made.stderr)
            );
        };
        if is_there {
            says(&[ROUTINE_FLAGS, &["-o"]].concat(), &[object, apart]);
            says(
                &[link_flags(target, &links), &["-O2", "-o"]].concat(),
                &[built, own, object],
            );
        }
        for file in &files {
            let _ = std::fs::remove_file(file);
        }
    }
}
