//! Tests of compile-time evaluation: each program is checked, and one of
//! its functions run by the interpreter.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::word,
};
use crate::{
    mir::{
        instance::{Instance, Item},
        tables::traps::Trap,
    },
    sema::test_support::{app, item},
};

/// Runs `probe` in `src`, which must compile, under the given step limit.
fn run_limited(src: &str, steps: u64) -> Result<Vec<u8>, ComptimeError> {
    let (mut db, package) = app(src);
    let errors: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new(), "{src}");
    let def = item(&mut db, package, "probe");
    let id = db
        .instances
        .intern(Instance { item: Item::Def(def), args: Box::new([]) });
    let mut machine = Machine::new(&mut db);
    machine.step_limit = steps;
    machine.depth_limit = 64;
    machine.call(id, Vec::new())
}

fn run(src: &str) -> Result<Vec<u8>, ComptimeError> {
    run_limited(src, 100_000)
}

/// The integer `probe` returns.
fn int(src: &str) -> i64 {
    let bytes = run(src).unwrap_or_else(|e| panic!("{src}: {}", e.kind));
    word(&bytes) as i64
}

/// The error `probe` stops with.
fn error(src: &str) -> ComptimeErrorKind {
    match run(src) {
        Ok(bytes) => panic!("{src} gave {bytes:?}"),
        Err(e) => e.kind,
    }
}

#[test]
fn arithmetic_calls_and_loops() {
    assert_eq!(
        int("fn fib(n: int): int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } } fn probe(): int { fib(15) }"),
        610
    );
    assert_eq!(
        int("fn probe(): int { var acc = 0; for i in 0..10 { acc += i * i; } acc }"),
        285
    );
    assert_eq!(int("fn probe(): int { var n = 0; while n < 7 { n += 2; } n }"), 8);
    assert_eq!(int("fn neg(x: int): int { -x } fn probe(): int { neg(5) % 3 }"), -2);
    assert_eq!(
        int("fn shift(x: u8): u8 { x << 3 } fn probe(): int { shift(37) as int }"),
        40
    );
    assert_eq!(
        int("fn shr(x: i16): i16 { x >> 2 } fn probe(): int { shr(-9) as int }"),
        -3
    );
}

#[test]
fn checked_arithmetic_traps() {
    assert_eq!(
        error("fn add(a: i8): i8 { a + 1 } fn probe(): i8 { add(127) }"),
        ComptimeErrorKind::Trap(Trap::Overflow)
    );
    assert_eq!(
        error("fn div(a: int, b: int): int { a / b } fn probe(): int { div(1, 0) }"),
        ComptimeErrorKind::DivideByZero
    );
    assert_eq!(
        int("fn add(a: i8): i8 { @wrappingadd(a, 1) } fn probe(): int { add(127) as int }"),
        -128
    );
}

#[test]
fn floats_and_casts() {
    let bytes = run("fn twice(x: f64): f64 { x * 2.0 + 0.25 } fn probe(): f64 { twice(1.5) }").unwrap();
    assert_eq!(f64::from_bits(word(&bytes)), 3.25);
    let bytes = run("fn third(x: f32): f32 { x / 3.0 } fn probe(): f32 { third(1.0) }").unwrap();
    assert_eq!(f32::from_bits(word(&bytes) as u32), 1.0f32 / 3.0);
    assert_eq!(
        int("fn big(x: f64): i8 { x as i8 } fn probe(): int { big(1e20) as int }"),
        127
    );
    assert_eq!(
        int("fn trunc(x: f64): int { x as int } fn probe(): int { trunc(-2.7) }"),
        -2
    );
    assert_eq!(int("fn wide(x: i8): int { x as int } fn probe(): int { wide(-3) }"), -3);
    assert_eq!(
        int("fn narrow(x: int): u8 { x as u8 } fn probe(): int { narrow(300) as int }"),
        44
    );
}

#[test]
fn structs_unions_and_optionals() {
    assert_eq!(
        int("struct P { x: int, y: int }
             union Shape { circle: int, rect: P, none: void }
             fn area(s: Shape): int { match s { .{ circle } => circle * 3, .{ rect } => rect.x * rect.y, .{ none } => 0 } }
             fn probe(): int { area(Shape { rect: P { x: 4, y: 5 } }) + area(Shape { circle: 2 }) }"),
        26
    );
    assert_eq!(
        int("fn get(o: ?int): int { o or 9 } fn probe(): int { let a: ?int = 4; get(a) * 10 + get(null) }"),
        49
    );
    assert_eq!(
        int("fn probe(): int { let a = [3, 1, 4, 1, 5]; var s = 0; for x in &a { s += *x; } s + a[2] }"),
        18
    );
    assert_eq!(
        int("struct Q { a: int, b: int } fn probe(): int { let p = @alloc(Q { a: 1, b: 2 }); p.b = 7; p.a + p.b }"),
        8
    );
}

#[test]
fn vecs_grow_by_the_rule() {
    assert_eq!(
        int("fn probe(): int {
                 var v: Vec(int) = Vec::new();
                 for i in 0..5 { v.push(i); }
                 v.insert(0, 10);
                 let r = v.remove(2);
                 let p = v.pop() or 0;
                 v.len() * 10000 + v.capacity() * 1000 + r * 100 + p * 10 + v[0]
             }"),
        48_000 + 100 + 40 + 10
    );
    assert_eq!(
        int("fn probe(): int { var v: Vec(u8) = Vec::with_capacity(3); v.push(1); v.reserve(10); v.capacity() }"),
        11
    );
    assert_eq!(
        int(
            "fn probe(): int { var v: Vec(int) = Vec::new(); v.push(1); v.shrink_to_fit(); var w: Vec(int) = Vec::new(); w.push(2); w.push(3); v.append(&mut w); v.len() * 10 + w.len() }"
        ),
        30
    );
    assert_eq!(
        int("struct E {} fn probe(): int { var v: Vec(E) = Vec::new(); v.push(E {}); v.push(E {}); v.pop(); v.len() }"),
        1
    );
    assert_eq!(
        error("fn probe(): int { var v: Vec(int) = Vec::new(); v.push(1); v.remove(1) }"),
        ComptimeErrorKind::Trap(Trap::OutOfBounds)
    );
    assert_eq!(
        error("fn probe(): int { var v: Vec(int) = Vec::with_capacity(0 - 1); v.len() }"),
        ComptimeErrorKind::Trap(Trap::OutOfBounds)
    );
}

#[test]
fn strings_and_strs() {
    assert_eq!(
        int("fn probe(): int { var s = String::from(\"ab\"); s.push('é'); s.push_str(\"cd\"); s.len() }"),
        6
    );
    assert_eq!(
        int("fn probe(): int { let s = String::from(\"hi\"); if s.as_str() == \"hi\" { 1 } else { 0 } }"),
        1
    );
    assert_eq!(int("fn probe(): int { if \"abc\" < \"abd\" { 1 } else { 0 } }"), 1);
    assert_eq!(
        error("fn probe(): int { var s = String::from(\"é\"); s.truncate(1); 0 }"),
        ComptimeErrorKind::Trap(Trap::CharBoundary)
    );
    assert_eq!(
        int("fn probe(): int { let b: [u8; 2] = [0xC3, 0x28]; match str::from_utf8(&b) { null => 1, _ => 0 } }"),
        1
    );
    assert_eq!(
        int("fn probe(): int { match char::from_u32(55296) { null => 1, _ => 0 } }"),
        1
    );
}

#[test]
fn closures_function_values_and_dynamic_calls() {
    assert_eq!(
        int("fn apply(f: fn(int): int, x: int): int { f(x) } fn probe(): int { apply(|v| v * 3, 5) }"),
        15
    );
    assert_eq!(
        int("fn probe(): int { let k = 4; let add = |v: int| v + k; add(1) }"),
        5
    );
    assert_eq!(
        int("trait Show { fn show(s: &Self): int; }
             struct A { v: int }
             impl Show for A { fn show(s: &Self): int { s.v * 2 } }
             impl Show for int { fn show(s: &Self): int { *s } }
             fn total(xs: &[&any(Show)]): int { var t = 0; for x in xs { t += (*x).show(); } t }
             fn probe(): int { let a = A { v: 5 }; let n = 3; let xs: [&any(Show); 2] = [&a, &n]; total(&xs) }"),
        13
    );
}

#[test]
fn constants_and_reflection() {
    assert_eq!(int("const N: int = 6 * 7; fn probe(): int { N }"), 42);
    assert_eq!(
        int("struct P { a: u8, b: &int, c: u16 } fn probe(): int { @typeinfo(P).struct_type!.size }"),
        24
    );
    assert_eq!(
        int("struct P { a: u8, b: &int, c: u16 }
             fn probe(): int { let f = @typeinfo(P).struct_type!.fields; var n = 0; for _ in f { n += 1; } f[2].offset * 10 + n }"),
        163
    );
    assert_eq!(
        int("trait Show { fn show(s: &Self): int; }
             impl Show for i16 { fn show(s: &Self): int { 0 } }
             fn probe(): int { let x: i16 = 1; let a: &any(Show) = &x; match a.type_info().primitive { null => 0, _ => 1 } }"),
        1
    );
    assert_eq!(int("fn probe(): int { @typename(Vec(int)).len() }"), 8);
}

#[test]
fn comptime_parameters_are_generic_arguments() {
    assert_eq!(
        int("fn zeros(comptime N: int): [int; N] { [0; N] } fn probe(): int { let z = zeros(3); z[2] + 1 }"),
        1
    );
    assert_eq!(
        int("fn fill(comptime N: int, v: int): [int; N] { [v; N] } fn probe(): int { let a = fill(4, 7); a[3] }"),
        7
    );
    assert_eq!(
        int("fn times(comptime k: int, x: int): int { x * k } fn probe(): int { times(3, 4) }"),
        12
    );
    assert_eq!(
        int("fn pass(T: type, x: T): T { x } fn probe(): int { pass(int, 5) }"),
        5
    );
    assert_eq!(
        int(
            "struct P { a: u8, b: u64 } fn size(T: type): int { @typeinfo(T).struct_type!.size } fn probe(): int { size(P) }"
        ),
        16
    );
}

#[test]
fn comptime_arguments_must_be_known() {
    let errors = |src: &str| -> Vec<String> {
        let (mut db, package) = app(src);
        db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
    };
    assert_eq!(
        errors("fn zeros(comptime N: int): [int; N] { [0; N] } fn f() { zeros(); }"),
        ["this call takes 1 argument(s) but 0 were given"]
    );
    assert_eq!(
        errors("fn zeros(comptime N: int): [int; N] { [0; N] } fn f(n: int) { zeros(n); }"),
        ["`n` is known only at run time, but this is computed at compile time"]
    );
    assert_eq!(
        errors("fn f(comptime _: int) {}"),
        ["a comptime parameter must be a plain name"]
    );
}

#[test]
fn comptime_arguments_of_any_type() {
    assert_eq!(
        int("fn tag(comptime name: &str): int { name.len() } fn probe(): int { tag(\"hello\") + tag(\"hi\") }"),
        7
    );
    assert_eq!(
        int(
            "const NAME: &str = \"abc\"; fn tag(comptime name: &str): int { name.len() } fn probe(): int { tag(NAME) }"
        ),
        3
    );
    assert_eq!(
        int("struct P { a: int, b: int, c: u8 }
             fn count(comptime info: &TypeInfo): int { var n = 0; for _ in info.struct_type!.fields { n += 1; } n }
             fn probe(): int { count(@typeinfo(P)) }"),
        3
    );
}

#[test]
fn equal_comptime_values_give_one_instance() {
    let src = "fn tag(comptime name: &str): int { name.len() }
               fn probe(): int { tag(\"ab\") + tag(\"ab\") + tag(\"cd\") }";
    let (mut db, package) = app(src);
    assert!(db.diagnostics(package).is_empty());
    let def = item(&mut db, package, "probe");
    let id = db
        .instances
        .intern(Instance { item: Item::Def(def), args: Box::new([]) });
    let program = crate::mir::mono::collect(&mut db, &[id]);
    let tag = item(&mut db, package, "tag");
    let tags: Vec<_> = program
        .instances
        .iter()
        .copied()
        .filter(|&i| db.instances.get(i).item == Item::Def(tag))
        .collect();
    let shown: Vec<String> = tags
        .into_iter()
        .map(|i| crate::mir::instance::show(&mut db, i))
        .collect();
    assert_eq!(shown, ["tag<\"ab\">", "tag<\"cd\">"]);
}

#[test]
fn comptime_arguments_must_not_need_run_time_values() {
    let errors = |src: &str| -> Vec<String> {
        let (mut db, package) = app(src);
        db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect()
    };
    assert_eq!(
        errors("fn tag(comptime name: &str): int { name.len() } fn f(s: &str): int { tag(s) }"),
        ["`s` is known only at run time, but this is computed at compile time"]
    );
    assert_eq!(
        errors(
            "fn bad(): &str { let x = 1 / 0; \"x\" } fn tag(comptime name: &str): int { 0 } fn f(): int { tag(bad()) }"
        ),
        ["division by zero at compile time"]
    );
}

#[test]
fn what_cannot_run_is_refused() {
    let refused = |what: &str| ComptimeErrorKind::NotAtCompileTime { what: what.to_string() };
    assert_eq!(
        error("#[host] fn now(): int; fn probe(): int { now() }"),
        refused("the host function `now`")
    );
    assert_eq!(
        error("fn probe(): int { let x: int = 1; unsafe { let p = &x as *raw int; *p } }"),
        refused("a raw pointer")
    );
}

#[test]
fn limits_stop_runaway_code() {
    match run_limited("fn probe(): int { var n = 0; loop { n += 1; } }", 1000) {
        Err(e) => assert_eq!(e.kind, ComptimeErrorKind::StepLimit { limit: 1000 }),
        Ok(_) => panic!("an endless loop ended"),
    }
    assert_eq!(
        error("fn down(n: int): int { down(n + 1) } fn probe(): int { down(0) }"),
        ComptimeErrorKind::DepthLimit { limit: 64 }
    );
}

#[test]
fn sizeof_and_alignof_give_the_layout() {
    assert_eq!(
        int("fn probe(): int { (@sizeof(struct { int, u8 }) * 100) + @alignof(u16) }"),
        1602
    );
    assert_eq!(
        int("fn size<T>(): int { @sizeof(T) } fn probe(): int { size<u32>() }"),
        4
    );
    assert_eq!(int("fn probe(): int { @typename(Vec(int)).len() }"), 8);
}
