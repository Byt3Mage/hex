//! Tests of compile-time evaluation: each program is checked, and one of
//! its functions run by the interpreter.
//!
//! - `constants`: constants, their static data, and their errors.
//! - `regions`: compile-time code inside bodies.
//! - `types`: `type` values and type functions.

mod constants;
mod regions;
mod types;

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::word,
};
use crate::{
    db::Db,
    mir::instance::{Instance, Item},
    resolve::PackageId,
    sema::test_support::{app, item, library},
};

/// Runs `probe` in `src`, which must compile, under the given step limit.
fn run_limited(src: &str, steps: u64) -> Result<Vec<u8>, ComptimeError> {
    run_in(app(src), src, steps)
}

/// Runs `probe` in `package`, whose root file is `src`.
fn run_in((mut db, package): (Db, PackageId), src: &str, steps: u64) -> Result<Vec<u8>, ComptimeError> {
    let errors: Vec<String> = db.diagnostics(package).iter().map(|d| d.kind.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new(), "{src}");
    let def = item(&mut db, package, "probe");
    let id = db.instances.intern(Instance::plain(def));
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
fn constants_and_reflection() {
    assert_eq!(int("const N: int = 6 * 7; fn probe(): int { N }"), 42);
    assert_eq!(
        int("struct P { a: u8, b: &int, c: u16 } fn probe(): int { @layout(P).size }"),
        24
    );
    assert_eq!(
        int("struct P { a: u8, b: &int, c: u16 }
             fn probe(): int {
                 var n = 0;
                 comptime for _ in @typeinfo(P).struct_type!.fields { n += 1; }
                 @offsetof(P, @typeinfo(P).struct_type!.fields[2]) * 10 + n
             }"),
        163
    );
    assert_eq!(
        int("trait Show { fn show(s: &Self): int; }
             impl Show for i16 { fn show(s: &Self): int { 0 } }
             fn probe(): int { let x: i16 = 1; let a: &any(Show) = &x; if a.typeid() == @typeid(i16) { 1 } else { 0 } }"),
        1
    );
    assert_eq!(int("fn probe(): int { @typename(List(int)).len() }"), 9);
    assert_eq!(
        int("trait Show { fn show(s: &Self): int; }
             impl Show for i16 { fn show(s: &Self): int { 0 } }
             impl Show for u8 { fn show(s: &Self): int { 0 } }
             fn probe(): int {
                 var x: i16 = 7;
                 let a: &mut any(Show) = &mut x;
                 let n = match a.cast(u8) { null => 1, _ => 0 };
                 *a.cast(i16)! += 1;
                 (n * 100) + (x as int)
             }"),
        108
    );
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
        int("struct P { a: u8, b: u64 } fn size(T: type): int { @layout(T).size } fn probe(): int { size(P) }"),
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
             fn count(comptime info: TypeInfo): int { var n = 0; comptime for _ in info.struct_type!.fields { n += 1; } n }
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
    let id = db.instances.intern(Instance::plain(def));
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
    assert_eq!(shown, ["tag(\"ab\")", "tag(\"cd\")"]);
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

// rule: 12.3.4
#[test]
fn what_cannot_run_is_refused() {
    let refused = |what: &str| ComptimeErrorKind::NotAtCompileTime { what: what.to_string() };
    let src = "#[syscall] fn now(): int; fn probe(): int { now() }";
    assert_eq!(
        run_in(library(src), src, 100_000).map_err(|e| e.kind),
        Err(refused("the syscall `lib::now`"))
    );
    assert_eq!(
        error("fn probe(): int { let x: int = 1; unsafe { let p = &x as *raw int; *p } }"),
        refused("a raw pointer")
    );
}

// rule: 12.8.2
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
    // A limit reached inside `core`'s code is shown at the program's own
    // statement that led there: the `push`, not `List`'s internals.
    let src = "fn probe(): int {\n    var l: List(int) = List::new();\n    loop { l.push(1); }\n}";
    let (mut db, package) = app(src);
    let def = item(&mut db, package, "probe");
    let id = db.instances.intern(Instance::plain(def));
    let mut machine = Machine::new(&mut db);
    machine.step_limit = 5000;
    let found = machine.call(id, Vec::new());
    match found {
        Err(e) => {
            assert_eq!(e.kind, ComptimeErrorKind::StepLimit { limit: 5000 });
            let file = e.file.expect("the error has a file");
            assert_eq!(file, db.def(def).file, "reported in the program's own file");
            assert_eq!(&src[e.span.range()], "l.push(1)");
        }
        Ok(_) => panic!("an endless loop ended"),
    }
}

#[test]
fn indexes_and_slices_are_checked_as_at_run_time() {
    let trap = ComptimeErrorKind::Trap;
    use crate::sema::tables::traps::Trap;
    assert_eq!(
        error("fn probe(): int { let a = [1, 2, 3]; let i = 3; a[i] }"),
        trap(Trap::OutOfBounds)
    );
    assert_eq!(
        error("fn probe(): int { let a = [1, 2, 3]; let s = &a[..]; let i = 2; let j = 1; (&s[i..j]).len() }"),
        trap(Trap::OutOfBounds)
    );
    assert_eq!(
        error("fn probe(): int { let s = \"h\u{e9}llo\"; let i = 2; (&s[1..i]).len() }"),
        trap(Trap::CharBoundary)
    );
    assert_eq!(
        int("fn probe(): int { let s = \"h\u{e9}llo\"; let i = 3; (&s[1..i]).len() }"),
        2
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
    assert_eq!(int("fn probe(): int { @typename(List(int)).len() }"), 9);
}

#[test]
fn trait_objects_with_several_traits_and_upcasts() {
    let probe = |body: &str| {
        let src = format!(
            "{} fn probe(): int {{ let s = S {{ v: 10 }}; let t = S {{ v: 11 }}; {body} }}",
            "trait A { fn a(s: &Self): int; }
               trait B is type(A) { fn b(s: &Self): int; }
               trait C { fn c(s: &Self): int; }
               trait D is type(C, B) { fn d(s: &Self): int; }
               trait E { fn e(s: &Self): int; }
               struct S { v: int }
               impl A for S { fn a(s: &Self): int { s.v + 1 } }
               impl B for S { fn b(s: &Self): int { s.v + 2 } }
               impl C for S { fn c(s: &Self): int { s.v + 3 } }
               impl D for S { fn d(s: &Self): int { s.v + 4 } }
               impl E for S { fn e(s: &Self): int { s.v + 5 } }
               fn multi(o: &any(E, B)): int { (o.a() * 10000) + (o.b() * 100) + o.e() }
               fn deep(o: &any(D)): int { (o.a() * 1000000) + (o.b() * 10000) + (o.c() * 100) + o.d() }
               fn up(o: &any(D)): int {
                   let b: &any(B) = o;
                   let a: &any(A) = o;
                   let c: &any(C) = o;
                   (b.b() * 10000) + (a.a() * 100) + c.c()
               }
               fn subset(o: &any(B, C, E)): int {
                   let ce: &any(E, C) = o;
                   let a: &any(A) = o;
                   (ce.c() * 10000) + (ce.e() * 100) + a.a()
               }
               fn bare(o: &any(B, E)): int { let x: &any = o; if x.typeid() == @typeid(S) { 1 } else { 0 } }
               fn many(s: &S, t: &S): int {
                   let xs: [&any(B, E); 2] = [s, t];
                   var total = 0;
                   for x in &xs { total = (total * 100) + x.e(); }
                   total
               }"
        );
        int(&src)
    };
    assert_eq!(probe("multi(&s)"), 111215);
    assert_eq!(probe("deep(&s)"), 11121314);
    assert_eq!(probe("up(&s)"), 121113);
    assert_eq!(probe("subset(&s)"), 131511);
    assert_eq!(probe("bare(&s)"), 1);
    assert_eq!(probe("many(&s, &t)"), 1516);
    // The traits of an `any` have one order, however they are written.
    assert_eq!(probe("let x: &any(B, E) = &s; let y: &any(E, B) = x; y.e()"), 15);
}

#[test]
fn trait_objects_of_traits_that_require_each_other() {
    // Neither trait inlines the other: each vtable reaches the other's by
    // address, so the two layouts agree wherever they are used.
    assert_eq!(
        int("trait P is type(Q) { fn p(s: &Self): int; }
             trait Q is type(P) { fn q(s: &Self): int; }
             struct S {}
             impl P for S { fn p(s: &Self): int { 1 } }
             impl Q for S { fn q(s: &Self): int { 2 } }
             fn probe(): int { let s = S {}; let o: &any(P) = &s; let w: &any(Q) = o; (o.q() * 10) + w.p() }"),
        21
    );
}

#[test]
fn trait_objects_skip_methods_a_vtable_cannot_call_and_reach_generic_code() {
    let probe = |body: &str| {
        let src = format!(
            "{} fn probe(): int {{ let s = Sq {{ k: 3 }}; {body} }}",
            "trait Shape {
                   fn copied(s: &Self): Self;
                   fn area(s: &Self): int;
                   fn scaled<T>(s: &Self, by: T): int;
                   fn side(s: &Self): int;
               }
               trait Area { fn area(s: &Self): int; }
               struct Sq { k: int }
               impl Shape for Sq {
                   fn copied(s: &Self): Self { Sq { k: s.k } }
                   fn area(s: &Self): int { s.k * s.k }
                   fn scaled<T>(s: &Self, by: T): int { s.k }
                   fn side(s: &Self): int { s.k }
               }
               impl Area for Sq { fn area(s: &Self): int { s.k * 10 } }
               fn generic<T: type(Area)>(x: &T): int { x.area() }
               fn apply<F: type(fn(int): int)>(f: &F, v: int): int { (*f)(v) }
               fn skips(s: &any(Shape)): int { (s.area() * 100) + s.side() }
               fn through(a: &any(Area)): int { generic(a) + Area::area(a) }
               fn value(a: &any(Area)): int { let f: fn(&any(Area)): int = Area::area; f(a) }
               fn call(f: &any(fn(int): int), v: int): int { apply(f, v) }"
        );
        int(&src)
    };
    assert_eq!(probe("skips(&s)"), 903);
    assert_eq!(probe("through(&s)"), 60);
    assert_eq!(probe("value(&s)"), 30);
    assert_eq!(probe("let add = |v: int| v + 4; call(&add, 1)"), 5);
}
