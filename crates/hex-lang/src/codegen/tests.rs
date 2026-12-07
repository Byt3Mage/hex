//! End-to-end tests: a package written in a string is compiled by the
//! driver, linked with the runtime's module, and run on
//! `hex_runtime::Runtime`. Each test calls an exported function and checks
//! the word it returns, or the trap it raises.
//!
//! Every call is also run by the compile-time interpreter, which must give
//! the same word or the same trap. The interpreter runs MIR and the VM the
//! bytecode compiled from it, so each test checks code generation, the
//! VM and the interpreter against each other as well as its own answer.

use hex_runtime::Error;
use hex_vm::{Trap, word};

use crate::{
    comptime::{
        Machine,
        errors::ComptimeErrorKind,
        memory::{bytes_of, word as word_of},
    },
    driver::test_support::{database, listing, package, run},
    mir::{
        Trap as MirTrap,
        instance::{Instance, Item},
    },
    sema::{test_support::item, ty::List},
};

/// The steps a call may take at compile time: enough for every test here.
const STEPS: u64 = 200_000_000;

/// The single result word of the export `name` of `src`, compiled as the
/// package `app`, which the call at compile time must give too.
fn call(src: &str, name: &str, args: &[i64]) -> i64 {
    let program = package(&[("app", src)]);
    let words: Vec<word> = args.iter().map(|&a| a as word).collect();
    let result = match run(&program, "app", name, &words, 1) {
        Ok(results) => results[0] as i64,
        Err(error) => panic!("{error}\n{}", listing(&program)),
    };
    match at_compile_time(src, name, args) {
        Ok((value, size)) => assert_eq!(
            truncate(result as u64, size),
            value,
            "`{name}` gives {result} on the VM and {value} at compile time"
        ),
        Err(kind) => panic!("`{name}` gives {result} on the VM and stops at compile time: {kind}"),
    }
    result
}

/// The result of `name` in `src` run at compile time, with its size in
/// bytes, or the error it stops with. Each argument is passed in the size
/// of its parameter.
fn at_compile_time(src: &str, name: &str, args: &[i64]) -> Result<(u64, u64), ComptimeErrorKind> {
    let mut db = database(&[("app", src)]);
    let app = db.interner.intern("app");
    let package = db.package_by_name(app).expect("the package is added");
    let def = item(&mut db, package, name);
    let sig = db.fn_sig(def);
    let mut bytes = Vec::with_capacity(args.len());
    for (&arg, &param) in args.iter().zip(sig.params.iter()) {
        let size = db.layout(param).size;
        bytes.push(bytes_of(arg as u64, size));
    }
    let size = db.layout(sig.ret).size;
    let id = db
        .instances
        .intern(Instance { item: Item::Def(def), args: List::EMPTY });
    let mut machine = Machine::new(&mut db);
    machine.step_limit = STEPS;
    let result = machine.call(id, bytes).map_err(|error| error.kind)?;
    Ok((word_of(&result), size))
}

/// The low `size` bytes of `value`, as the interpreter holds a value of
/// that size.
fn truncate(value: u64, size: u64) -> u64 {
    match size {
        8.. => value,
        _ => value & ((1 << (size * 8)) - 1),
    }
}

/// The VM trap the export `name` of `src` ends with.
fn vm_trap(src: &str, name: &str, args: &[i64]) -> Trap {
    let program = package(&[("app", src)]);
    let args: Vec<word> = args.iter().map(|&a| a as word).collect();
    match run(&program, "app", name, &args, 1) {
        Err(Error::Trapped(trap)) => trap,
        other => panic!("expected a trap, got {other:?}\n{}", listing(&program)),
    }
}

/// The language trap the export `name` of `src` raises, which it raises at
/// compile time too.
fn trap(src: &str, name: &str, args: &[i64]) -> MirTrap {
    let trap = match vm_trap(src, name, args) {
        Trap::UncaughtThrow(code) => MirTrap::from_code(code).unwrap_or_else(|| panic!("unknown trap code {code}")),
        other => panic!("expected a language trap, got {other:?}"),
    };
    match at_compile_time(src, name, args) {
        // The VM's shadow stack and the interpreter's limit on nested calls
        // are not the same size, so running out of either is a match.
        Err(ComptimeErrorKind::DepthLimit { .. }) if trap == MirTrap::StackOverflow => {}
        Err(ComptimeErrorKind::Trap(at_compile_time)) => assert_eq!(
            trap, at_compile_time,
            "`{name}` traps with {trap:?} on the VM and {at_compile_time:?} at compile time"
        ),
        other => panic!("`{name}` traps with {trap:?} on the VM and gives {other:?} at compile time"),
    }
    trap
}

#[test]
fn arithmetic() {
    let src = "pub fn add(a: int, b: int): int { a + b }
               pub fn mix(a: int, b: int): int { (a * b) - (a / b) + (a % b) }";
    assert_eq!(call(src, "add", &[2, 40]), 42);
    assert_eq!(call(src, "mix", &[7, 2]), 14 - 3 + 1);
    assert_eq!(call(src, "mix", &[-7, 2]), -14 + 3 - 1);
}

#[test]
fn overflow_traps() {
    let src = "pub fn add(a: int, b: int): int { a + b }
               pub fn narrow(a: u8, b: u8): u8 { a + b }
               pub fn div(a: int, b: int): int { a / b }";
    assert_eq!(trap(src, "add", &[i64::MAX, 1]), MirTrap::Overflow);
    assert_eq!(trap(src, "narrow", &[200, 100]), MirTrap::Overflow);
    assert_eq!(call(src, "narrow", &[200, 55]), 255);
    assert!(matches!(vm_trap(src, "div", &[1, 0]), Trap::DivisionByZero));
}

#[test]
fn control_flow() {
    let src = "pub fn sum(n: int): int { var acc = 0; for i in 0..n { acc += i; } acc }
               pub fn pick(x: int): int { match x { 0 => 10, 1..=4 => 20, n if n > 100 => n, _ => 30 } }
               pub fn fib(n: int): int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }";
    assert_eq!(call(src, "sum", &[10]), 45);
    assert_eq!(call(src, "pick", &[0]), 10);
    assert_eq!(call(src, "pick", &[3]), 20);
    assert_eq!(call(src, "pick", &[500]), 500);
    assert_eq!(call(src, "pick", &[7]), 30);
    assert_eq!(call(src, "fib", &[15]), 610);
}

#[test]
fn counted_ranges() {
    let src = "pub fn sum(a: int, n: int): int { var acc = 0; for i in a..+n { acc += i; } acc }
               pub fn sum_inclusive(a: int, n: int): int { var acc = 0; for i in a..+=n { acc += i; } acc }
               fn len(xs: &[int]): int { var k = 0; for x in xs { k += 1; } k }
               pub fn slice(at: int, n: int): int { let a = [5, 6, 7, 8]; let s = &a[at..+n]; len(s) * 100 + s[0] }
               pub fn inclusive_slice(): int { let a = [5, 6, 7, 8]; len(&a[1..=2]) }
               pub fn end(a: int, n: int): int { (a..+n).end }";
    assert_eq!(call(src, "sum", &[2, 3]), 2 + 3 + 4);
    assert_eq!(call(src, "sum_inclusive", &[2, 3]), 2 + 3 + 4 + 5);
    assert_eq!(call(src, "slice", &[1, 2]), 200 + 6);
    assert_eq!(call(src, "inclusive_slice", &[]), 2);
    assert_eq!(trap(src, "slice", &[3, 2]), MirTrap::OutOfBounds);
    assert_eq!(call(src, "end", &[40, 2]), 42);
    assert_eq!(trap(src, "end", &[i64::MAX, 1]), MirTrap::Overflow);
}

#[test]
fn structs_and_arrays() {
    let src = "struct P { x: int, y: int }
               fn swap(p: P): P { P { x: p.y, y: p.x } }
               pub fn structs(a: int, b: int): int { let q = swap(P { x: a, y: b }); (q.x * 10) + q.y }
               pub fn arrays(i: int): int { let a = [1, 2, 3, 4]; a[i] }
               fn total(xs: &[int]): int { var t = 0; for x in xs { t += *x; } t }
               pub fn slices(): int { let a = [5, 6, 7]; total(&a) }";
    assert_eq!(call(src, "structs", &[1, 2]), 21);
    assert_eq!(call(src, "arrays", &[2]), 3);
    assert_eq!(trap(src, "arrays", &[4]), MirTrap::OutOfBounds);
    assert_eq!(call(src, "slices", &[]), 18);
}

#[test]
fn unions_and_optionals() {
    let src = "union Shape { circle: int, square: int, none }
               fn area(s: Shape): int { match s { .{ circle } => 3 * circle * circle, .{ square } => square * square, .{ none } => 0 } }
               pub fn shapes(k: int): int { area(.{ circle: k }) + area(.{ square: k }) + area(.{ none }) }
               fn find(x: int): ?int { if x > 0 { x } else { null } }
               pub fn optionals(x: int): int { find(x) or 99 }";
    assert_eq!(call(src, "shapes", &[2]), 12 + 4);
    assert_eq!(call(src, "optionals", &[5]), 5);
    assert_eq!(call(src, "optionals", &[-5]), 99);
}

#[test]
fn closures_and_dynamic_calls() {
    let src = "trait Area { fn area(s: &Self): int; }
               struct Sq { k: int }
               impl Area for Sq { fn area(s: &Self): int { s.k * s.k } }
               fn measure(shape: &any(Area)): int { shape.area() }
               fn twice<F: type(fn(int): int)>(f: F, v: int): int { f(f(v)) }
               pub fn closures(k: int): int { let add = |v: int| v + k; twice(add, 1) }
               pub fn dynamic(k: int): int { let s = Sq { k: k }; measure(&s) }";
    assert_eq!(call(src, "closures", &[5]), 11);
    assert_eq!(call(src, "dynamic", &[6]), 36);
}

#[test]
fn trait_objects_with_several_traits_and_upcasts() {
    let src = concat!(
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
               fn bare(o: &any(B, E)): int { let x: &any = o; match x.type_info().struct_type { null => 0, _ => 1 } }
               fn many(s: &S, t: &S): int {
                   let xs: [&any(B, E); 2] = [s, t];
                   var total = 0;
                   for x in &xs { total = (total * 100) + x.e(); }
                   total
               }",
        "pub fn run(v: int): int { let s = S { v: v }; multi(&s) }
         pub fn run_deep(v: int): int { let s = S { v: v }; deep(&s) }
         pub fn run_up(v: int): int { let s = S { v: v }; up(&s) }
         pub fn run_subset(v: int): int { let s = S { v: v }; subset(&s) }
         pub fn run_bare(v: int): int { let s = S { v: v }; bare(&s) }
         pub fn run_many(v: int): int { let s = S { v: v }; let t = S { v: v + 1 }; many(&s, &t) }"
    );
    // A method of a listed trait's first supertrait, of the trait, and of
    // a second listed trait.
    assert_eq!(call(src, "run", &[10]), 111215);
    // `D` inlines `C`, and reaches `B`, which inlines `A`, by address.
    assert_eq!(call(src, "run_deep", &[10]), 11121314);
    assert_eq!(call(src, "run_up", &[10]), 121113);
    assert_eq!(call(src, "run_subset", &[10]), 131511);
    assert_eq!(call(src, "run_bare", &[10]), 1);
    assert_eq!(call(src, "run_many", &[10]), 1516);
}

#[test]
fn trait_objects_too_wide_for_registers() {
    // Eight traits make a reference of nine words, held in memory.
    let mut src = String::from("struct S { v: int }\n");
    for k in 1..=8 {
        src += &format!(
            "trait T{k} {{ fn m{k}(s: &Self): int; }} impl T{k} for S {{ fn m{k}(s: &Self): int {{ s.v + {k} }} }}\n"
        );
    }
    src += "fn wide(o: &any(T1, T2, T3, T4, T5, T6, T7, T8)): int { let n: &any(T8, T1) = o; (o.m1() * 10000) + (n.m8() * 100) + n.m1() }
            pub fn run(v: int): int { let s = S { v: v }; wide(&s) }";
    assert_eq!(call(&src, "run", &[10]), 111811);
}

#[test]
fn trait_objects_skip_methods_a_vtable_cannot_call_and_reach_generic_code() {
    let src = concat!(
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
               fn call(f: &any(fn(int): int), v: int): int { apply(f, v) }",
        "pub fn run_skips(k: int): int { let s = Sq { k: k }; skips(&s) }
         pub fn run_through(k: int): int { let s = Sq { k: k }; through(&s) }
         pub fn run_value(k: int): int { let s = Sq { k: k }; value(&s) }
         pub fn run_call(k: int): int { let add = |v: int| v + k; call(&add, 1) }"
    );
    // The vtable for `Shape` holds `area` and `side` only.
    assert_eq!(call(src, "run_skips", &[3]), 903);
    // A generic function instantiated for `any(Area)`, a trait method
    // named on it, and taken as a value, all go through the vtable.
    assert_eq!(call(src, "run_through", &[3]), 60);
    assert_eq!(call(src, "run_value", &[3]), 30);
    assert_eq!(call(src, "run_call", &[4]), 5);
}

#[test]
fn trait_objects_cast_to_their_type() {
    let src = "trait Show { fn show(s: &Self): int; }
               struct A { v: int }
               struct B { v: int }
               impl Show for A { fn show(s: &Self): int { s.v } }
               impl Show for B { fn show(s: &Self): int { s.v * 2 } }
               fn read(o: &any(Show)): int {
                   let x: &any = o;
                   match o.cast(A) { null => 0, _ => (o.cast(A)!.v * 10) + x.cast(A)!.v }
               }
               fn bump(o: &&mut any(Show)): int {
                   let b = o.cast(B);
                   match b { null => {}, _ => { b!.v += 1; } }
                   o.show()
               }
               pub fn run_a(v: int): int { let a = A { v: v }; read(&a) }
               pub fn run_b(v: int): int { let b = B { v: v }; read(&b) }
               pub fn run_mut(v: int): int {
                   var b = B { v: v };
                   let o: &mut any(Show) = &mut b;
                   bump(&o) + (b.v * 100)
               }";
    assert_eq!(call(src, "run_a", &[4]), 44);
    assert_eq!(call(src, "run_b", &[4]), 0);
    // `cast` through `&&mut` gives a `?&mut B`, and `show` reaches the
    // object through both references.
    assert_eq!(call(src, "run_mut", &[4]), 510);
}

#[test]
fn vtables_of_traits_that_require_each_other_point_at_each_other() {
    let src = "trait P is type(Q) { fn p(s: &Self): int; }
               trait Q is type(P) { fn q(s: &Self): int; }
               struct S { v: int }
               impl P for S { fn p(s: &Self): int { s.v + 1 } }
               impl Q for S { fn q(s: &Self): int { s.v + 2 } }
               pub fn run(v: int): int { let s = S { v: v }; let o: &any(P) = &s; let w: &any(Q) = o; (o.q() * 100) + w.p() }";
    assert_eq!(call(src, "run", &[10]), 1211);
}

#[test]
fn heap_values_survive_collection() {
    let src = "pub fn vecs(n: int): int {
                   var v: List(int) = List::new();
                   for i in 0..n { v.push(i); }
                   var t = 0;
                   for x in &v[0..v.len()] { t += *x; }
                   t + v.len()
               }
               struct Node { value: int, next: ?&Node }
               pub fn chains(n: int): int {
                   var keep: ?&Node = null;
                   for i in 0..n {
                       let node: &Node = @alloc(Node { value: i, next: keep });
                       keep = if (i % 64) == 0 { null } else { node };
                   }
                   var t = 0;
                   while let node! = keep { t += node.value; keep = node.next; }
                   t
               }";
    // Growing to 20000 elements copies the buffer many times over, and
    // each old buffer is garbage.
    assert_eq!(call(src, "vecs", &[20_000]), 199_990_000 + 20_000);
    // The chain kept at the end is the values 64k+1 ..= n-1. A million
    // nodes are far more than the 1 MiB memory holds at once.
    let n = 1_000_000;
    let start = ((n - 1) / 64) * 64 + 1;
    let expected: i64 = (start..n).sum();
    assert_eq!(call(src, "chains", &[n]), expected);
}

#[test]
fn strings() {
    let src = r#"pub fn text(): int {
                     var s = String::from("héllo");
                     s.push('!');
                     s.push_str(" world");
                     let view = s.as_str();
                     if view == "héllo! world" { view.len() } else { 0 }
                 }"#;
    assert_eq!(call(src, "text", &[]), 13);
}

#[test]
fn vec_operations() {
    let src =
        "fn filled(n: int): List(int) { var v: List(int) = List::with_capacity(2); for i in 0..n { v.push(i); } v }
               pub fn edits(): int {
                   var v = filled(6);
                   v.insert(0, 100);
                   let a = v.remove(3);
                   let b = v.swap_remove(1);
                   let c = v.pop() or 99;
                   v.truncate(3);
                   var w = filled(3);
                   v.append(&mut w);
                   v.extend(filled(2));
                   var t = 0;
                   for x in &v[0..v.len()] { t = (t * 10) + *x; }
                   (t * 1000) + (a * 100) + (b * 10) + c + (w.len() * 1000000000)
               }
               pub fn bounds(i: int): int { var v = filled(3); v.remove(i) }
               pub fn empty_pop(): int { var v: List(int) = List::new(); v.pop() or 7 }";
    // filled(6) = [0..6]; insert → [100,0,1,2,3,4,5]; remove(3) = 2 →
    // [100,0,1,3,4,5]; swap_remove(1) = 0 → [100,5,1,3,4]; pop = 4 →
    // [100,5,1,3]; truncate(3) → [100,5,1]; append [0,1,2] and extend
    // [0,1] → [100,5,1,0,1,2,0,1].
    // `edits` folds the elements as decimal digits, then adds `a`, `b`
    // and `c` (2, 0 and 4) as three more digits.
    let digits = [100, 5, 1, 0, 1, 2, 0, 1].iter().fold(0, |t, x| (t * 10) + x);
    assert_eq!(call(src, "edits", &[]), (digits * 1000) + 204);
    assert_eq!(call(src, "bounds", &[2]), 2);
    assert_eq!(trap(src, "bounds", &[3]), MirTrap::OutOfBounds);
    assert_eq!(trap(src, "bounds", &[-1]), MirTrap::OutOfBounds);
    assert_eq!(call(src, "empty_pop", &[]), 7);
}

#[test]
fn tuples_without_a_type() {
    let src = r#"fn same(a: &?int, b: &?int): bool {
                     match .{ a, b } {
                         .{ null, null } => true,
                         .{ a!, b! } => a == b,
                         _ => false,
                     }
                 }
                 fn id<T>(x: T): T { x }
                 pub fn optionals(): int {
                     let x: ?int = 3; let y: ?int = null; let z: ?int = 3;
                     var r = 0;
                     if same(&x, &y) { r += 1; }
                     if same(&x, &z) { r += 10; }
                     if same(&y, &y) { r += 100; }
                     r
                 }
                 pub fn nested(): int {
                     let n = .{ .{ 1, 2 }, 3 };
                     let g = id(.{ 5, false });
                     var r = n.0.1 + n.1 + g.0;
                     if .{ 1, 2 } == .{ 1, 2 } { r += 1000; }
                     r
                 }"#;
    assert_eq!(call(src, "optionals", &[]), 110);
    assert_eq!(call(src, "nested", &[]), 1010);
}

#[test]
fn associated_constants() {
    let src = r#"trait Shape {
                     const SIDES: int;
                     const NAME: &str = "shape";
                     const ANGLES: [int; 2] = [90, 90];
                     fn sides_twice(): int { Self::SIDES * 2 }
                 }
                 struct Tri {}
                 struct Quad {}
                 impl Shape for Tri { const SIDES: int = 3; const NAME: &str = "triangle"; const ANGLES: [int; 2] = [60, 60]; }
                 impl Shape for Quad { const SIDES: int = 4; }
                 struct Cell(T: type) { value: T }
                 impl<T> Cell(T) { const BYTES: int = @sizeof(T); }
                 fn sides<T: type(Shape)>(): int { T::SIDES }
                 fn named<T: type(Shape)>(): int { T::NAME.len() }
                 fn angle<T: type(Shape)>(): int { T::ANGLES[1] }
                 fn same<T: type(Add(T))>(): int where T::Output == T { comptime @sizeof(T::Output) }
                 pub fn traits(): int { (sides<Tri>() * 10) + sides<Quad>() + Tri::SIDES }
                 pub fn defaults(): int { (named<Tri>() * 100) + named<Quad>() + angle<Tri>() + angle<Quad>() }
                 pub fn through_self(): int { (Tri::sides_twice() * 10) + Quad::sides_twice() }
                 pub fn inherent(): int { (Cell(i32)::BYTES * 10) + Cell(u8)::BYTES }
                 pub fn types(): int { same<i32>() + same<i64>() }"#;
    // `Tri` gives every constant; `Quad` leaves `NAME` and `ANGLES` to the
    // trait's defaults.
    assert_eq!(call(src, "traits", &[]), 37);
    assert_eq!(call(src, "defaults", &[]), 800 + 5 + 60 + 90);
    assert_eq!(call(src, "through_self", &[]), 68);
    assert_eq!(call(src, "inherent", &[]), 41);
    assert_eq!(call(src, "types", &[]), 12);
}

#[test]
fn qualified_paths_name_the_trait() {
    let src = "struct V { x: int }
               impl Mul(int) for V { const Output: type = V; fn mul(a: Self, k: int): V { V { x: a.x * k } } }
               impl Mul(V) for V { const Output: type = int; fn mul(a: Self, b: V): int { a.x * b.x } }
               trait K { const N: int; fn zero(): int { 0 } }
               trait J { const N: int; fn zero(): int { 1 } }
               impl K for V { const N: int = 1; }
               impl J for V { const N: int = 2; }
               fn dot<T: type(Mul(int), Mul(T))>(a: T, b: T): (T as Mul(T))::Output where (T as Mul(T))::Output == int { a * b }
               pub fn types(): int {
                   let a: (V as Mul(V))::Output = V { x: 3 } * V { x: 4 };
                   let b: (V as Mul(int))::Output = V { x: 2 } * 5;
                   (a * 100) + b.x
               }
               pub fn values(): int { ((V as K)::N * 100) + ((V as J)::N * 10) + (V as J)::zero() }
               pub fn generic(): int { dot(V { x: 6 }, V { x: 7 }) }";
    // Two impls of `Mul` for one type, picked by their argument.
    assert_eq!(call(src, "types", &[]), 1210);
    // A constant and a function that two traits share, picked by trait.
    assert_eq!(call(src, "values", &[]), 121);
    assert_eq!(call(src, "generic", &[]), 42);
}

#[test]
fn arrays_with_no_elements() {
    // No index fits, so indexing traps; a loop over it never indexes it.
    // Found by the fuzzer.
    let src = "pub fn index(i: int): int { let a: [int; 0] = []; a[i] }
               pub fn nested(n: int): int { let m: [[int; 0]; 0] = []; var t = 0; for i in 0..n { t += m[i][i]; } t }";
    assert_eq!(trap(src, "index", &[0]), MirTrap::OutOfBounds);
    assert_eq!(call(src, "nested", &[0]), 0);
    assert_eq!(trap(src, "nested", &[1]), MirTrap::OutOfBounds);
}

#[test]
fn optionals_matched_through_references() {
    // `v!` and `null` both look through the reference, and `v` is a copy of
    // the value, never a reference into the optional: a change to the
    // optional while `v` is held leaves `v` as it was.
    let src = "pub fn bump(start: int): int {
                   var opt: ?int = start;
                   match &mut opt { v! => { opt = v + 1; }, null => {} }
                   opt or 0
               }
               pub fn absent(): int { let o: ?int = null; match &o { v! => v, null => 7 } }
               pub fn copied(): int {
                   var o: ?int = 1;
                   let r = &mut o;
                   match &o { v! => { *r = null; v }, null => 0 }
               }";
    assert_eq!(call(src, "bump", &[4]), 5);
    assert_eq!(call(src, "absent", &[]), 7);
    assert_eq!(call(src, "copied", &[]), 1);
}

#[test]
fn vecs_filled_with_copies() {
    let src = "struct P { a: int, b: int }
               pub fn ints(n: int): int { let v = List::filled(n, 3); var t = 0; for x in &v { t += *x; } (v.len() * 1000) + t }
               pub fn pairs(n: int): int { let v = List::filled(n, P { a: 1, b: 2 }); (v[n - 1].a * 10) + v[n - 1].b + v.capacity() }
               pub fn refs(n: int): int { let v = List::filled(n, @alloc(5)); *v[n - 1] }";
    // Lengths that are none, one, a power of two and one past it, which
    // makes the last copy shorter than the ones before it.
    for (n, result) in [(0, 0), (1, 1003), (8, 8024), (9, 9027)] {
        assert_eq!(call(src, "ints", &[n]), result, "{n} ints");
    }
    assert_eq!(call(src, "pairs", &[5]), 17);
    assert_eq!(call(src, "refs", &[33]), 5);
    assert_eq!(trap(src, "ints", &[-1]), MirTrap::OutOfBounds);
}

#[test]
fn vecs_from_arrays_and_copies() {
    let src = "pub fn from(): int { var v = List::from([1, 2, 3]); v.push(4); let s = v.into_slice(); (s.len() * 100) + (s[0] * 10) + s[3] }
               pub fn shift(): int { var a = [1, 2, 3, 4]; @copy(&mut a[1..4], &a[0..3]); (a[0] * 1000) + (a[1] * 100) + (a[2] * 10) + a[3] }
               pub fn mismatch(n: int): int { var a = [1, 2]; @copy(&mut a[0..1], &a[0..n]); a[0] }
               pub fn refs(): int { var v: List(&int) = List::new(); v.push(@alloc(5)); v.push(@alloc(6)); v.clear(); v.push(@alloc(7)); *v[0] }";
    assert_eq!(call(src, "from", &[]), 414);
    assert_eq!(call(src, "shift", &[]), 1123);
    assert_eq!(call(src, "mismatch", &[1]), 1);
    assert_eq!(trap(src, "mismatch", &[2]), MirTrap::OutOfBounds);
    assert_eq!(call(src, "refs", &[]), 7);
}

#[test]
fn string_operations() {
    let src = r#"fn ord(a: &str, b: &str): int { match a.cmp(b) { .Less => 1, .Equal => 2, .Greater => 3 } }
                 pub fn compares(): int { (ord("abc", "abd") * 100) + (ord("abc", "abc") * 10) + ord("b", "abc") }
                 pub fn chars(c: u32): int { if let ch! = char::from_u32(c) { var s = String::new(); s.push(ch); s.len() } else { 0 } }
                 pub fn cut(n: int): int { var s = String::from("aé"); s.truncate(n); s.len() }"#;
    assert_eq!(call(src, "compares", &[]), 123);
    assert_eq!(call(src, "chars", &[0x41]), 1);
    assert_eq!(call(src, "chars", &[0xE9]), 2);
    assert_eq!(call(src, "chars", &[0x20AC]), 3);
    assert_eq!(call(src, "chars", &[0x1F600]), 4);
    assert_eq!(call(src, "chars", &[0xD800]), 0);
    assert_eq!(call(src, "chars", &[0x110000]), 0);
    assert_eq!(call(src, "cut", &[1]), 1);
    assert_eq!(call(src, "cut", &[3]), 3);
    assert_eq!(trap(src, "cut", &[2]), MirTrap::CharBoundary);
}

#[test]
fn large_values_and_escaping_locals() {
    let src = "struct Big { a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int, i: int, j: int }
               fn make(k: int): Big { Big { a: k, b: k + 1, c: k + 2, d: k + 3, e: k + 4, f: k + 5, g: k + 6, h: k + 7, i: k + 8, j: k + 9 } }
               fn sum(b: Big): int { b.a + b.b + b.c + b.d + b.e + b.f + b.g + b.h + b.i + b.j }
               pub fn big(k: int): int { let x = make(k); var y = x; y.j = 0; sum(x) + sum(y) }
               fn bump(p: &mut int) { *p += 1; }
               pub fn escape(n: int): int { var total = 0; for i in 0..n { bump(&mut total); } total }
               pub fn deep(n: int): int { let b = make(n); if n == 0 { 0 } else { deep(n - 1) + b.a } }
               pub fn wide(n: int): int { let a = [n; 64]; if n == 0 { 0 } else { wide(n - 1) + a[n % 64] } }";
    assert_eq!(call(src, "big", &[1]), 55 + 45);
    assert_eq!(call(src, "escape", &[5]), 5);
    assert_eq!(call(src, "deep", &[100]), 5050);
    assert!(matches!(vm_trap(src, "deep", &[1_000_000]), Trap::StackOverflow));
    // The array is built in its local, so a call takes about 512 bytes of
    // shadow stack: 100 calls fit the 64 KiB, and 1000 run out of it long
    // before the VM's call frames do.
    assert_eq!(call(src, "wide", &[100]), 5050);
    assert_eq!(trap(src, "wide", &[1000]), MirTrap::StackOverflow);
    // One frame larger than the whole stack overflows it at once, rather
    // than wrapping the stack pointer around. Found by the fuzzer.
    let huge = "pub fn huge(): int { var a = [0; 65536]; a[3] = 2; a[3] }";
    assert!(matches!(vm_trap(huge, "huge", &[]), Trap::UncaughtThrow(6)));
}

#[test]
fn builtins_casts_and_function_values() {
    let src = "pub fn swaps(a: int, b: int): int {
                   var x = a; var y = b;
                   @swap(&mut x, &mut y);
                   let old = @replace(&mut x, 7);
                   (old * 100) + (x * 10) + y
               }
               pub fn takes(): int { var v: List(int) = List::new(); v.push(4); let w = @take(&mut v); (w.len() * 10) + v.len() }
               pub fn floats(a: int): int { let f = (a as f64) * 1.5; let g = (f as f32) + 0.25; (g as f64 * 4.0) as int }
               pub fn narrow(a: int): int { ((a as u8) as int) + ((a as i8) as int) }
               fn double(v: int): int { v * 2 }
               pub fn values(k: int): int { let f: fn(int): int = double; let g: fn(int): int = |v| v + 1; f(g(k)) }";
    assert_eq!(call(src, "swaps", &[1, 2]), 271);
    assert_eq!(call(src, "takes", &[]), 10);
    assert_eq!(call(src, "floats", &[3]), 19);
    assert_eq!(call(src, "narrow", &[200]), 200 - 56);
    assert_eq!(call(src, "values", &[4]), 10);
}

#[test]
fn assignments_read_their_destination() {
    let src = "struct P { x: int, y: int }
               pub fn direct(): int { var p = P { x: 1, y: 2 }; p = P { x: p.y, y: p.x }; (p.x * 10) + p.y }
               pub fn through_ref(): int { var b = 1; let r = &mut b; b = @replace(r, 5); b }";
    assert_eq!(call(src, "direct", &[]), 21);
    // `@replace` copies the old value out, then writes the new one through
    // `r`: building into `b` itself would leave it 5.
    assert_eq!(call(src, "through_ref", &[]), 1);
}

#[test]
fn hashing_writes_what_equality_compares() {
    let src =
        "fn h<T: type(Hash)>(x: &T): u64 { var s = DefaultHasher::new().build(); Hash::hash(x, &mut s); s.finish() }
               enum Color { Red, Green }
               struct P { x: int, y: int }
               impl Eq for P { fn eq(a: &Self, b: &Self): bool { a.x == b.x } }
               impl Hash for P { fn hash<H: type(Hasher)>(p: &Self, h: &mut H) { Hash::hash(&p.x, h) } }
               pub fn same(): int {
                   let a = (h(&1) == h(&1)) and (h(&0.0) == h(&-0.0)) and (h(&\"ab\") == h(&String::from(\"ab\")));
                   let b = (h(&.{ 1, true }) == h(&.{ 1, true })) and (h(&[1, 2]) == h(&[1, 2]));
                   let c = (h(&Color::Green) == h(&Color::Green)) and (h(&P { x: 1, y: 2 }) == h(&P { x: 1, y: 9 }));
                   let five = &5;
                   let d = h(&five) == h(&5);
                   (a and b and c and d) as int
               }
               pub fn apart(): int {
                   let a = (h(&1) != h(&2)) and (h(&\"ab\") != h(&\"ba\")) and (h(&Color::Red) != h(&Color::Green));
                   let none: ?int = null;
                   let zero: ?int = 0;
                   let s1: &[&str] = &[\"ab\", \"c\"];
                   let s2: &[&str] = &[\"a\", \"bc\"];
                   let b = (h(&none) != h(&zero)) and (h(&s1) != h(&s2));
                   (a and b) as int
               }";
    assert_eq!(call(src, "same", &[]), 1);
    assert_eq!(call(src, "apart", &[]), 1);
}

#[test]
fn maps_insert_find_remove_and_grow() {
    let src = "pub fn squares(n: int): int {
                   var m: Map(int, int) = Map::new();
                   for i in 0..n { m.insert(i, i * i); }
                   // Removing every even key shifts entries back into the holes.
                   for i in 0..n { if (i % 2) == 0 { m.remove(&i); } }
                   var missing = 0;
                   for i in 0..n { if m.contains(&i) == ((i % 2) == 0) { missing += 1; } }
                   var total = 0;
                   for .{ k, v } in &m { total += *v; }
                   total + (missing * 1000000000) + (m.len() * 1000000000000)
               }
               pub fn replace(): int {
                   var m: Map(&str, int) = Map::with_capacity(2);
                   let first = m.insert(\"a\", 1) or 0;
                   let second = m.insert(\"a\", 2) or 0;
                   m[&\"a\"] += 40;
                   for .{ k, v } in &mut m { *v += 1; }
                   let gone = m.remove(&\"b\") or 0;
                   (first * 1000) + (second * 100) + m[&\"a\"] + gone
               }
               pub fn moves(): int {
                   var m: Map(int, List(int)) = Map::new();
                   m.insert(1, List::from([1, 2]));
                   m[&1].push(3);
                   let v = m.remove(&1) or List::new();
                   m.clear();
                   v.len() + (m.len() * 10) + (((not m.contains(&1)) as int) * 100)
               }
               pub fn missing(k: int): int {
                   var m: Map(int, int) = Map::new();
                   m.insert(1, 10);
                   m[&k]
               }";
    // The odd squares below 100 sum to 166650; 50 keys are left.
    assert_eq!(call(src, "squares", &[100]), 166650 + (50 * 1000000000000));
    // No value before the first insert, 1 replaced by the second, then
    // 2 + 40 + 1 under `"a"`, and nothing removed.
    assert_eq!(call(src, "replace", &[]), 143);
    assert_eq!(call(src, "moves", &[]), 103);
    assert_eq!(call(src, "missing", &[1]), 10);
    assert_eq!(trap(src, "missing", &[2]), MirTrap::MissingKey);
}

#[test]
fn index_traits_give_places() {
    let src = "struct Grid { cells: [int; 9] }
               struct At { x: int, y: int }
               impl Index(At) for Grid {
                   const Output: type = int;
                   fn index(g: &Self, p: At): &int { &g.cells[(p.y * 3) + p.x] }
               }
               impl IndexMut(At) for Grid {
                   fn index_mut(g: &mut Self, p: At): &mut int { &mut g.cells[(p.y * 3) + p.x] }
               }
               pub fn places(): int {
                   var g = Grid { cells: [0; 9] };
                   g[.{ x: 1, y: 1 }] = 5;
                   g[.{ x: 1, y: 1 }] += 2;
                   let r = &mut g[.{ x: 0, y: 2 }];
                   *r = 9;
                   let shared = &g;
                   (shared[.{ x: 1, y: 1 }] * 10) + g.cells[6]
               }";
    assert_eq!(call(src, "places", &[]), 79);
}

#[test]
fn for_walks_every_core_iterable() {
    // Ranges, an array by value, a list behind `&mut`, `&` and by value, a
    // map behind `&mut` and `&`, and a `str`'s characters.
    let src = "pub fn run(): int {
                   var t = 0;
                   for i in 0..4 { t += i; }
                   for i in 1..=3 { t += i * 10; }
                   let top: u8 = 255;
                   var n = 0;
                   for b in 250..=top { n += 1; }
                   t += n * 100;
                   for x in [1, 2, 3] { t += x * 1000; }
                   var v = List::from([1, 2]);
                   for x in &mut v { *x *= 2; }
                   for x in &v { t += *x * 10000; }
                   for x in v { t += x * 100000; }
                   var m: Map(int, int) = Map::new();
                   m.insert(1, 5);
                   m.insert(2, 7);
                   for .{ k, x } in &mut m { *x += *k; }
                   for .{ k, x } in &m { t += *x * 1000000; }
                   var c = 0;
                   for ch in \"a\u{e9}\u{20ac}\u{1f600}\".chars() { c += ch as int; }
                   t + (c * 100000000)
               }
               pub fn from(start: u8): int { var n = 0; for b in start.. { n += 1; } n }";
    assert_eq!(call(src, "run", &[]), 13720615666666);
    // `RangeFrom` gives the last `u8`, then traps when asked for more.
    assert_eq!(trap(src, "from", &[250]), MirTrap::Overflow);
}

#[test]
fn for_takes_user_iterators_and_containers() {
    // A user's iterator, by value and advanced in place through `&mut`,
    // and a user's container through `Iterable`.
    let src = "struct Countdown { n: int }
               impl Iterator for Countdown {
                   const Item: type = int;
                   fn next(c: &mut Self): ?int {
                       if c.n == 0 { return null; }
                       c.n -= 1;
                       c.n + 1
                   }
               }
               struct Bag { items: [int; 3] }
               impl Iterable for Bag {
                   const Iter: type(Iterator) = SliceIter(int);
                   fn iter(b: &Self): SliceIter(int) { b.items.iter() }
               }
               pub fn run(): int {
                   var t = 0;
                   var c = Countdown { n: 5 };
                   for x in &mut c { if x == 4 { break; } }
                   for x in c { t += x * 10; }
                   let b = Bag { items: [1, 2, 3] };
                   for x in &b { t += *x * 100; }
                   t
               }";
    assert_eq!(call(src, "run", &[]), 60 + 600);
}

#[test]
fn deref_reaches_the_target() {
    // `Stack` stands for its `List`, which stands for a slice: methods,
    // indexing, `for` and writes go through both.
    let src = "struct Stack { items: List(int) }
               impl Deref for Stack {
                   const Target: type = List(int);
                   fn deref(s: &Self): &List(int) { &s.items }
               }
               impl DerefMut for Stack {
                   fn deref_mut(s: &mut Self): &mut List(int) { &mut s.items }
               }
               fn total(xs: &[int]): int { var t = 0; for x in xs { t += *x; } t }
               pub fn run(): int {
                   var s = Stack { items: List::new() };
                   s.push(1);
                   s.push(2);
                   s.push(3);
                   s[0] = 10;
                   s[1] += 5;
                   var n = 0;
                   for x in &mut s { *x += 1; n += 1; }
                   let list: &List(int) = &s;
                   (total(list) * 10) + (s.len() * n)
               }";
    assert_eq!(call(src, "run", &[]), (((11 + 8 + 4) * 10) + 9));
    // A `List` coerces to its slice, and a `String` to its `str`.
    let src = "fn first(xs: &[int]): int { xs[0] }
               fn size(s: &str): int { s.len() }
               pub fn run(): int {
                   var v = List::from([4, 5]);
                   let m: &mut [int] = &mut v;
                   m[1] = 7;
                   let s = String::from(\"hé\");
                   (first(&v) * 100) + (v[1] * 10) + size(&s)
               }";
    assert_eq!(call(src, "run", &[]), 473);
}

#[test]
fn optional_chains_take_the_value_for_mut_methods() {
    // `o?.push(x)` takes the value out, calls `push` on it, and puts it
    // back, so the change reaches the optional. While the method runs the
    // optional is `null`, as after `@take`.
    let src = "struct Log { seen: ?int }
               fn note(v: &mut List(int), log: &mut Log, o: &?List(int)) {
                   log.seen = match o { _! => 1, null => 0 };
                   v.push(9);
               }
               pub fn pushes(): int {
                   var o: ?List(int) = List::from([1]);
                   o?.push(2);
                   let last = o?.pop() or null;
                   let none: ?List(int) = null;
                   var n = none;
                   n?.push(5);
                   ((o?.len() or 0) * 100) + ((last or 0) * 10) + (n?.len() or 1)
               }
               pub fn during(): int {
                   var o: ?List(int) = List::new();
                   var log = Log { seen: null };
                   let r = &o;
                   o?.note(&mut log, r);
                   ((log.seen or 9) * 10) + (o?.len() or 0)
               }";
    assert_eq!(call(src, "pushes", &[]), 121);
    // `note` sees the optional as `null`, then its push reaches it.
    assert_eq!(call(src, "during", &[]), 1);
}
