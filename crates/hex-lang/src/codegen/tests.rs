//! End-to-end tests: a package written in a string is compiled by the
//! driver, linked with the runtime's module, and run on
//! `hex_runtime::Runtime`. Each test calls an exported function and checks
//! the word it returns, or the trap it raises.

use hex_runtime::Error;
use hex_vm::{Trap, word};

use crate::{
    driver::test_support::{listing, package, run},
    mir::Trap as MirTrap,
};

/// The single result word of the export `name` of `src`, compiled as the
/// package `app`.
fn call(src: &str, name: &str, args: &[i64]) -> i64 {
    let program = package(&[("app", src)]);
    let args: Vec<word> = args.iter().map(|&a| a as word).collect();
    match run(&program, "app", name, &args, 1) {
        Ok(results) => results[0] as i64,
        Err(error) => panic!("{error}\n{}", listing(&program)),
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

/// The language trap the export `name` of `src` raises.
fn trap(src: &str, name: &str, args: &[i64]) -> MirTrap {
    match vm_trap(src, name, args) {
        Trap::UncaughtThrow(code) => MirTrap::from_code(code).unwrap_or_else(|| panic!("unknown trap code {code}")),
        other => panic!("expected a language trap, got {other:?}"),
    }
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
                   var v: vec(int) = vec::new();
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
                     var s = string::from("héllo");
                     s.push('!');
                     s.push_str(" world");
                     let view = s.as_str();
                     if view == "héllo! world" { view.len() } else { 0 }
                 }"#;
    assert_eq!(call(src, "text", &[]), 13);
}

#[test]
fn vec_operations() {
    let src = "fn filled(n: int): vec(int) { var v: vec(int) = vec::with_capacity(2); for i in 0..n { v.push(i); } v }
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
               pub fn empty_pop(): int { var v: vec(int) = vec::new(); v.pop() or 7 }";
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
fn vecs_from_arrays_and_copies() {
    let src = "pub fn from(): int { var v = vec::from([1, 2, 3]); v.push(4); let s = v.into_slice(); (s.len() * 100) + (s[0] * 10) + s[3] }
               pub fn shift(): int { var a = [1, 2, 3, 4]; @copy(&mut a[1..4], &a[0..3]); (a[0] * 1000) + (a[1] * 100) + (a[2] * 10) + a[3] }
               pub fn mismatch(n: int): int { var a = [1, 2]; @copy(&mut a[0..1], &a[0..n]); a[0] }
               pub fn refs(): int { var v: vec(&int) = vec::new(); v.push(@alloc(5)); v.push(@alloc(6)); v.clear(); v.push(@alloc(7)); *v[0] }";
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
                 pub fn chars(c: u32): int { if let ch! = char::from_u32(c) { var s = string::new(); s.push(ch); s.len() } else { 0 } }
                 pub fn cut(n: int): int { var s = string::from("aé"); s.truncate(n); s.len() }"#;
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
}

#[test]
fn builtins_casts_and_function_values() {
    let src = "pub fn swaps(a: int, b: int): int {
                   var x = a; var y = b;
                   @swap(&mut x, &mut y);
                   let old = @replace(&mut x, 7);
                   (old * 100) + (x * 10) + y
               }
               pub fn takes(): int { var v: vec(int) = vec::new(); v.push(4); let w = @take(&mut v); (w.len() * 10) + v.len() }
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
