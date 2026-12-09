//! End-to-end tests: a package written in a string is compiled by the
//! driver, linked with the runtime's module, and run on
//! `hex_runtime::Runtime`. Each test calls an exported function and checks
//! the word it returns, or the trap it raises.
//!
//! Every call is also run by the compile-time interpreter, which must give
//! the same word or the same trap. The interpreter runs MIR and the VM the
//! bytecode compiled from it, so each test checks code generation, the
//! VM and the interpreter against each other as well as its own answer.
//!
//! - `library_types`: the runtime's Rust types against the same Hexlang types.
//! - `malformed`: a body that breaks an invariant of a verified one.

mod library_types;
mod malformed;

use hex_runtime::Error;
use hex_vm::{Trap, word};

use crate::{
    comptime::{errors::ComptimeErrorKind, memory::word as word_of},
    driver::test_support::{database, listing, package, run},
    mir::Trap as MirTrap,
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

/// `call` for code that compile time cannot run, such as code using raw
/// pointers (spec 7.6.3): the result on the VM alone.
fn call_on_vm(src: &str, name: &str, args: &[i64]) -> i64 {
    let program = package(&[("app", src)]);
    let words: Vec<word> = args.iter().map(|&a| a as word).collect();
    match run(&program, "app", name, &words, 1) {
        Ok(results) => results[0] as i64,
        Err(error) => panic!("{error}\n{}", listing(&program)),
    }
}

/// The result of `name` in `src` run at compile time, with its size in
/// bytes, or the error it stops with. Each argument is passed in the size
/// of its parameter.
fn at_compile_time(src: &str, name: &str, args: &[i64]) -> Result<(u64, u64), ComptimeErrorKind> {
    let mut db = database(&[("app", src)]);
    let app = db.interner.intern("app");
    let package = db.package_by_name(app).expect("the package is added");
    let args: Vec<u64> = args.iter().map(|&arg| arg as u64).collect();
    match crate::driver::evaluate::at_compile_time(&mut db, package, name, &args, STEPS) {
        Ok(finished) => Ok((word_of(&finished.bytes), finished.bytes.len() as u64)),
        Err(stopped) => Err(stopped
            .kind
            .unwrap_or_else(|| panic!("`{name}` cannot run: {}", stopped.message))),
    }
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

// rule: 12.1.2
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
fn checked_arithmetic_on_wide_integers_is_one_instruction() {
    // The overflow test, its check and the operation are one checked
    // instruction, which throws the overflow trap's code itself.
    let src = "pub fn add(a: int, b: int): int { a + b }
               pub fn sub(a: u64, b: u64): u64 { a - b }
               pub fn mul(a: int, b: int): int { a * b }";
    let program = package(&[("app", src)]);
    let text = listing(&program);
    for op in ["ADDO", "USUBO", "MULO"] {
        assert!(text.contains(op), "{text}");
    }
    assert!(!text.contains("XOR") && !text.contains("SDIV"), "{text}");
    assert_eq!(trap(src, "add", &[i64::MAX, 1]), MirTrap::Overflow);
    assert_eq!(trap(src, "sub", &[0, 1]), MirTrap::Overflow);
    assert_eq!(trap(src, "mul", &[i64::MIN, -1]), MirTrap::Overflow);
    assert_eq!(call(src, "mul", &[-6, 7]), -42);
}

// rule: 12.5.15, 12.5.16, 12.5.17, 12.5.18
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

// rule: 12.5.17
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

// rule: 12.5.15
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

// rule: 12.5.19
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

// rule: 12.1.12
#[test]
fn what_no_value_reaches_is_marked_unreachable() {
    // The arms cover every `bool`, so the end of the match is reached by no
    // value; the VM traps there if it ever runs.
    let src = "pub fn pick(b: bool): int { match b { true => 1, false => 2 } }";
    let program = package(&[("app", src)]);
    assert!(listing(&program).contains("UNREACHABLE"), "{}", listing(&program));
    assert_eq!(call(src, "pick", &[0]), 2);
}

// rule: 10.0.1, 10.1.5, 10.4.1, 10.11.6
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

// rule: 10.9.3, 10.9.5
#[test]
fn stores_through_raw_pointers_keep_the_barrier() {
    // Each new node is reachable only through a reference stored with a
    // raw pointer into an older object. Without the write barrier, a
    // collection marking at the time could free it while it is in use.
    let src = "struct Node { value: int, next: ?&Node }
               pub fn raw_links(n: int): int {
                   let head: &mut Node = @alloc(Node { value: 0, next: null });
                   var t = 0;
                   for i in 1..n {
                       let node: &Node = @alloc(Node { value: i, next: null });
                       let slot = unsafe { &mut head.next as *raw ?&Node };
                       unsafe { *slot = node; }
                       let filler = @alloc(Node { value: -1, next: null });
                       t += head.next!.value;
                   }
                   t
               }";
    let n = 200_000;
    let expected: i64 = (1..n).sum();
    assert_eq!(call_on_vm(src, "raw_links", &[n]), expected);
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

// rule: 12.1.7, 12.1.11, 12.8.3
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
fn values_out_of_registers_are_built_in_registers() {
    // 130 live integers leave no registers for the list, so it is kept on
    // the shadow stack; its buffer, a register value, is computed into
    // registers and then stored. Found by the fuzzer.
    let count = 130;
    let lets: String = (0..count)
        .map(|i| format!("let a{i}: int = @wrappingadd({i}, 0); "))
        .collect();
    let sum: Vec<String> = (0..count).map(|i| format!("a{i}")).collect();
    let src = format!(
        "pub fn crowded(): int {{ {lets} var xs: List(int) = List::new(); xs.push(1); {} + xs.len() }}",
        sum.join(" + ")
    );
    assert_eq!(call(&src, "crowded", &[]), ((count * (count - 1)) / 2) + 1);
}

#[test]
fn impls_are_chosen_by_nested_arguments_and_values() {
    // Impls of one trait for one type that differ only inside an argument,
    // or in a value, are separate (spec 6.2.4), and each call reaches its
    // own: through a bound, and through a qualified path.
    let src = "trait X(M: int) { fn name(s: &Self): int; }
               trait Into(T: type) { fn tag(s: &Self): int; }
               struct S { v: int }
               impl X(5) for S { fn name(s: &Self): int { s.v + 5 } }
               impl X(6) for S { fn name(s: &Self): int { s.v + 6 } }
               impl Into([f32; 3]) for S { fn tag(s: &Self): int { 1 } }
               impl Into([i32; 3]) for S { fn tag(s: &Self): int { 2 } }
               fn five<U: type(X(5))>(u: &U): int { u.name() }
               pub fn run(v: int): int {
                   let s = S { v: v };
                   (five(&s) * 10000) + ((S as X(6))::name(&s) * 100)
                       + ((S as Into([f32; 3]))::tag(&s) * 10) + (S as Into([i32; 3]))::tag(&s)
               }";
    assert_eq!(call(src, "run", &[1]), 60712);
}

#[test]
fn deeply_nested_types_compile() {
    // A type and an expression nest as deep as they are written; every
    // walk over one grows the stack as it goes.
    let depth = 3000;
    let ty = format!("{}int{}", "[".repeat(depth), "; 1]".repeat(depth));
    let value = format!("{}7{}", "[".repeat(depth), "]".repeat(depth));
    // Each `?` adds a word, so a shallower optional keeps the values well
    // inside the stack.
    let optional = "?".repeat(depth / 4);
    let src = format!(
        "fn id<T>(x: T): T {{ x }}
         pub fn run(v: int): int {{ let x: {ty} = {value}; @sizeof(@typeof(x)) + v }}
         pub fn run_optional(v: int): int {{ let x: {optional}int = null; let y = id(x); v }}"
    );
    assert_eq!(call(&src, "run", &[1]), 9);
    assert_eq!(call(&src, "run_optional", &[1]), 1);
}

#[test]
fn branches_on_array_elements_held_in_registers() {
    // The array is indexed only by a branch's condition and a match's
    // value, which are terminators, and still moves to the stack.
    let src = "fn pick(i: int): int {
                   let a: [int; 3] = [i, 2, 3];
                   let b: [bool; 2] = [true, i == 1];
                   let r = match a[i] { 1 => 10, 2 => 20, _ => 30 };
                   if b[i] { r + 1 } else { r }
               }
               pub fn run(v: int): int { (pick(v) * 100) + pick(0) }";
    assert_eq!(call(src, "run", &[1]), 2131);
}

#[test]
fn references_wider_than_registers_are_taken_in_memory() {
    // `&*o` makes a reference of nine words, which goes to memory.
    let mut src = String::from("struct S { v: int }\n");
    for k in 1..=8 {
        src += &format!(
            "trait T{k} {{ fn m{k}(s: &Self): int; }} impl T{k} for S {{ fn m{k}(s: &Self): int {{ s.v + {k} }} }}\n"
        );
    }
    src += "fn again(o: &any(T1, T2, T3, T4, T5, T6, T7, T8)): &any(T1, T2, T3, T4, T5, T6, T7, T8) { &*o }
            fn wide(o: &any(T1, T2, T3, T4, T5, T6, T7, T8)): int { var i = 0; while i < 2 { i += 1; } again(o).m8() }
            pub fn run(v: int): int { let s = S { v: v }; wide(&s) }";
    assert_eq!(call(&src, "run", &[10]), 18);
}

#[test]
fn closures_with_many_words_become_function_values() {
    // The thunk moves 139 arguments up by one in place, so it needs no
    // more registers than the closure's own window.
    let n = 140;
    let params = (0..n).map(|i| format!("p{i}: int")).collect::<Vec<_>>().join(", ");
    let types = vec!["int"; n].join(", ");
    let args = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let src = format!(
        "fn apply(f: fn({types}): int): int {{ f({args}) }}
         pub fn run(v: int): int {{ apply(|{params}| (p1 * 1000) + p{last}) + v }}",
        last = n - 1
    );
    assert_eq!(call_on_vm(&src, "run", &[1]), 1140);
}

#[test]
fn raw_pointers_to_unsized_values_compare_every_word() {
    let src = r#"pub fn run(v: int): int {
                     let s: &str = "abcdef";
                     unsafe {
                         let p = s as *raw str;
                         let q = &s[0..3] as *raw str;
                         let r = s as *raw str;
                         var n = v;
                         if p == r { n += 1; }
                         if p != q { n += 10; }
                         if [p, q] == [r, q] { n += 100; }
                         if [p, q] != [q, q] { n += 1000; }
                         n
                     }
                 }"#;
    assert_eq!(call_on_vm(src, "run", &[0]), 1111);
}
