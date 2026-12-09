//! The generated benchmark programs: sources too large to keep as files,
//! built the same way on every run, so every run measures the same code.
//!
//! - `functions`: thousands of small functions calling each other, for
//!   parsing, name resolution, and type checking.
//! - `generics`: many structs through generic functions and `List`, for
//!   monomorphization and code generation.

use std::fmt::Write;

/// How many functions `functions` declares.
const FUNCTIONS: usize = 3000;

/// How many structs `generics` declares.
const STRUCTS: usize = 150;

/// The next value of a fixed linear congruential generator, so the
/// programs are the same on every run and every machine.
fn next(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *seed >> 33
}

/// `FUNCTIONS` functions, each building a struct, looping through a
/// generic function, and calling an earlier function on one branch.
/// `main` calls the last and returns 0.
pub fn functions() -> String {
    let mut seed = 1;
    let mut out = String::new();
    out.push_str("struct P { a: int, b: int }\n");
    out.push_str("fn pick<T: type(Copy)>(c: bool, a: T, b: T): T { if c { a } else { b } }\n");
    for i in 0..FUNCTIONS {
        // The first function has no earlier one to call.
        let callee = match i {
            0 => "x".to_string(),
            _ => format!("f{}(x, y)", next(&mut seed) % (i as u64)),
        };
        writeln!(
            out,
            "fn f{i}(x: int, y: int): int {{ var p = P {{ a: x, b: y }}; var t = 0; \
             for k in 0..3 {{ t += pick(k > 1, p.a, p.b) * {}; }} \
             if t > {i} {{ t - {callee} }} else {{ t + y }} }}",
            i % 7,
        )
        .expect("writing to a string");
    }
    writeln!(out, "pub fn main(): int {{ f{}(1, 2) & 0 }}", FUNCTIONS - 1).expect("writing to a string");
    out
}

/// `STRUCTS` structs, each with an impl of a trait, put through two
/// generic functions and into a `List` of its own type. `main` returns
/// the sum of every result.
pub fn generics() -> String {
    let mut out = String::new();
    out.push_str("trait Area { fn area(s: &Self): int; }\n");
    out.push_str("fn twice<T: type(Area)>(x: &T): int { x.area() * 2 }\n");
    out.push_str(
        "fn collect<T: type(Area, Copy)>(x: T, n: int): int { \
         var v = List(T)::new(); for _ in 0..n { v.push(x); } \
         var sum = 0; for e in &v { sum += e.area(); } sum }\n",
    );
    for i in 0..STRUCTS {
        writeln!(
            out,
            "struct S{i} {{ a: int, b: int }}\n\
             impl Area for S{i} {{ fn area(s: &Self): int {{ (s.a * s.b) + {i} }} }}"
        )
        .expect("writing to a string");
    }
    out.push_str("pub fn main(): int {\n    var total = 0;\n");
    for i in 0..STRUCTS {
        writeln!(
            out,
            "    total += twice(&S{i} {{ a: {i}, b: 2 }}) + collect(S{i} {{ a: 1, b: {i} }}, 3);"
        )
        .expect("writing to a string");
    }
    out.push_str("    total\n}\n");
    out
}
