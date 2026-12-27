//! Programs that use a library and check what it gives, in `cases/`. Each runs
//! while it is compiled, for a constant, and again when it is built.

use crate::{c::tests::is_right, db::Db, library, source::MemoryFileSystem};

// rule: 11.5.1, 11.5.8, 14.5.1
#[test]
fn the_libraries_have_no_errors() {
    let mut db = Db::new(Box::new(MemoryFileSystem::new()), library::CORE);
    let std = db.add_given("std", library::STD).expect("a new name");
    for package in [Db::CORE, std] {
        let found = db.diagnostics(package);
        let shown: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
        assert_eq!(shown, [""; 0]);
    }
}

// rule: 6.4.2, 6.5.2, 6.5.6, 6.5.7, 6.5.11, 7.7.3, 7.7.17, 10.20.3, 10.20.7, 10.24.5, 11.4.1, 11.7.1, 11.8.1,
// 13.2.4
#[test]
fn core_does_what_it_says() {
    is_right(include_str!("cases/core.hxl"));
}

// rule: 11.3.1, 11.3.5, 11.3.13, 11.3.15, 11.3.18, 11.3.21, 11.3.24, 11.3.25, 11.3.26
#[test]
fn formatted_text() {
    is_right(include_str!("cases/fmt.hxl"));
}

// rule: 5.6.3, 5.6.4, 5.6.5, 7.5.2, 7.5.4, 7.5.6, 7.5.7, 7.7.9, 7.7.11, 7.7.12, 7.7.20, 7.7.25, 7.7.32, 7.8.1, 7.8.2,
// 7.8.3, 7.8.5, 7.8.6, 7.8.7, 7.8.8, 7.8.18, 7.8.19, 8.7.6, 9.12.16
#[test]
fn copies_and_descriptions() {
    is_right(include_str!("cases/reflect.hxl"));
}

// rule: 5.6.6, 7.8.9, 7.8.10, 7.8.11, 7.8.12, 7.8.13
#[test]
fn items_that_are_listed() {
    is_right(include_str!("cases/decls.hxl"));
}

// rule: 5.5.3, 7.5.9, 7.8.14
#[test]
fn types_that_code_makes() {
    is_right(include_str!("cases/types.hxl"));
}

// rule: 4.6.8, 4.6.9, 4.6.10, 4.6.12, 7.8.11, 7.8.12, 7.8.16
#[test]
fn attributes_that_code_reads() {
    is_right(include_str!("cases/attributes.hxl"));
}

// rule: 5.5.1, 5.5.3, 9.9.6
#[test]
fn a_field_of_a_computed_type() {
    is_right(include_str!("cases/inline_list.hxl"));
}

// rule: 9.9.1, 9.9.3, 9.9.6
#[test]
fn literals_with_no_type_before_them() {
    is_right(include_str!("cases/literals.hxl"));
}

// rule: 7.5.8
#[test]
fn comptime_blocks() {
    is_right(include_str!("cases/blocks.hxl"));
}

// rule: 5.8.3, 7.4.4, 8.3.3, 8.4.1
#[test]
fn objects_and_packed_structs() {
    is_right(include_str!("cases/parts.hxl"));
}

// rule: 9.11.8, 10.7.1, 10.14.1, 10.14.2, 10.14.3
#[test]
fn what_closures_capture() {
    is_right(include_str!("cases/closures.hxl"));
}

// rule: 9.12.10, 9.12.18
#[test]
fn patterns_with_alternatives() {
    is_right(include_str!("cases/alternatives.hxl"));
}

// rule: 7.2.5, 9.7.9, 9.8.5, 9.9.4, 9.9.6
#[test]
fn tuples_that_are_taken_apart() {
    is_right(include_str!("cases/tuples.hxl"));
}

// rule: 7.2.5, 7.6.4, 7.6.5
#[test]
fn arguments_that_are_known() {
    is_right(include_str!("cases/arguments.hxl"));
}

// rule: 6.7.1, 6.7.2, 6.7.3, 11.10.2, 11.10.3, 11.10.4, 11.10.5, 11.10.6
#[test]
fn impls_by_the_fields() {
    is_right(include_str!("cases/fields.hxl"));
}

// rule: 5.4.5, 5.5.2, 5.5.3, 7.6.9, 7.6.11, 10.15.11, 10.17.15
#[test]
fn types_and_values_that_functions_give() {
    is_right(include_str!("cases/calls.hxl"));
}

// rule: 9.11.10, 10.2.6, 10.2.8, 10.2.9, 10.3.1
#[test]
fn when_values_are_dropped() {
    is_right(include_str!("cases/drops.hxl"));
}

/// Each `unsafe` function and trait of a library says what it asks for, under
/// `# Safety`, and a comment that starts with `SAFETY:` is above each use of
/// `unsafe` (spec 10.21.4). What implements a trait has the trait's words.
#[test]
fn what_is_unsafe_says_why() {
    let mut wrong = Vec::new();
    for &(path, text) in library::CORE.iter().chain(library::STD) {
        let lines: Vec<&str> = text.lines().collect();
        let mut in_impl = false;
        for (index, line) in lines.iter().enumerate() {
            let code = line.split("//").next().unwrap_or_default();
            if !line.is_empty() && !line.starts_with(' ') {
                in_impl = code.contains("impl") && code.contains(" for ");
            }
            // The comments above it, over its attributes
            let mut above = lines[..index]
                .iter()
                .rev()
                .map(|line| line.trim_start())
                .skip_while(|line| line.starts_with("#["))
                .take_while(|line| line.starts_with("//"));
            let declares = (code.contains("unsafe fn") && !in_impl) || code.contains("unsafe trait");
            let uses = ["unsafe {", "unsafe impl", "#[unsafe("]
                .iter()
                .any(|what| code.contains(what));
            let is_said = match (declares, uses) {
                (true, _) => above.any(|line| line == "/// # Safety"),
                (_, true) => above.any(|line| line.starts_with("// SAFETY:")),
                _ => true,
            };
            if !is_said || (declares && uses) {
                wrong.push(format!("{path}:{}: {}", index + 1, line.trim()));
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// The text of each float is what Rust gives, which finds it in another way.
// rule: 11.3.15, 11.3.11
#[test]
fn floats_as_rust_shows_them() {
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    let mut lines = String::new();
    for index in 0..150 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        // Any bits at all, a number next to 0, and an ordinary one
        let x = match index % 3 {
            0 => f64::from_bits(seed),
            1 => f64::from_bits((seed >> 12) >> (seed % 52)),
            _ => ((seed % 2_000_000) as f64) / 1000.0,
        };
        let y = f32::from_bits(seed as u32);
        lines.push_str(&format!(
            "    same(@fmt(\"{{f64::from_bits({}):e}}\"), \"{x:e}\");\n",
            x.to_bits()
        ));
        lines.push_str(&format!(
            "    same(@fmt(\"{{f64::from_bits({}):.3}}\"), \"{x:.3}\");\n",
            x.to_bits()
        ));
        lines.push_str(&format!(
            "    same(@fmt(\"{{f32::from_bits({}):.2e}}\"), \"{y:.2e}\");\n",
            y.to_bits()
        ));
    }
    let shown = include_str!("cases/fmt.hxl")
        .split("struct Meters")
        .next()
        .expect("what shows a value");
    is_right(&format!("{shown}\npub fn main(): i32 {{\n{lines}    0\n}}\n"));
}

// rule: 6.5.12, 10.19.1, 10.24.1, 10.24.5, 11.3.16
#[test]
fn what_core_refuses() {
    let of = |text: &str| {
        let with = "use core::{atomic::Atomic, cell::UnsafeCell, marker::{NotSend, NotSync}};
            fn send<T: type(Send)>(x: T) {} fn sync<T: type(Sync)>(x: T) {}
            struct Two { a: u64, b: u64 } impl Copy for Two {}";
        let mut p = crate::bodies::tests::file(&format!("{with}\n{text}"));
        let found = p.db.diagnostics(p.app);
        found.iter().map(|error| error.kind.to_string()).collect::<Vec<_>>()
    };
    for (text, error) in [
        ("fn f() { sync(NotSend::new()); send(NotSync::new()); }", ""),
        (
            "fn f() { send(NotSend::new()); }",
            "`NotSend` does not implement `Send`",
        ),
        (
            "fn f() { sync(NotSync::new()); }",
            "`NotSync` does not implement `Sync`",
        ),
        (
            "fn f() { sync(UnsafeCell::new({})); }",
            "`UnsafeCell(void)` does not implement `Sync`",
        ),
        ("fn f(x: Two) { Atomic::new(x); }", "`Two` does not implement `Word`"),
        ("fn f() { Atomic::new(1.0); }", "`f64` does not implement `Word`"),
        ("fn f() { Atomic::new(1 as u7); }", "`u7` does not implement `Word`"),
        (
            "fn f(x: &Atomic(u32)) { x.load(.relaxed); x.load(.acquire); x.load(.release); }",
            "`LoadOrder` has no variant `release`",
        ),
        (
            "fn f(x: &Atomic(u32)) { x.store(1, .release); x.store(1, .acquire); }",
            "`StoreOrder` has no variant `acquire`",
        ),
        ("fn f(x: *str) { Atomic::new(x); }", "`*str` does not implement `Word`"),
        ("use core::atomic::Word;", "`Word` is private"),
        ("impl Int for Two {}", "only the compiler implements `Int`"),
        (
            "fn f(): *own i32 { mut x := 1; core::ptr::from_raw(&mut x) }",
            "a call of an `unsafe` function needs an `unsafe` block",
        ),
    ] {
        let wanted: &[&str] = if error.is_empty() { &[] } else { &[error] };
        assert_eq!(of(text), wanted, "{text}");
    }
}

/// A program for `std`, and what it writes
// rule: 14.5.4, 14.6.2, 10.20.4
#[test]
fn std_begins_and_ends_a_program() {
    use crate::c::tests::run;
    let hello = "use std::print;
        struct Loud {}
        impl Drop for Loud { fn drop(x: &mut Self) { print(\"dropped\\n\"); } }
        pub fn main(): void!i32 {
            x := @alloc(Loud {});
            print(@fmt(\"{1 + 1} and {1.5}\\n\"));
            .{ err: 3 }
        }";
    if let Some(ran) = run(hello, "") {
        assert_eq!(
            (ran.out.as_str(), ran.err.as_str(), ran.status),
            ("2 and 1.5\ndropped\n", "error: 3\n", Some(1))
        );
    }
    // More than a stream holds at once, and blocks with a large alignment
    let more = "use std::print;
        #[repr(align(256))] struct Wide { x: u8 }
        fn long(): [u8; 2000] { [97 ** 2000] }
        pub fn main(): i32 {
            all := [@alloc(Wide { x: 1 }), @alloc(Wide { x: 2 }), @alloc(Wide { x: 3 })];
            for x in all.iter() { if (@raw(**x) as usize) % 256 != 0 { return 1; } }
            text := long();
            print(str::from_utf8(&text) catch @panic(\"no value\"));
            print(\"b\");
            for i in 0..600 { print(@fmt(\"{i % 10}\")); }
            0
        }";
    if let Some(ran) = run(more, "") {
        assert_eq!((ran.status, ran.out.len()), (Some(0), 2601), "{}", ran.err);
    }
}
