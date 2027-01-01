//! Programs that use a library and check what it gives, in `cases/`. Each runs
//! while it is compiled, for a constant, and again when it is built.

use std::{
    fs,
    path::{Path, PathBuf},
};

use crate::{
    bodies::tests::{file, file_for},
    c::tests::{is_right, run_with},
    db::Db,
    diagnostics::Severity,
    library,
    resolve::PackageId,
    source::MemoryFileSystem,
    target::{Arch, Os, Target},
};

/// The files of the library `name`, as path and text.
fn files_of(name: &str) -> Vec<(String, String)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let mut waiting: Vec<PathBuf> = vec![PathBuf::from(format!("{name}.hxl")), PathBuf::from(name)];
    let mut found = Vec::new();
    while let Some(path) = waiting.pop() {
        let whole = folder.join(&path);
        if let Ok(entries) = fs::read_dir(&whole) {
            let entries = entries.map(|entry| entry.expect("it can be read").file_name());
            waiting.extend(entries.map(|name| path.join(name)));
        } else if path.extension().is_some_and(|extension| extension == "hxl") {
            let text = fs::read_to_string(&whole).expect("a file of a library can be read");
            found.push((path.to_str().expect("a plain name").replace('\\', "/"), text));
        }
    }
    found
}

/// Adds the libraries `base` and `std`, which depends on it.
pub(crate) fn add_libraries(db: &mut Db) -> [PackageId; 2] {
    let [base, std] = ["base", "std"].map(|name| add_library(db, name));
    db.add_dependency(std, base).expect("no cycle");
    [base, std]
}

pub(crate) fn add_library(db: &mut Db, name: &str) -> PackageId {
    let files = files_of(name);
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();
    db.add_given(name, &files).expect("a new name")
}

/// The errors of a package that depends on `base`
fn with_base(text: &str) -> Vec<String> {
    let mut p = file(text);
    let [base, _] = add_libraries(&mut p.db);
    p.db.add_dependency(p.app, base).expect("no cycle");
    p.errors(p.app)
}

// rule: 11.5.1, 11.5.8, 14.5.1
#[test]
fn the_libraries_have_no_errors() {
    let mut db = Db::new(Box::new(MemoryFileSystem::new()), library::CORE, Target::HOST);
    let [base, std] = add_libraries(&mut db);
    let math = add_library(&mut db, "math");
    for package in [Db::CORE, base, std, math] {
        let found = db.diagnostics(package);
        let shown: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
        assert_eq!(shown, [""; 0]);
    }
}

// rule: 6.4.2, 6.5.2, 6.5.6, 6.5.7, 6.5.11, 7.7.3, 7.7.17, 10.20.3, 10.20.7, 10.24.5, 11.4.1, 11.4.9, 11.4.10, 11.7.1, 11.8.1,
// 11.8.14, 11.8.15, 13.2.4
#[test]
fn core_does_what_it_says() {
    is_right(include_str!("cases/core.hxl"));
}

// rule: 11.3.1, 11.3.5, 11.3.13, 11.3.15, 11.3.18, 11.3.21, 11.3.24, 11.3.25, 11.3.26, 11.3.29
#[test]
fn formatted_text() {
    is_right(include_str!("cases/fmt.hxl"));
}

// rule: 11.8.21, 11.17.1, 11.17.2, 11.17.3, 11.17.4, 11.17.5, 11.17.6, 11.17.7, 11.17.8, 11.17.9, 11.17.10, 11.17.11,
// 11.17.12, 11.17.13, 11.17.14, 11.17.15, 11.17.16, 11.17.17
#[test]
fn math() {
    is_right(include_str!("cases/math.hxl"));
}

#[test]
fn macros() {
    is_right(include_str!("cases/macros.hxl"));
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

// rule: 10.18.7, 10.20.5, 10.20.6, 11.1.1, 11.1.2, 11.1.3, 11.1.4, 11.1.5, 11.1.6, 11.1.7, 11.1.8, 11.1.9, 11.1.10,
// 11.1.11, 11.1.12, 11.1.13, 11.1.14, 11.1.15, 11.1.16, 11.1.17, 11.1.18, 11.1.19, 11.1.20, 11.1.21, 11.1.23, 11.1.25,
// 11.1.26, 11.1.27, 11.1.28, 11.1.29, 11.1.30, 11.7.4, 11.7.11
#[test]
fn lists() {
    is_right(include_str!("cases/list.hxl"));
}

// rule: 11.11.1, 11.11.2, 11.11.3, 11.11.4, 11.11.5, 11.11.6, 11.11.7
#[test]
fn slices() {
    is_right(include_str!("cases/slice.hxl"));
}

// rule: 11.2.1, 11.2.2, 11.2.3, 11.2.6, 11.2.7, 11.2.8, 11.2.14, 11.2.17, 11.2.18, 11.2.19, 11.2.20, 11.3.28, 11.7.8
#[test]
fn strings() {
    is_right(include_str!("cases/string.hxl"));
}

// rule: 11.14.1, 11.14.2, 11.14.3, 11.14.4, 11.14.5, 11.14.6, 11.14.7, 11.14.8, 11.14.9, 11.14.10
#[test]
fn text() {
    is_right(include_str!("cases/text.hxl"));
}

// rule: 11.2.10
#[test]
fn what_is_text() {
    is_right(include_str!("cases/utf8.hxl"));
}

// rule: 11.2.13, 11.2.14, 11.2.15, 11.14.6
#[test]
fn what_text_refuses() {
    let refused = |text: &str, part: &str| {
        let found = with_base(&format!(
            "use base::{{List, String, string::replace, text::Str}};\n{text}"
        ));
        assert!((found.len() == 1) && found[0].contains(part), "{text}: {found:?}");
    };
    refused(
        "fn f(): ?&'static str { s := String::from(\"a\"); s.lines().next() }",
        "`s` does not live long enough",
    );
    refused(
        "fn f(mut s: String) { x := s.trim(); s.push('a'); _ := x.len(); }",
        "is still used",
    );
    refused(
        "fn f(mut s: String) { for word in s.words() { s.push_str(word); } }",
        "is still used",
    );
    refused(
        "fn f(s: &str): Split { by := String::from(\",\"); s.split(&by) } use base::text::Split;",
        "`by` does not live long enough",
    );
    refused("fn f(s: &String): bool { *s == \"a\" }", "there is no `==`");
    refused("fn f(s: String) { s.bytes.clear(); }", "is private");
    refused("fn f(mut s: String) { b: &mut [u8] = s.as_bytes(); }", "expected");
    refused(
        "const S: &'static str = { mut s := String::from(\"é\"); s.truncate(1); s.freeze() };",
        "character",
    );
    refused("const N: usize = \"a\".split(\"\").count();", "text that is empty");
    refused("const S: String = replace(\"a\", \"\", \"b\");", "text that is empty");
}

/// What a list holds and where its memory is from decide what it can be used for.
// rule: 10.16.3, 10.20.5, 10.20.10, 10.24.1, 11.1.22
#[test]
fn what_lists_refuse() {
    let of = |text: &str| with_base(&format!("use base::{{List, ListIn}};\n{text}"));
    let right = "
        fn outlived() { mut refs := List::new(); score := 10; refs.push(&score); }
        fn shorter(list: List(&'static i32)) { x := 1; mut list: List(&i32) = list; list.push(&x); }
        fn send<T: type(Send, Sync)>(x: T) {}
        fn threads() { send(List::from([1])); send(List::from([1]).into_iter()); }
        const EMPTY: List(u32) = List::new();
    ";
    assert_eq!(of(right), [""; 0]);
    let refused = |text: &str, part: &str| {
        let found = of(text);
        assert!((found.len() == 1) && found[0].contains(part), "{text}: {found:?}");
    };
    refused(
        "fn f(mut a: List(i32)) { for x in a.iter() { a.push(*x); } }",
        "is still used",
    );
    refused(
        "fn f(mut a: List(i32)): i32 { x := &a[0]; a.push(3); *x }",
        "is still used",
    );
    refused(
        "struct P('o) { r: &'o i32 } impl<'o> Drop for P('o) { fn drop(p: &mut Self) {} }
         fn f() { mut a := List::new(); x := 1; a.push(P { r: &x }); }",
        "`x` does not live long enough",
    );
    refused(
        "fn f(): &'static [i32] { a := Global {}; ListIn::new_in(&a).leak() }",
        "`a` does not live long enough",
    );
    refused(
        "fn f() { x := 1; List::from([&x]).leak(); }",
        "`x` does not live long enough",
    );
    refused(
        "fn send<T: type(Send)>(x: T) {} fn f(p: *i32) { send(List::from([p])); }",
        "does not implement `Send`",
    );
    refused("fn f(a: List(*own i32)): *own i32 { a[0] }", "cannot be moved out");
    refused(
        "static KEPT: List(u32) = List::from([1]);",
        "a heap block that ends when it is computed",
    );
}

// rule: 10.19.1, 10.19.2, 10.19.3, 10.19.8, 11.12.1, 11.12.2, 11.12.3, 11.12.4, 11.12.5, 11.12.6
#[test]
fn cells() {
    is_right(include_str!("cases/cell.hxl"));
}

// rule: 10.18.2, 10.19.2, 10.19.3, 10.19.7, 10.24.1
#[test]
fn what_cells_refuse() {
    let refused = |text: &str, part: &str| {
        let found = with_base(&format!("use base::{{Cell, OnceCell, RefCell}};\n{text}"));
        assert!((found.len() == 1) && found[0].contains(part), "{text}: {found:?}");
    };
    refused(
        "fn f(c: &RefCell(i32)): &i32 { &*c.borrow() }",
        "used after that value ends",
    );
    refused(
        "fn f() { c := RefCell::new(1); r := c.borrow(); discard(c); _ := *r; }",
        "is still used",
    );
    refused(
        "fn f(c: &Cell(*own i32)): *own i32 { c.get() }",
        "`*own i32` does not implement `Copy`",
    );
    refused(
        "fn f(mut c: OnceCell(i32)): i32 { x := c.get(); _ := c.get_mut(); if x! := x { *x } else { 0 } }",
        "is still used",
    );
    refused(
        "fn f(c: &Cell(&'static i32)) { x := 1; c.set(&x); }",
        "`x` does not live long enough",
    );
    refused(
        "fn share<T: type(Sync)>(x: &T) {} fn f(c: &RefCell(i32)) { share(c); }",
        "does not implement `Sync`",
    );
    refused("static KEPT: Cell(i32) = Cell::new(1);", "`Cell(i32)` is not `Sync`");
}

// rule: 7.5.8
#[test]
fn comptime_blocks() {
    is_right(include_str!("cases/blocks.hxl"));
}

// rule: 7.5.10
#[test]
fn comptime_names() {
    is_right(include_str!("cases/names.hxl"));
}

// rule: 7.5.9, 9.4.2
#[test]
fn computed_arguments() {
    is_right(include_str!("cases/computed.hxl"));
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
    let others = [files_of("base"), files_of("std")].concat();
    let others = others.iter().map(|(path, text)| (path.as_str(), text.as_str()));
    for (path, text) in library::CORE.iter().copied().chain(others) {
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

// rule: 11.8.16, 11.8.17, 11.8.18
#[test]
fn numbers_from_text() {
    is_right(include_str!("cases/parse.hxl"));
}

// rule: 11.8.18
#[test]
fn a_radix_that_there_is_not() {
    for radix in ["1", "37", "0"] {
        let text = format!("const N: ?i32 = i32::parse_radix(\"1\", {radix});");
        let mut p = file(&text);
        let found = p.db.diagnostics(p.app);
        let shown: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
        assert!(
            shown.iter().any(|error| error.contains("a radix is from 2 to 36")),
            "{shown:?}"
        );
    }
}

/// Rust reads each text as the same float.
// rule: 11.8.17
#[test]
fn floats_as_rust_reads_them() {
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = |below: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 11) % below
    };
    let mut lines = String::new();
    for index in 0..600 {
        let bits = (next(1 << 52) << 11) | next(1 << 11);
        let text = match index % 6 {
            0 => format!("{:e}", f64::from_bits(bits)),
            // Next to 0
            1 => format!("{:e}", f64::from_bits(bits >> (12 + next(50)))),
            2 => format!("{}.{:03}", next(10_000), next(1000)),
            3 => format!("{:e}", f32::from_bits(bits as u32)),
            // Halfway between two of the type `f32`, and beside that
            4 => {
                let low = f32::from_bits((bits as u32) & 0x7F7F_FFFE);
                let middle = (f64::from(low) + f64::from(f32::from_bits(low.to_bits() + 1))) / 2.0;
                format!("{middle:.200}{}", next(2))
            }
            _ => format!("{}{:019}.{:019}e{}", bits, bits, bits, next(700) as i64 - 370),
        };
        let (x, y) = (
            text.parse::<f64>().expect("a number"),
            text.parse::<f32>().expect("a number"),
        );
        if x.is_finite() {
            lines.push_str(&format!("    long(\"{text}\", f64::from_bits({}));\n", x.to_bits()));
        }
        if y.is_finite() {
            lines.push_str(&format!("    single(\"{text}\", f32::from_bits({}));\n", y.to_bits()));
        }
    }
    let checks = include_str!("cases/parse.hxl");
    let checks = checks.split("fn integers").next().expect("what checks a number");
    is_right(&format!("{checks}\npub fn main(): i32 {{\n{lines}    0\n}}\n"));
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

// rule: 10.24.5, 14.1.13, 14.5.5
#[test]
fn what_small_processors_refuse() {
    for arch in [Arch::Arm, Arch::Riscv32] {
        let of = |text: &str, library: Option<&str>| {
            let mut p = file_for(Target::new(arch, Os::Freestanding), text);
            if let Some(name) = library {
                let library = add_library(&mut p.db, name);
                p.db.add_dependency(p.app, library).expect("no cycle");
            }
            let mut found = p.db.diagnostics(p.app);
            found.retain(|own| own.severity() == Severity::Error);
            found.iter().map(|error| error.kind.to_string()).collect::<Vec<_>>()
        };
        for (text, error) in [
            (
                "static N: core::atomic::Atomic(u32) = core::atomic::Atomic::new(0);",
                "",
            ),
            (
                "static N: core::atomic::Atomic(u64) = core::atomic::Atomic::new(0);",
                "panic: an `Atomic` on this processor has 32 bits at most",
            ),
            (
                "#[target_feature(fp32)] fn f() {}",
                "`fp32` decides how floats are given to functions, so it is for a whole program, which `--cpu` says",
            ),
            (
                "const N: usize = 1 << 31; const P: usize = sizeof(*u8) + sizeof(&str);",
                "",
            ),
            (
                "const N: usize = 5_000_000_000;",
                "`5000000000` is not a value of `usize`",
            ),
        ] {
            let wanted: &[&str] = if error.is_empty() { &[] } else { &[error] };
            assert_eq!(of(text, None), wanted, "{text}");
        }
        assert_eq!(of("pub fn f(xs: base::List(u8)) {}", Some("base")), [""; 0]);
    }
}

#[test]
fn pattern_types() {
    is_right(include_str!("cases/patterns.hxl"));
}

// rule: 5.9.1, 5.9.2, 5.9.4, 5.9.5, 5.9.6, 5.9.7, 5.9.8, 5.9.9
// rule: 7.7.36, 11.9.1, 11.9.2, 11.9.5, 11.9.6, 11.9.3, 11.9.4, 11.9.8, 11.9.9, 11.9.11, 11.9.12, 11.9.14
#[test]
fn vectors_give_what_numbers_give() {
    is_right(include_str!("cases/vectors.hxl"));
}

// rule: 11.9.6, 11.9.14
#[test]
fn what_vectors_do_not_have() {
    for (body, error) in [
        ("v.shuffle([0, 4])", Some("an index is not that of a lane")),
        (
            "v.shuffle([0, 1, 2])",
            Some("a vector has a power of two of lanes, from 1 to 64, and not 3"),
        ),
        ("v.shuffle_with(v, [7, 8])", Some("an index is not that of a lane")),
        ("v.shuffle_with(v, [0, 7])", None),
        ("v.reduce(.bit_or)", Some("the bits of floats are not combined")),
        ("v.count_ones()", Some("`f32` does not implement `Int`")),
        ("(v as simd(i32, 4)).sqrt()", Some("`i32` does not implement `Float`")),
    ] {
        let found = with_base(&format!("fn f(v: simd(f32, 4)) {{ _ := {body}; }}"));
        let is_right = match error {
            Some(error) => found.first().is_some_and(|first| first.contains(error)),
            None => found.is_empty(),
        };
        assert!(is_right, "{body}: {found:?}");
    }
}

/// Runs a program with a folder of its own as the argument, in which `prepare` puts what it wants.
fn is_right_in_a_folder(name: &str, text: &str, input: &str, prepare: impl Fn(&Path)) {
    let folder = std::env::temp_dir().join(format!("hex_{name}_{}", std::process::id()));
    std::fs::create_dir_all(&folder).expect("a folder can be made");
    prepare(&folder);
    let ran = run_with(text, &[folder.to_str().expect("it is text")], input);
    let _ = std::fs::remove_dir_all(&folder);
    if let Some(ran) = ran {
        assert_eq!(ran.status, Some(0), "{}{}", ran.out, ran.err);
    }
}

// rule: 11.15.1, 11.15.2, 11.15.3, 11.15.4, 11.15.5, 11.15.6, 11.15.7, 11.15.8, 11.1.31
#[test]
fn std_has_files() {
    is_right_in_a_folder("files", include_str!("cases/files.hxl"), "", |_| {});
}

// rule: 11.15.10, 11.15.11, 11.15.12, 11.15.13, 11.15.14, 11.15.15
#[test]
fn std_has_folders_and_input() {
    is_right_in_a_folder("folders", include_str!("cases/folders.hxl"), "typed é\r\n\nend", |_| {});
}

/// Linux takes any bytes as a name.
// rule: 11.15.10
#[cfg(target_os = "linux")]
#[test]
fn a_name_that_is_no_text_is_listed() {
    use std::os::unix::ffi::OsStrExt;
    let text = r#"use std::{args, fs};
        pub fn main(): void!std::IoError {
            found := try fs::list(args()[1]);
            if (found.len() != 1) or (found[0].name.as_str() != "a\u{FFFD}é\u{FFFD}\u{FFFD}") { @panic("{found:?}"); }
        }"#;
    is_right_in_a_folder("names", text, "", |folder| {
        let name = std::ffi::OsStr::from_bytes(b"a\xFF\xC3\xA9\xE2\x82");
        std::fs::write(folder.join(name), "").expect("a file can be made");
    });
}

// rule: 11.15.9
#[test]
fn std_has_the_arguments() {
    let text = "use std::args;
        pub fn main(): i32 {
            if @raw(*args()) != @raw(*args()) { return 1; }
            for arg in args()[1..].iter() { std::print(@fmt(\"[{*arg}]\")); }
            args().len() as i32
        }";
    if let Some(ran) = run_with(text, &["a b", "", "é", "\"\\"], "") {
        assert_eq!(
            (ran.out.as_str(), ran.status),
            ("[a b][][é][\"\\]", Some(5)),
            "{}",
            ran.err
        );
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
            x := alloc(Loud {});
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
            all := [alloc(Wide { x: 1 }), alloc(Wide { x: 2 }), alloc(Wide { x: 3 })];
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
