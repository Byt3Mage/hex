//! `@print`, `@println` and `@format`, end to end: each program's `main`
//! runs on the VM and in the compile-time interpreter, which must print the
//! same text. The two share only the front of the compiler and `core`'s
//! formatting code, so this checks the expansion, `core` and both ways of
//! running it.

use std::{cell::RefCell, rc::Rc};

use hex_runtime::library::Libraries;

use super::{
    evaluate,
    main::run_main,
    test_support::{database, package},
};
use crate::sema::test_support::errors;

/// The steps `main` may take at compile time.
const STEPS: u64 = 50_000_000;

/// What `pub fn main()` of `src` prints on the VM, which it must print at
/// compile time too.
pub(super) fn printed(src: &str) -> String {
    let program = package(&[("app", src)]);
    let buffer = Rc::new(RefCell::new(Vec::new()));
    let sink = buffer.clone();
    run_main(
        &program,
        "app",
        &Libraries::<()>::default(),
        &mut (),
        Box::new(move |bytes| sink.borrow_mut().extend_from_slice(bytes)),
    )
    .unwrap_or_else(|error| panic!("on the VM: {error}"));
    let on_vm = String::from_utf8(buffer.take()).expect("the output is UTF-8");

    let mut db = database(&[("app", src)]);
    let app = db.interner.intern("app");
    let package = db.package_by_name(app).expect("the package is added");
    let finished = evaluate::at_compile_time(&mut db, package, "main", STEPS)
        .unwrap_or_else(|stopped| panic!("at compile time: {}", stopped.message));
    let at_compile_time = String::from_utf8(finished.output).expect("the output is UTF-8");
    assert_eq!(on_vm, at_compile_time, "the VM and compile time print differently");
    on_vm
}

/// `printed` for a `main` whose body is `body`.
fn shown(body: &str) -> String {
    printed(&format!("pub fn main() {{ {body} }}"))
}

#[test]
fn text_and_pieces() {
    assert_eq!(shown(r#"@print("plain");"#), "plain");
    assert_eq!(shown(r#"@println("");"#), "\n");
    assert_eq!(shown(r#"let x = 2; @println("{x} + {x} = {x + x}");"#), "2 + 2 = 4\n");
    assert_eq!(shown(r#"@print("{{}} {{{1}}}");"#), "{} {1}");
    // Escapes in the text, including a `\u{...}` whose braces are not a piece.
    assert_eq!(shown(r#"@print("a\tb\u{41}\"");"#), "a\tbA\"");
    // Paths, calls, casts, blocks and struct literals inside a piece; `::`
    // does not start a spec.
    assert_eq!(
        printed(
            r#"enum C { Red } struct P { a: int }
               fn twice(x: int): int { x * 2 }
               pub fn main() { @print("{twice(3)} {(7 as u8) + 1} { {let y = 4; y} } {P { a: 5 }.a} {C::Red:?}"); }"#
        ),
        "6 8 4 5 C::Red"
    );
    // A character literal holding a brace.
    assert_eq!(shown(r#"@print("{'}'}{'{'}");"#), "}{");
    // Pieces run once each, left to right.
    assert_eq!(
        printed(
            r#"fn next(n: &mut int): int { *n += 1; *n }
               pub fn main() { var n = 0; @print("{next(&mut n)}{next(&mut n)}{n}"); }"#
        ),
        "122"
    );
}

#[test]
fn format_gives_a_string() {
    assert_eq!(
        shown(r#"let s = @format("{1}-{2}"); let t: String = @format("[{s}]"); @print("{t} {t.len()}");"#),
        "[1-2] 5"
    );
}

#[test]
fn integers() {
    assert_eq!(
        shown(r#"@print("{0} {-5} {7:+} {-7:+} {200 as u8}");"#),
        "0 -5 +7 -7 200"
    );
    assert_eq!(
        shown(r#"@print("{255:x} {255:X} {255:#x} {255:#X} {5:b} {5:#b} {8:o} {8:#o}");"#),
        "ff FF 0xff 0xFF 101 0b101 10 0o10"
    );
    // Negative numbers in a radix are two's complement at their width.
    assert_eq!(
        shown(r#"@print("{(-1 as i8):x} {(-2 as i16):x} {(-1 as i32):b} {-1:x}");"#),
        "ff fffe 11111111111111111111111111111111 ffffffffffffffff"
    );
    assert_eq!(
        shown(
            r#"let min = -9223372036854775807 - 1; let max: u64 = 18446744073709551615; @print("{min} {min:x} {max}");"#
        ),
        "-9223372036854775808 8000000000000000 18446744073709551615"
    );
}

#[test]
fn widths_fills_and_alignment() {
    // Numbers default to the right and everything else to the left.
    assert_eq!(shown(r#"@print("[{1:4}][{true:6}][{'c':3}]");"#), "[   1][true  ][c  ]");
    assert_eq!(
        shown(r#"@print("[{1:<4}][{1:^5}][{1:*>4}][{-1:^6}]");"#),
        "[1   ][  1  ][***1][  -1  ]"
    );
    assert_eq!(
        shown(r#"let s = "héllo"; @print("[{s:>7}][{s:-^9}][{s:3}]");"#),
        "[  héllo][--héllo--][héllo]"
    );
    // Zeros go after the sign and prefix.
    assert_eq!(
        shown(r#"@print("{-7:05} {255:#08x} {3:+04} {1.5:06.2}");"#),
        "-0007 0x0000ff +003 001.50"
    );
    // A fill may be any character, including one of more bytes.
    assert_eq!(shown(r#"@print("{7:★>3}");"#), "★★7");
}

#[test]
fn floats() {
    assert_eq!(
        shown(r#"@print("{1.5} {2.0} {-0.0} {0.1 + 0.2}");"#),
        "1.5 2 -0 0.30000000000000004"
    );
    assert_eq!(
        shown(r#"@print("{(0.1 as f32)} {(1.0 / 3.0) as f32}");"#),
        "0.1 0.33333334"
    );
    assert_eq!(
        shown(r#"@print("{2.0:.3} {-1.25:8.1}| {1234.5:e} {0.00012:.2e} {1.0:+}");"#),
        "2.000     -1.2| 1.2345e3 1.20e-4 +1"
    );
    // Text longer than the first buffer is made again in a larger one.
    assert_eq!(shown(r#"@print("{1e300}");"#), format!("1{}", "0".repeat(300)));
    assert_eq!(shown(r#"@print("{1.0:.70}");"#).len(), 72);
}

#[test]
fn values_with_format_of_their_own() {
    let src = r#"struct P { x: int }
        impl Format for P {
            fn fmt(p: &Self, out: &mut Formatter, spec: &FormatSpec) {
                out.write_str("P(");
                out.value(&p.x, *spec);
                out.write_char(')');
            }
        }
        pub fn main() {
            let p = P { x: 4 };
            @print("{p}|{p:>8}|{p:<7}|{&p}");
        }"#;
    // The spec reaches `fmt`, so `x` is padded inside too, and the whole is
    // padded again outside.
    assert_eq!(printed(src), "P(4)|P(       4)|P(4      )|P(4)");
    // `bool`, `char`, `str` and `String` show their text.
    assert_eq!(
        shown(r#"let s = String::from("text"); let r = &s; @print("{true} {'é'} {s} {r} {s.as_str()}");"#),
        "true é text text text"
    );
}

#[test]
fn debug_output() {
    let src = r#"struct P { x: int, pub y: bool }
        struct Empty {}
        struct Box(T: type) { v: T }
        union U { a: int, list: List(int), none }
        enum E { Red, Green }
        pub fn main() {
            let p = P { x: 1, y: true };
            let u: U = .{ a: 4 };
            let n: U = .{ none };
            let l: U = .{ list: List(int)::from([1]) };
            let o: ?int = 3;
            let none: ?int = null;
            let v = List(int)::from([1, 2]);
            let s = "a\t\"b\"\u{1}é";
            let anon: struct { a: int, b: int } = .{ a: 1, b: 2 };
            let ax: union { x: int, y } = .{ x: 2 };
            let ay: union { x: int, y } = .{ y };
            let f = |x: int| x;
            let quote = '\'';
            let rp = &p;
            let rrp = &rp;
            @println("{p:?} {Empty {}:?} {Box { v: 'c' }:?}");
            @println("{u:?} {n:?} {l:?} {E::Green:?} {ax:?} {ay:?}");
            @println("{o:?} {none:?} {v:?} {[1, 2]:?} {.{ 1, true }:?} {anon:?}");
            @println("{s:?} {quote:?} {rrp:?} {f:?}");
            @print("[{o:>4?}]");
        }"#;
    assert_eq!(
        printed(src),
        concat!(
            "P { x: 1, y: true } Empty {} Box(char) { v: 'c' }\n",
            "U { a: 4 } U { none } U { list: [1] } E::Green .{ x: 2 } .{ y }\n",
            "3 null [1, 2] [1, 2] .{ 1, true } .{ a: 1, b: 2 }\n",
            "\"a\\t\\\"b\\\"\\u{1}é\" '\\'' P { x: 1, y: true } <closure>\n",
            "[   3]",
        )
    );
}

#[test]
fn debug_output_ends_a_cycle() {
    let src = r#"struct Node { n: int, next: ?&mut Node }
        pub fn main() {
            var a = @alloc(Node { n: 1, next: null });
            a.next = a;
            @print("{a:?}");
        }"#;
    let text = printed(src);
    assert!(text.starts_with("Node { n: 1, next: Node { n: 1, next: "), "{text}");
    assert!(text.contains("next: ..."), "{text}");
}

#[test]
fn errors_point_inside_the_format_string() {
    assert_eq!(
        errors(r#"struct P {} fn f() { let p = P {}; @print("{p}"); }"#),
        ["`P` does not implement `Format`"]
    );
    assert_eq!(
        errors(r#"fn f() { let s = "text"; @print("{s:x}"); }"#),
        ["`&str` does not implement `Int`"]
    );
    assert_eq!(
        errors(r#"fn f() { @print("{1:e}"); }"#),
        ["`i64` does not implement `Float`"]
    );
    // A program cannot name the formatter the expansion uses.
    assert_eq!(
        errors(r#"fn f() { let fmt = 1; @print("{fmt}"); }"#),
        Vec::<String>::new()
    );
}

#[test]
fn types_with_debug_impls_show_themselves() {
    let src = r#"
        struct Secret { code: int }
        impl Debug for Secret {
            fn debug(s: &Self, out: &mut Formatter) { out.write_str("<hidden>"); }
        }
        pub fn main() {
            var m: Map(&str, List(int)) = Map::new();
            m.insert("a", List::from([1, 2]));
            let empty: Map(int, int) = Map::new();
            let s = Secret { code: 1 };
            let pair = .{ s, 3 };
            @print("{m:?} {empty:?} {pair:?} {s:*>10?}");
        }"#;
    assert_eq!(printed(src), r#"{"a": [1, 2]} {} .{ <hidden>, 3 } **<hidden>"#);
}
