//! Tests of what is wrong with macros and their calls, and of what `hexc expand` prints. What
//! macros can do is in `library/cases/macros.hxl`, which runs.

use crate::bodies::tests::file;

/// Macros that the calls in the tests are of
const LIB: &str = r#"
use core::macros::{Reader, fail};
mod lib {
    use core::macros::fail;
    pub fn lost(): Tokens { quote { count + 1 } }
    pub fn text_too(x: Tokens): Tokens { quote { $x + "a" } }
    pub fn two(): Tokens { quote { 1 2 } }
    pub fn nothing(): Tokens { Tokens::new() }
    pub fn says(): Tokens { fail("no way") }
    pub fn numbered(s: Source): Tokens {
        mut r := s.reader();
        while not r.is_done() { if r.next() is Token { r.fail("expected a number"); } }
        Tokens::new()
    }
    pub fn above(d: Item): Tokens { Tokens::new() }
}
use lib::{above, lost, nothing, says, text_too, two};
fn plain(x: i32): i32 { x }
"#;

/// Checks what is said of each text beside `LIB`.
fn wrong(cases: &[(&str, &[&str])]) {
    let lib = LIB.replace(
        "if r.next() is Token { r.fail(\"expected a number\"); }",
        "r.fail(\"expected a number\");",
    );
    let mut others = Vec::new();
    for &(text, errors) in cases {
        let mut p = file(&format!("{lib}{text}"));
        let found = p.errors(p.app);
        if found != errors {
            others.push(format!("{text}\n  {}", found.join("\n  ")));
        }
    }
    assert!(others.is_empty(), "\n{}", others.join("\n"));
}

#[test]
fn calls_that_do_not_fit() {
    wrong(&[
        (
            "const A: i32 = @plain(1);",
            &["`plain` is a plain function, which is called without `@` (@plain)"],
        ),
        ("const A: i32 = @none();", &["cannot find the macro `none` (@none)"]),
        (
            "const A: i32 = @text_too();",
            &["`@text_too` takes 1 argument in parentheses, and 0 are given (@text_too())"],
        ),
        (
            "const A: i32 = @text_too(1) { x };",
            &["`@text_too` takes nothing in braces (@text_too(1) { x })"],
        ),
        (
            "@lib::numbered();",
            &[
                "`@lib::numbered` takes what is in braces after it, as in `@lib::numbered(...) { ... }` (@lib::numbered())",
            ],
        ),
        (
            "@above();",
            &["`@above` takes a declaration, so it stands above one, without a `;` (@above())"],
        ),
        (
            "@lost() struct A {}",
            &["`@lost` takes no declaration, so it ends with a `;` (@lost())"],
        ),
        (
            "const A: i32 = @nothing();",
            &["`@nothing` gives nothing, and something has to be here (@nothing())"],
        ),
        (
            "fn f(x: i32) { @fmt(x); }",
            &["this argument is a `Text`, which is written as a string literal (x)"],
        ),
        (
            "fn maybe(a: Tokens, b: ?Tokens): Tokens { a } const A: i32 = @maybe(); const B: i32 = @maybe(1, 2, 3);",
            &[
                "`@maybe` takes 1 or 2 arguments in parentheses, and 0 are given (@maybe())",
                "`@maybe` takes 1 or 2 arguments in parentheses, and 3 are given (@maybe(1, 2, 3))",
            ],
        ),
        (
            "fn any(a: ?Tokens, b: ?Text, c: ?Text): Tokens { Tokens::new() } @any(1, \"\", \"\", 2);",
            &["`@any` takes 0 to 3 arguments in parentheses, and 4 are given (@any(1, \"\", \"\", 2))"],
        ),
        (
            "fn first(a: ?Tokens, b: Tokens): Tokens { b } const A: i32 = @first(1, 2);",
            &["`first` takes an argument that a call may leave out, and after it one that it may not (@first(1, 2))"],
        ),
        (
            "fn f(x: i32) { @assert(x > 0, x); }",
            &["this argument is a `Text`, which is written as a string literal (x)"],
        ),
        (
            "fn both(a: Source, b: Source): Tokens { a.tokens } @both {};",
            &["`both` takes a `Source` twice, and a call has only one (@both {})"],
        ),
    ]);
}

#[test]
fn what_macros_say() {
    wrong(&[
        ("const A: i32 = @says();", &["no way (@says())"]),
        ("@lib::numbered { a };", &["expected a number (a)"]),
        (
            "fn f() { @assert(3); }",
            &["expected `bool`, and this is `<integer>` (3)"],
        ),
        (
            "struct S {} fn f() { @assert_eq(S {}, S {}); }",
            &[
                "`S` does not implement `Eq` (@assert_eq(S {}, S {}))",
                "`S` does not implement `Debug` (@assert_eq(S {}, S {}))",
            ],
        ),
        (
            "comptime { @assert(sizeof(i32) == 4); @assert(sizeof(i32) == 8); @assert_eq(1 + 1, 3); }",
            &["panic: assertion failed: sizeof(i32) == 8 (@assert(sizeof(i32) == 8))"],
        ),
        (
            "const A: i32 = { @assert_eq(1 + 1, 3); 4 };",
            &["panic: assertion failed: 1 + 1 == 3, with 2 and 3 (@assert_eq(1 + 1, 3))"],
        ),
        (
            r#"fn f() { @panic("{"); }"#,
            &["this `{` is never closed; `{{` stands for a `{` ({)"],
        ),
        (
            r#"fn f(): i32 { @panic("{x y}") }"#,
            &["expected the end of the expression (y)"],
        ),
        (
            "fn f(): Tokens { quote { @f() } } const A: i32 = @f();",
            &[
                "`@f` is called again and again in what macros give (@f())",
                "it is in the code that `@f` gives, which is written here (@f())",
            ],
        ),
        (
            "fn f(): Tokens { @panic(\"it stops\") } const A: i32 = @f();",
            &[
                "panic: it stops, while computing `@f` (@panic(\"it stops\"))",
                "this is the call (@f())",
            ],
        ),
    ]);
}

/// What the caller wrote is where it is written, and the rest is at the call.
#[test]
fn where_errors_are() {
    wrong(&[
        (
            "fn f() { count := 1; a := @lost(); }",
            &[
                "cannot find `count` in this scope (@lost())",
                "it is in the code that `@lost` gives, which is written here (count)",
            ],
        ),
        (
            "fn f(): i32 { @text_too(1) }",
            &[
                "there is no `+` for `i32` and `&str` (@text_too(1))",
                "it is in the code that `@text_too` gives, which is written here (+ \"a\")",
            ],
        ),
        ("fn f(x: i32): i32 { @text_too(x.y) }", &["`i32` has no field `y` (y)"]),
        (
            r#"fn f() { @panic("{missing}"); }"#,
            &["cannot find `missing` in this scope (missing)"],
        ),
        (
            "fn f() { a := @two(); }",
            &[
                "expected the end of what the macro gives, found integer literal (@two())",
                "it is in the code that `@two` gives, which is written here (2)",
            ],
        ),
    ]);
}

/// The code of a macro uses what is written in its package, and nothing that macros made.
#[test]
fn what_macro_code_can_use() {
    let made = "fn made(): Tokens { quote { struct Late {} fn late(): i32 { 1 } } } @made();";
    wrong(&[
        (
            &format!("{made} fn m(): Tokens {{ x := late(); quote {{ $x }} }} const A: i32 = @m();"),
            &[
                "`late` is made by a macro, and the code of a macro of the same package can only use what is written (late)",
            ],
        ),
        (
            "@derive([eq, copy]) struct Tag { n: i32 }
             fn m(): Tokens { x := (Tag { n: 1 }) == (Tag { n: 1 }); quote { $x } } const A: bool = @m();",
            &["there is no `==` for `Tag` and `Tag` ((Tag { n: 1 }) == (Tag { n: 1 }))"],
        ),
        // A name that means something else once the macros ran
        (
            "mod inner {
                 fn m(): Tokens { x := larger(1, 2); quote { $x } }
                 fn n(): Tokens { quote { fn $(core::macros::Name::new(\"larger\"))(a: i32, b: i32): i32 { a } } }
                 use core::larger as other;
                 @n();
                 const A: i32 = @m();
             }",
            &["the code of a macro used another `larger` before this one was made (@n)"],
        ),
    ]);
}

/// Each declaration as `hexc expand --only` prints it
#[test]
fn expanded() {
    let mut p = file(
        "fn twice(x: Tokens): Tokens { quote { { tmp := $x; tmp * 2 } } }
fn no(): Tokens { core::macros::fail(\"no\") }
mod game {
    /// The place
    @derive([eq, copy])
    pub struct At { x: i32, y: i32 }
    fn f(tmp: i32): i32 {
        total := super::sum(@super::twice(tmp + 1), 1);
        @super::twice(total) + tmp
    }
}
fn sum(a: i32, b: i32): i32 { @no() + a }
@no();
fn last(): i32 { @plus(1 + 2) }
fn plus(x: Tokens): Tokens { quote { $x * 3 } }",
    );
    let mut only = |path: &str| p.db.expanded_item(p.app, path);
    assert_eq!(
        only("game::At").as_deref(),
        Some(
            "/// The place
    pub struct At { x: i32, y: i32 }
    impl Eq for At {
        fn eq(a: &Self, b: &Self): bool {
            if a.x != b.x { return false; }
            if a.y != b.y { return false; }
            true
        }
    }
    impl Copy for At {}"
        )
    );
    assert_eq!(
        only("app::game::f").as_deref(),
        Some(
            "fn f(tmp: i32): i32 {
        total := super::sum({ tmp_1 := tmp + 1; tmp_1 * 2 }, 1);
        { tmp_2 := total; tmp_2 * 2 } + tmp
    }"
        )
    );
    assert_eq!(
        only("sum").as_deref(),
        Some("fn sum(a: i32, b: i32): i32 { @no() + a }")
    );
    assert_eq!(only("last").as_deref(), Some("fn last(): i32 { (1 + 2) * 3 }"));
    assert_eq!(only("game::nothing"), None);
}
