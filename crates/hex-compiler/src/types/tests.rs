//! Tests of the types of declarations. A test names the rules it covers in a
//! `// rule: <id>` comment, after the language definition.

use std::path::Path;

use super::{
    layout::{Layout, NoLayout, Tag, Unused},
    ty::TyId,
};
use crate::{
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind},
    resolve::{PackageId, ResolveErrorKind},
    samples,
    source::MemoryFileSystem,
    target::{Arch, Os, Target},
};

/// Enough of `core` for the tests, with what the definition gives it.
const CORE: &str = r#"
pub trait Reflect {}
pub trait Sized {}
pub trait Copy is type(Sized) {}
pub trait Bits {}
pub trait Int {}
pub trait Float {}
pub trait Lane {}
pub unsafe trait Send {}
pub unsafe trait Sync {}
pub trait Drop { fn drop(x: &mut Self); }
pub trait Clone is type(Reflect) { fn clone(x: &Self): Self; }
pub trait Default { fn default(): Self; }
pub trait Eq is type(Reflect) { fn eq(a: &Self, b: &Self): bool; }
pub union Ordering { less, equal, greater }
pub trait Ord is type(Eq) { fn cmp(a: &Self, b: &Self): Ordering; }
pub trait Hash is type(Reflect) { fn hash<H: type(Hasher)>(x: &Self, h: &mut H); }
pub trait Hasher { fn finish(h: &Self): u64; }
pub trait Add(Rhs: type) { const Output: type; fn add(a: Self, b: Rhs): Self::Output; }
pub trait Mul(Rhs: type) { const Output: type; fn mul(a: Self, b: Rhs): Self::Output; }
pub trait Shl(Rhs: type) { const Output: type; fn shl(a: Self, b: Rhs): Self::Output; }
pub trait Neg { const Output: type; fn neg(a: Self): Self::Output; }
pub trait Iterator { const Item: type; fn next(it: &mut Self): ?Self::Item; }
pub trait IntoIterator { const IntoIter: type(Iterator); fn into_iter(x: Self): Self::IntoIter; }
pub trait CallOnce(Args: type) { const Output: type; fn call_once(f: Self, args: Args): Self::Output; }
pub trait CallMut(Args: type) { const Output: type; fn call_mut(f: &mut Self, args: Args): Self::Output; }
pub trait Call(Args: type) { const Output: type; fn call(f: &Self, args: Args): Self::Output; }

pub union(u8) Option(T: type) { none, some: T }
#[must_use] pub union(u8) Result(T: type, E: type) { ok: T, err: E }
impl<T: type(Copy)> Copy for Option(T) {}
impl<T: type(Copy), E: type(Copy)> Copy for Result(T, E) {}
impl<T: type(Eq)> Eq for Option(T) { fn eq(a: &Self, b: &Self): bool { true } }
impl<T: type(Ord)> Ord for Option(T) { fn cmp(a: &Self, b: &Self): Ordering { .equal } }

impl Eq for bool { fn eq(a: &Self, b: &Self): bool { true } }
impl Ord for bool { fn cmp(a: &Self, b: &Self): Ordering { .equal } }
impl Eq for f32 { fn eq(a: &Self, b: &Self): bool { true } }
impl Eq for str { fn eq(a: &Self, b: &Self): bool { true } }
impl<T: type(Eq)> Eq for &T { fn eq(a: &Self, b: &Self): bool { true } }
impl<T: type(Ord)> Ord for &T { fn cmp(a: &Self, b: &Self): Ordering { .equal } }
impl<T: type(Eq)> Eq for [T] { fn eq(a: &Self, b: &Self): bool { true } }
impl<T: type(Eq), N: usize> Eq for [T; N] { fn eq(a: &Self, b: &Self): bool { true } }

pub struct List(T: type) { buf: *mut [T], len: usize }
impl<T> List(T) { pub fn new(): List(T) { } }
impl<T> Drop for List(T) { fn drop(x: &mut List(T)) { } }
unsafe impl<T: type(Send)> Send for List(T) {}
pub struct UnsafeCell(T: type) { value: T }
pub struct ListIter(T: type, 'o) { rest: &'o [T] }
impl<T, 'o> Iterator for ListIter(T, 'o) {
    const Item: type = &'o T;
    fn next(it: &mut Self): ?Self::Item { .none }
}
"#;

struct Program {
    db: Db,
    app: PackageId,
}

fn file(text: &str) -> Program {
    file_for(Target::HOST, text)
}

fn file_for(target: Target, text: &str) -> Program {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", text);
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)], target);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    Program { db, app }
}

impl Program {
    /// Every error, as `message (source text)`.
    fn errors(&mut self) -> Vec<String> {
        self.errors_in(self.app)
    }

    fn errors_in(&mut self, package: PackageId) -> Vec<String> {
        let found = self.db.declaration_diagnostics(package);
        let text = |error: &Diagnostic| {
            let source = self.db.sources.get(error.file);
            format!("{} ({})", error.kind, &source.text[error.span.range()])
        };
        found.iter().map(text).collect()
    }
}

/// The errors of `text`, which are `errors`.
#[track_caller]
fn check(text: &str, errors: &[&str]) {
    assert_eq!(file(text).errors(), errors, "\n{text}");
}

/// Each line of `text` alone, declared after `with`, has the one error given
/// beside it, or none.
#[track_caller]
fn each(with: &str, cases: &[(&str, &str)]) {
    let mut wrong = String::new();
    for (text, error) in cases {
        let found = file(&format!("{with}\n{text}")).errors().join("\n    ");
        if found != *error {
            wrong.push_str(&format!("{text}\n  is\n    {found}\n  not\n    {error}\n"));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[test]
fn the_core_of_these_tests_is_valid() {
    let mut p = file("");
    assert_eq!(p.errors_in(Db::CORE), [""; 0]);
}

/// Every sample of the language definition is right as far as names and types
/// go. Most name things they leave out, so a name that is not found is no error
/// here, and no type error comes from one.
#[test]
fn the_samples_of_the_definition() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../hex-syntax/conformance");
    let is_missing = |error: &Diagnostic| {
        let DiagnosticKind::Resolve(kind) = &error.kind else { return false };
        matches!(
            kind,
            ResolveErrorKind::UnresolvedName { .. }
                | ResolveErrorKind::NotInModule { .. }
                | ResolveErrorKind::UnresolvedOrigin { .. }
                | ResolveErrorKind::UnresolvedMacro { .. }
                | ResolveErrorKind::PlainFn { .. }
                // A sample may show a signature alone.
                | ResolveErrorKind::NoBody
                | ResolveErrorKind::VisibilityHere { .. }
        )
    };
    let mut wrong = Vec::new();
    for name in ["definition.md", "core.md"] {
        let document = std::fs::read_to_string(dir.join(name)).expect("a readable document");
        for sample in samples::samples(&document) {
            let is_parsed =
                |error: &Diagnostic| !matches!(error.kind, DiagnosticKind::Lex(_) | DiagnosticKind::Parse(_));
            let mut read = samples::forms(&sample.text).into_iter().map(|form| {
                let mut p = file(&form);
                p.db.declaration_diagnostics(p.app)
            });
            // That one reads without an error is for the parser's own test.
            let Some(found) = read.find(|errors| errors.iter().all(is_parsed)) else { continue };
            for error in found.iter().filter(|error| !is_missing(error)) {
                wrong.push(format!("{name}:{} ({}): {}", sample.line, sample.section, error.kind));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// rule: 5.2.16, 6.1.6
#[test]
fn what_a_declaration_needs_the_size_of() {
    let none = |ty: &str, name: &str, at: &str| {
        format!("`{ty}` does not implement `Sized`, which `{name}` is declared with ({at})")
    };
    let bare =
        |ty: &str| format!("`{ty}` has no fixed size, so it can only be behind a reference or a raw pointer ({ty})");
    let holds = |ty: &str| format!("`{ty}` holds `str` by value, which has no fixed size ({ty})");
    let cases = [
        ("struct S(T: type) { p: *T } fn f(x: S(str)) {}", String::new()),
        (
            "struct S(T: type) { p: *T, x: [T; 2] } fn f(x: *S(str)) {}",
            holds("S(str)"),
        ),
        // Each leads to the other, and one of them holds a value.
        (
            "struct A(T: type) { b: *B(T) } struct B(T: type) { a: *A(T), x: ?T } fn f(x: *A(str)) {}",
            holds("A(str)"),
        ),
        (
            "fn f<T: type(Iterator(Item = str))>(x: &T) {}",
            none("str", "Item", "Iterator(Item = str)"),
        ),
        (
            "trait Get { const Out: type; fn get(x: &Self): &Self::Out; }
            impl Get for i32 { const Out: type = str; fn get(x: &Self): &str { } }",
            String::new(),
        ),
        (
            "trait Get { const Out: type; fn get(x: &Self): &struct { Self::Out }; }
            impl Get for i32 { const Out: type = str; fn get(x: &Self): &struct { str } { } }",
            format!("{}\n    {}", none("str", "Out", "Out"), bare("str")),
        ),
        (
            "impl Default for str { fn default(): Self { } }",
            bare("str").replace("(str)", "(Self)"),
        ),
        (
            "impl Sized for i32 {}",
            "only the compiler implements `Sized` (Sized)".to_string(),
        ),
    ];
    let cases: Vec<(&str, &str)> = cases.iter().map(|(text, error)| (*text, error.as_str())).collect();
    each("", &cases);
}

// rule: 5.2.16, 7.6.9
#[test]
fn fields_of_computed_types() {
    let needs = |ty: &str, at: &str| {
        format!("`{ty}` needs the size of `F(T)`, which may have none; ask for one with `type(Sized)` ({at})")
    };
    let none = |ty: &str, at: &str| format!("`{ty}` holds `str` by value, which has no fixed size ({at})");
    let cases = [
        ("struct S(T: type(Reflect)) { x: F(T) }", needs("S(T)", "x")),
        ("struct S(T: type(Reflect)) { x: [F(T); 3] }", needs("S(T)", "x")),
        (
            "struct S(T: type(Reflect)) { u8, struct { F(T), u8 } }",
            needs("S(T)", "struct { F(T), u8 }"),
        ),
        ("union S(T: type(Reflect)) { none, some: F(T) }", needs("S(T)", "some")),
        ("struct S(T: type(Reflect)) { x: Of(T) }", needs("S(T)", "x")),
        // Each is told of once, where it is written.
        (
            "struct S(T: type(Reflect)) { x: ?F(T), y: &'static ?F(T) }",
            [needs("?F(T)", "?F(T)"), needs("?F(T)", "?F(T)")].join("\n    "),
        ),
        // Something says it, or no value is held.
        (
            "struct S(T: type(Reflect)) { x: Sure(T), y: [?Sure(T); 2] }",
            String::new(),
        ),
        (
            "struct S(T: type(Reflect)) { x: *F(T), y: &'static F(T), z: *own F(T) }",
            String::new(),
        ),
        // One that is known says it itself.
        ("struct S { x: F(u8), y: Of(u8), z: *F(i32) }", String::new()),
        ("struct S { x: Of(i32) }", none("S", "x")),
    ];
    let cases: Vec<(&str, &str)> = cases.iter().map(|(text, error)| (*text, error.as_str())).collect();
    each(
        "fn F(T: type(Reflect)): type { if T == i32 { str } else { T } } \
         fn Sure(T: type(Reflect)): type(Sized) { u8 } const Of(T: type(Reflect)): type = struct { x: F(T) };",
        &cases,
    );
}

// rule: 5.2.13, 5.2.14, 5.2.15
#[test]
fn unsized_types() {
    each(
        "struct Two(T: type) { a: T, b: &'static T }",
        &[
            ("fn f(x: &str, y: &[u8], z: &any, w: *str) {}", ""),
            (
                "fn f(x: str) {}",
                "`str` has no fixed size, so it can only be behind a reference or a raw pointer (str)",
            ),
            (
                "fn f(): [u8] { }",
                "`[u8]` has no fixed size, so it can only be behind a reference or a raw pointer ([u8])",
            ),
            (
                "struct S { x: any }",
                "`any('static)` has no fixed size, so it can only be behind a reference or a raw pointer (any)",
            ),
            (
                "fn f(x: &[str]) {}",
                "`str` has no fixed size, so it can only be behind a reference or a raw pointer (str)",
            ),
            (
                "fn f(x: ?str) {}",
                "`str` has no fixed size, so it can only be behind a reference or a raw pointer (str)",
            ),
            (
                "fn f(x: Two(str)) {}",
                "`Two(str)` holds `str` by value, which has no fixed size (Two(str))",
            ),
            (
                "fn f(x: List(str)) {}",
                "`List(str)` holds `str` by value, which has no fixed size (List(str))",
            ),
            ("fn f(x: List(&str)) {}", ""),
            ("fn f(x: *own str, y: *own any) {}", ""),
            ("fn f<T>(x: Two(T)) {}", ""),
        ],
    );
}

// rule: 5.3.2, 5.3.6
#[test]
fn tags() {
    each(
        "const N: u8 = 7;",
        &[
            ("union E { a, b = 5, c }", ""),
            ("union(u8) E { a = 255, b }", "`256` is not a value of `u8` (b)"),
            ("union(i8) E { a = -129 }", "`-129` is not a value of `i8` (-129)"),
            ("union E { a = N, b }", ""),
            ("union E { a = 1, b: u8, c }", ""),
            ("union E { a = -1 }", "`-1` is not a value of `u32` (-1)"),
            (
                "union E { a, b, a }",
                "there is already a field or variant named `a` (a)",
            ),
            (
                "union E { a = 1, b = 0, c }",
                "`c` has the value 1, which `a` has already (c)",
            ),
            (
                "union(f32) E { a }",
                "the tag of a union is an integer, and `f32` is not an integer type (f32)",
            ),
            ("union(u2) E { a, b, c, d, e: u8 }", "`4` is not a value of `u2` (e)"),
        ],
    );
}

// rule: 5.3.5
#[test]
fn finite_size() {
    each(
        "",
        &[
            ("struct Node { next: ?*own Self, at: &'static Node }", ""),
            (
                "struct A { a: ?A }",
                "`A` holds itself by value, so it has no finite size: `A` holds `?A` holds `A` (A)",
            ),
            (
                "struct A { a: [A; 2] }",
                "`A` holds itself by value, so it has no finite size: `A` holds `[A; 2]` holds `A` (A)",
            ),
            (
                "struct A(T: type) { a: T } struct B { b: A(B) }",
                "`B` holds itself by value, so it has no finite size: `B` holds `A(B)` holds `B` (B)",
            ),
            (
                "struct A(T: type) { a: ?A(?T) }",
                "`A` holds itself by value, so it has no finite size: `A(T)` holds `?A(?T)` holds `A(?T)` (A)",
            ),
            ("struct A(T: type) { a: ?*own A(?T) }", ""),
            (
                "struct A { b: B } struct B { a: A }",
                "`A` holds itself by value, so it has no finite size: `A` holds `B` holds `A` (A)\n    \
          `B` holds itself by value, so it has no finite size: `B` holds `A` holds `B` (B)",
            ),
        ],
    );
}

// rule: 5.3.6
#[test]
fn field_names() {
    each(
        "",
        &[
            (
                "struct S { x: u8, y: u8, x: u8 }",
                "there is already a field or variant named `x` (x)",
            ),
            (
                "union U { x: u8, x }",
                "there is already a field or variant named `x` (x)",
            ),
            (
                "fn f(a: struct { x: u8, x: u8 }) {}",
                "there is already a field or variant named `x` (x)",
            ),
        ],
    );
}

// rule: 5.4.1, 5.4.2, 5.4.3, 5.4.4, 5.4.5
#[test]
fn values_in_types() {
    let with = "struct S(N: u8) {}\nstruct Grid(T: type, N: usize) {}\nconst SIZE: usize = 4;\nunion E { a, b }\nstruct M(A: E, B: bool, C: char) {}\n\
                trait Same(T: type) {}\nstruct Div(N: usize, D: usize) { x: [u8; N / D] }";
    each(
        with,
        &[
            (
                "fn f(x: S(255), y: [u8; SIZE * 2], z: M(.a, true, 'x'), w: M(E::b, false, 'y')) {}",
                "",
            ),
            ("fn f(x: S(300)) {}", "`300` is not a value of `u8` (300)"),
            ("fn f(x: [u8; 2 - 3]) {}", "`-1` is not a value of `usize` (2 - 3)"),
            ("fn f(x: [u8; 1 / 0]) {}", "`1 / 0` has no result (1 / 0)"),
            ("fn f(x: Div(6, 2)) {}", ""),
            ("fn f(x: [u8; true]) {}", "`true` is not a value of `usize` (true)"),
            (
                "fn f(x: Grid(f32, 1.5)) {}",
                "`1.5` is not a value known at compile time (1.5)",
            ),
            (
                "struct B(F: f32) {}",
                "a parameter cannot have the type `f32`: an argument is a type, an integer, a `bool`, a `char`, or a value of an all-void union (f32)",
            ),
            (
                "fn f(x: Grid(f32)) {}",
                "`Grid` takes 2 arguments, and 1 are given (Grid(f32))",
            ),
            ("fn f(x: Grid) {}", "`Grid` takes 2 arguments, and 0 are given (Grid)"),
            ("fn f(x: Grid(8, 8)) {}", "`8` is not a type (8)"),
            (
                "fn f(x: Grid(f32, bool)) {}",
                "`bool` is not a value known at compile time (bool)",
            ),
            (
                "trait Tr { fn m<N: usize, M: usize>(x: [u8; N + M], y: [u8; 2 * N]); }\n\
          impl Tr for S(1) { fn m<N: usize, M: usize>(x: [u8; M + N], y: [u8; N + N]) {} }",
                "an impl is for a type constructor applied to different parameters of the impl, and `S(1)` is not that (S(1))",
            ),
            (
                "trait Tr { fn m<N: usize, M: usize>(x: [u8; N + M], y: [u8; 2 * N]); }\n\
          impl Tr for E { fn m<A: usize, B: usize>(x: [u8; B + A], y: [u8; A + A]) {} }",
                "",
            ),
            (
                "trait Tr { fn m<N: usize>(x: [u8; N / 2]); }\nimpl Tr for E { fn m<N: usize>(x: [u8; N / 4]) {} }",
                "`m` differs from the one in `Tr`: parameter 1 is `[u8; (N / 4)]`, and `[u8; (N / 2)]` in the trait (m)",
            ),
        ],
    );
}

// rule: 5.6.3, 5.6.4, 6.6.6, 10.18.8
#[test]
fn what_cannot_be_told_is_an_error() {
    // The question goes deeper than any is followed.
    let mut deep = "struct S0 { c: UnsafeCell(i32) }\n".to_string();
    let mut value = "S0 { c: UnsafeCell::new(1) }".to_string();
    for index in 1..200 {
        deep += &format!("struct S{index} {{ x: S{} }}\n", index - 1);
        value = format!("S{index} {{ x: {value} }}");
    }
    let program = format!("{deep}static A: S199 = {value};");
    let shared = "a static is shared by every thread, and `S199` is not `Sync` (A)";
    assert_eq!(file(&program).errors(), [shared]);
    let only = |ty: &str| {
        format!(
            "a static is there while the program runs, and a value of the type `{ty}` exists only at compile time (A)"
        )
    };
    each(
        "struct Of { t: type, n: i32 }\nstruct K(T: type) { t: T }\ntrait Has { const F: type; }\n\
         impl<T: type(Copy)> Has for K(T) { const F: type = T; }\nimpl<T: type(Copy)> K(T) { const G: type = T; }",
        &[
            ("static A: Of = Of { t: i32, n: 1 };", &only("Of")),
            ("static A: ?type = .none;", &only("?type")),
            (
                "fn f(x: K(*own i32)::F) {}",
                "`K(*own i32)` does not implement `Has`, so it has none of its associated types (K(*own i32)::F)",
            ),
            (
                "fn f<T>(x: &K(T)::F) {}",
                "`K(T)` does not implement `Has`, so it has none of its associated types (K(T)::F)",
            ),
            ("fn f<T: type(Copy)>(x: K(T)::F) {}", ""),
            (
                "fn f(x: K(*own i32)::G) {}",
                "`*own i32` does not implement `Copy`, which the parameter `T` of `impl` asks for (K(*own i32)::G)",
            ),
            ("fn f(x: K(i32)::G) {}", ""),
        ],
    );
}

// rule: 5.8.2
#[test]
fn a_field_of_a_packed_struct_has_no_drop() {
    let loud = "`M` has a `drop`, which borrows its value, and a field of a packed struct cannot be borrowed (m)";
    each(
        "union(u3) M { a, b }\nunion(u3) Q { a, b }",
        &[
            (
                "impl Drop for M { fn drop(m: &mut Self) {} }\nstruct(u8) S { m: M, n: u5 }",
                loud,
            ),
            (
                "impl Drop for M { fn drop(m: &mut Self) {} }\nstruct(u8) S { m: Q, n: u5 }",
                "",
            ),
        ],
    );
}

// rule: 5.2.13, 6.2.3, 7.4.4, 10.22.3
#[test]
fn each_place_asks() {
    let more =
        |name: &str| format!("`m` differs from the one in `{name}`: its `where` asks for more than the trait's (m)");
    each(
        "trait Has { const X: type; }\nimpl Has for i32 { const X: type = *own i32; }\nimpl Has for u8 { const X: type = u8; }\n\
         trait Sub is type(Has) where Self::X: type(Copy) {}\ntrait One { fn m<T: type(Has)>(x: T); }\n\
         trait Two { fn m(x: &i32, y: &i32); }\nconst B = i32;\nconst A(T: type(Copy)): type = ?T;",
        &[
            ("impl Sub for u8 {}", ""),
            (
                "impl Sub for i32 {}",
                "the `where` of `Sub` does not hold: `Self::X` is `*own i32`, which does not implement `Copy` (Sub)",
            ),
            (
                "impl One for i32 { fn m<T: type(Has)>(x: T) where T::X: type(Copy) {} }",
                &more("One"),
            ),
            (
                "impl One for i32 { fn m<T: type(Has)>(x: T) where T::X == u8 {} }",
                &more("One"),
            ),
            (
                "impl Two for i32 { fn m(x: &i32, y: &i32) where 'x: 'y {} }",
                &more("Two"),
            ),
            (
                "fn f(x: extern \"C\" fn(): [i32; 2]) {}",
                "`[i32; 2]` cannot cross to foreign code (extern \"C\" fn(): [i32; 2])",
            ),
            ("fn f<T: type(B)>(x: T) {}", "`B` is not a trait (B)"),
            (
                "fn f(x: A(*own i32)) {}",
                "`*own i32` does not implement `Copy`, which the parameter `T` of `A` asks for (A(*own i32))",
            ),
            (
                "fn f(x: &?str) {}",
                "`str` has no fixed size, so it can only be behind a reference or a raw pointer (str)",
            ),
        ],
    );
}

// rule: 5.5.1, 5.5.3, 5.5.5, 7.6.8, 7.6.10
#[test]
fn computed_and_transparent_types() {
    let with = "struct Pair(A: type, B: type) { a: A, b: B }\nconst Twice(T: type): type = Pair(T, T);\n\
                fn Make(T: type(Sized)): type(Sized) { T }\nconst Num = type(Copy, Ord);\ntrait Is(T: type) {}";
    each(
        with,
        &[
            (
                "impl Drop for Pair(u8, u8) { fn drop(x: Self) {} }",
                "an impl is for a type constructor applied to different parameters of the impl, and `Pair(u8, u8)` is not that (Pair(u8, u8))",
            ),
            ("fn f(x: Twice(u8)) {}", ""),
            ("fn f<T: type(Sized)>(x: Make(T), y: ?Make(T)) {}", ""),
            ("fn f(x: Make(u8)) {}", ""),
            ("fn f<T: Num>(x: T) {}\nstruct S(T: Num) {}\nfn g(x: S(u8)) {}", ""),
            (
                "struct S(T: Num) {}\nfn g(x: S(String)) {}\nstruct String {}",
                "`String` does not implement `Copy`, which the parameter `T` of `S` asks for (S(String))",
            ),
            (
                "const Plain(T: type): type(Copy) = T;",
                "`T` does not implement `Copy`, which `Plain` is declared with (Plain)",
            ),
            ("const W(T: type): type(Copy) = i32;", ""),
            ("const A: type = B;\nconst B: type = A;", "`A` depends on itself (A)"),
            ("const W = Make(u8);\nfn f(x: W): u8 { x }", ""),
            (
                "fn Kept(T: type(Sized)): type(Sized, 'static) { T }",
                "the code that computes a type sees no origins, so nothing can be said of them here (type(Sized, 'static))",
            ),
            ("trait T {}\nfn f(x: T) {}", "`T` is not a type (T)"),
            (
                "const Kept = type(Send, 'static);\nfn f<T: Kept>(x: T) {}\ntrait Stays is type('static) {}",
                "",
            ),
            ("fn f<T: type(u8)>() {}", "`u8` is not a trait (u8)"),
        ],
    );
}

// rule: 5.6.10, 7.1.4, 5.9.1
#[test]
fn bounds_of_arguments() {
    let with = "struct Any(T: type) {}\nstruct Key(T: type(Ord)) {}\nstruct Plain {}";
    each(
        with,
        &[
            ("fn f(x: Any(u8), z: Key(struct { u8, ?bool })) {}", ""),
            (
                "fn f(x: Key(Plain)) {}",
                "`Plain` does not implement `Ord`, which the parameter `T` of `Key` asks for (Key(Plain))",
            ),
            (
                "fn f(x: Key(struct { u8, Plain })) {}",
                "`struct { u8, Plain }` does not implement `Ord`, which the parameter `T` of `Key` asks for (Key(struct { u8, Plain }))",
            ),
            (
                "fn f<T: type(Eq)>(x: Key(T)) {}",
                "`T` does not implement `Ord`, which the parameter `T` of `Key` asks for (Key(T))",
            ),
            ("fn f<T: type(Ord)>(x: Key(&T)) {}", ""),
            ("fn f<T>(x: Any(T)) {}", ""),
            ("fn f(x: simd(f32, 8), y: simd(isize, 4)) {}", ""),
            (
                "fn f(x: simd(bool, 8)) {}",
                "`bool` cannot be the lane of a vector (bool)",
            ),
            (
                "fn f(x: simd(f32, 7)) {}",
                "a vector has a power of two of lanes, from 1 to 64, and not 7 (simd(f32, 7))",
            ),
            ("fn f(x: simd(u12, 8)) {}", "`u12` cannot be the lane of a vector (u12)"),
            ("fn f<T: type(Lane), N: usize>(x: simd(T, N)) {}", ""),
            (
                "fn f<T, N: usize>(x: simd(T, N)) {}",
                "`T` cannot be the lane of a vector (T)",
            ),
        ],
    );
}

/// Every type in `cases`, declared after `with`, has the layout given beside
/// it: `size/align`, the offsets of its parts, how a variant is told, and the
/// values it leaves unused.
#[track_caller]
fn layouts(with: &str, cases: &[(&str, &str)]) {
    layouts_for(Target::HOST, with, cases);
}

#[track_caller]
fn layouts_for(target: Target, with: &str, cases: &[(&str, &str)]) {
    let mut wrong = String::new();
    for (ty, expected) in cases {
        let mut p = file_for(target, &format!("{with}\nfn f(x: {ty}) {{}}"));
        let errors = p.errors();
        assert!(errors.is_empty(), "{ty}: {errors:?}");
        let name = p.db.interner.intern("f");
        let root = p.db.package_items(p.app).root;
        let def = p.db.module_scope(root).names[&name].def;
        let ty_id = p.db.signature(def).params[0];
        let found = match p.db.layout(ty_id) {
            Ok(layout) => show_layout(&layout),
            Err(why) => format!("{why:?}"),
        };
        if found != *expected {
            wrong.push_str(&format!("{ty}\n  is  {found}\n  not {expected}\n"));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

fn show_layout(layout: &Layout) -> String {
    let mut out = format!("{}/{}", layout.size, layout.align);
    if !layout.offsets.is_empty() {
        out.push_str(&format!(" {:?}", layout.offsets));
    }
    match &layout.tag {
        Some(Tag::Stored { bytes, values }) => out.push_str(&format!(" tag {bytes}: {values:?}")),
        Some(Tag::Unused { offset, bytes, none }) => out.push_str(&format!(" none {offset}+{bytes}: {none}")),
        None => {}
    }
    if let Some(Unused { offset, bytes, first, count }) = layout.unused {
        out.push_str(&format!(" free {offset}+{bytes}: {first} x{count}"));
    }
    out
}

// rule: 4.6.14, 5.3.7, 5.8.1
#[test]
fn layouts_of_structs() {
    layouts(
        "struct A { a: u8, b: u32, c: u8 }\n#[repr(C)] struct B { a: u8, b: u32, c: u8 }\n#[repr(C)] struct Hold { a: u8, b: B, c: [u16; 3] }\n\
         #[repr(align(16))] struct Up { a: u8, b: u32 }\n#[repr(C, align(64))] struct Line { a: u8, b: u32 }\n\
         #[repr(C)] #[repr(align(8))] struct Two { a: u8 }\n#[repr(align(N))] struct By(T: type, N: usize) { x: T }\n\
         struct G(T: type) { a: u8, b: T, c: u8 }\nstruct(u16) P { a: bool, b: u15 }\nraw union R { a: [u8; 5], b: u32 }\nstruct E {}",
        &[
            ("A", "8/4 [4, 0, 5]"),
            ("B", "12/4 [0, 4, 8]"),
            ("Hold", "24/4 [0, 4, 16]"),
            ("Up", "16/16 [4, 0]"),
            ("Line", "64/64 [0, 4]"),
            ("Two", "8/8 [0]"),
            ("By(u8, 4)", "4/4 [0]"),
            ("By(u64, 8)", "8/8 [0]"),
            ("G(u64)", "16/8 [8, 0, 9]"),
            ("G([u16; 3])", "8/2 [6, 0, 7]"),
            ("P", "2/2"),
            ("R", "8/4 [0, 0]"),
            ("E", "0/1"),
            ("struct { u8, u64, u16, u32, u8 }", "16/8 [14, 0, 12, 8, 15]"),
            ("struct { x: void, y: u8 }", "1/1 [0, 0]"),
            ("[A; 3]", "24/4"),
            ("[A; 0]", "0/4"),
            ("simd(f32, 4)", "16/16"),
            ("simd(f64, 16)", "128/64"),
            ("fn(u8): u8", "8/8 free 0+8: 0 x1"),
        ],
    );
}

// rule: 5.3.2, 10.17.1
#[test]
fn layouts_of_unions() {
    layouts(
        "union Color { red, green }\nunion(u8) Token { number: f64, ident: u32, eof }\nunion(i8) Far { a = -128, b = 127, c = 0 }\n\
         union(u8) One { a = 7 }\nunion Shape { circle: f32, rect: struct { f32, f32 }, none }\n#[repr(C, align(8))] union Wide { a, b }",
        &[
            ("Color", "4/4 [4, 4] tag 4: [0, 1] free 0+4: 2 x4294967294"),
            ("Token", "16/8 [8, 4, 1] tag 1: [0, 1, 2] free 0+1: 3 x253"),
            ("Far", "1/1 [1, 1, 1] tag 1: [128, 127, 0] free 0+1: 129 x127"),
            ("One", "1/1 [1] tag 1: [7] free 0+1: 8 x255"),
            ("Shape", "12/4 [4, 4, 4] tag 4: [0, 1, 2] free 0+4: 3 x4294967293"),
            ("Wide", "8/8 [4, 4] tag 4: [0, 1] free 0+4: 2 x4294967294"),
            ("union { a: u8, b }", "8/4 [4, 4] tag 4: [0, 1] free 0+4: 2 x4294967294"),
        ],
    );
}

// rule: 4.6.14, 5.3.7, 5.7.3, 12.4.2, 14.1.13
#[test]
fn layouts_with_32_bits() {
    for arch in [Arch::Arm, Arch::Riscv32] {
        layouts_for(
            Target::new(arch, Os::Freestanding),
            "trait X {}\ntrait Y {}\nstruct A { a: u8, b: usize, c: u8 }",
            &[
                ("usize", "4/4"),
                ("isize", "4/4"),
                ("A", "8/4 [4, 0, 5]"),
                ("struct { u8, u64 }", "16/8 [8, 0]"),
                ("fn(u8): u8", "4/4 free 0+4: 0 x1"),
                ("?&'static u8", "4/4 [0, 0] none 0+4: 0"),
                ("?&'static str", "8/4 [0, 0] none 0+4: 0"),
                ("&'static any", "8/4 free 0+4: 0 x1"),
                ("&'static any(X, Y)", "12/4 free 0+4: 0 x1"),
                ("??&'static u8", "8/4 [1, 4] tag 1: [0, 1] free 0+1: 2 x254"),
            ],
        );
    }
}

// rule: 5.7.2, 5.7.3, 10.17.2
#[test]
fn layouts_of_optionals() {
    layouts(
        "trait X {}\ntrait Y {}\nunion(u8) Full { a: u32, b }\nunion C { red, green }\nraw union R { a: bool }\nstruct(u8) P { a: bool, b: u7 }\n\
         struct Node { value: i32, next: ?*own Node }",
        &[
            ("bool", "1/1 free 0+1: 2 x254"),
            ("char", "4/4 free 0+4: 1114112 x4293853184"),
            ("u3", "1/1 free 0+1: 8 x248"),
            ("i3", "1/1 free 0+1: 4 x248"),
            ("u63", "8/8 free 0+8: 9223372036854775808 x9223372036854775808"),
            ("i12", "2/2 free 0+2: 2048 x61440"),
            ("?bool", "1/1 [0, 0] none 0+1: 2 free 0+1: 3 x253"),
            ("??bool", "1/1 [0, 0] none 0+1: 3 free 0+1: 4 x252"),
            ("?char", "4/4 [0, 0] none 0+4: 1114112 free 0+4: 1114113 x4293853183"),
            ("?u8", "2/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("??u8", "2/1 [0, 0] none 0+1: 2 free 0+1: 3 x253"),
            ("?i32", "8/4 [1, 4] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?void", "1/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?&'static u8", "8/8 [0, 0] none 0+8: 0"),
            ("??&'static u8", "16/8 [1, 8] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?*mut u8", "8/8 [0, 0] none 0+8: 0"),
            ("?&'static str", "16/8 [0, 0] none 0+8: 0"),
            ("?&'static [u8]", "16/8 [0, 0] none 0+8: 0"),
            ("&'static any(X, Y)", "24/8 free 0+8: 0 x1"),
            ("&'static any", "16/8 free 0+8: 0 x1"),
            ("?*own u8", "8/8 [0, 0] none 0+8: 0"),
            ("Node", "16/8 [8, 0]"),
            ("?C", "4/4 [0, 0] none 0+4: 2 free 0+4: 3 x4294967293"),
            ("?Full", "8/4 [0, 0] none 0+1: 2 free 0+1: 3 x253"),
            (
                "?struct { u32, bool, &'static u8 }",
                "16/8 [0, 0] none 12+1: 2 free 12+1: 3 x253",
            ),
            ("?R", "2/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?P", "2/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?[bool; 2]", "3/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?fn(): void", "8/8 [0, 0] none 0+8: 0"),
            ("?extern \"C\" fn(): void", "8/8 [0, 0] none 0+8: 0"),
            ("??fn(): void", "16/8 [1, 8] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?UnsafeCell(bool)", "2/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
        ],
    );
}

// rule: 12.8.9
#[test]
fn layouts_of_what_a_body_chooses() {
    let mut p = file(
        "trait X {} impl X for u16 {}\nfn a(): some(X) { 1u16 }\nfn b(x: u8, y: u64): some(fn(): void) { move || { x; y; } }\n\
         fn c(x: [[u8; 1 << 40]; 1 << 40]) {}\nfn d<T>(x: &[T], y: struct { u8, T }) {}",
    );
    assert_eq!(p.errors(), [""; 0]);
    let root = p.db.package_items(p.app).root;
    let mut signature = |name: &str| {
        let name = p.db.interner.intern(name);
        let def = p.db.module_scope(root).names[&name].def;
        p.db.signature(def)
    };
    let (a, b, c, d) = (signature("a"), signature("b"), signature("c"), signature("d"));
    let mut show = |ty: TyId| p.db.layout(ty).map(|layout| show_layout(&layout));
    assert_eq!(show(a.ret), Ok("2/2".to_string()));
    assert_eq!(show(b.ret), Ok("16/8 [8, 0]".to_string()));
    assert_eq!(show(c.params[0]), Err(NoLayout::TooLarge(c.params[0])));
    assert_eq!(show(d.params[0]), Ok("16/8 free 0+8: 0 x1".to_string()));
    assert!(matches!(show(d.params[1]), Err(NoLayout::Open(_))));
}

// rule: 4.6.14, 5.8.1
#[test]
fn repr_errors() {
    each(
        "#[repr(align(N))] struct By(T: type, N: usize) { x: T }",
        &[
            ("#[repr(C)] struct S { a: u8 }", ""),
            ("#[repr(C, align(2 * 8))] struct S { a: u8 }", ""),
            (
                "#[repr(align(12))] struct S { a: u8 }",
                "an alignment is a power of two, and `12` is not one (12)",
            ),
            (
                "#[repr(align(0))] struct S { a: u8 }",
                "an alignment is a power of two, and `0` is not one (0)",
            ),
            (
                "#[repr(align(2))] struct S { a: u32 }",
                "`S` is aligned to 4 bytes by what it holds, which `align(2)` cannot lower (repr(align(2)))",
            ),
            (
                "fn f(x: By(u64, 4)) {}",
                "`By(u64, 4)` is aligned to 8 bytes by what it holds, which `align(4)` cannot lower (By(u64, 4))",
            ),
            (
                "fn f(x: By(u8, 3)) {}",
                "an alignment is a power of two, and `3` is not one (By(u8, 3))",
            ),
            (
                "#[repr(C, C)] struct S {}",
                "`repr` takes `C` and `align(N)`, each at most once (repr(C, C))",
            ),
            (
                "#[repr(packed)] struct S {}",
                "`repr` takes `C` and `align(N)`, each at most once (repr(packed))",
            ),
            (
                "#[repr] struct S {}",
                "`repr` takes `C` and `align(N)`, each at most once (repr)",
            ),
            (
                "#[repr(C)] struct(u8) S { a: u8 }",
                "`repr` is for a struct that is not packed, and for a union with no payloads (repr(C))",
            ),
            (
                "#[repr(C)] union U { a: u8 }",
                "`repr` is for a struct that is not packed, and for a union with no payloads (repr(C))",
            ),
            (
                "#[repr(C)] raw union U { a: u8 }",
                "`repr` is for a struct that is not packed, and for a union with no payloads (repr(C))",
            ),
        ],
    );
}

// rule: 5.3.7, 10.17.9
#[test]
fn bits_and_padding() {
    let no = |ty: &str| format!("`{ty}` does not implement `Bits`, which the parameter `T` of `B` asks for (B({ty}))");
    let with = "struct B(T: type(Bits)) {}\n#[repr(C)] struct Gap { a: u8, b: u32, c: u8, d: u16 }\nstruct Set { a: u8, b: u32, c: u8, d: u16 }\nimpl Bits for Set {}\n\
                #[repr(align(8))] struct Up { a: u32 }\n#[repr(align(4))] struct Same { a: u32 }\nimpl Bits for Same {}\n\
                struct Wrap(T: type) { x: T }\nimpl<T: type(Bits)> Bits for Wrap(T) {}";
    let bad = |ty: &str| (format!("fn f(a: B({ty})) {{}}"), no(ty));
    let good = |text: &str| (text.to_string(), String::new());
    let cases = [
        good("fn f(a: B(Set), b: B(Same), d: B(struct { u8, u32, u8, u16 })) {}"),
        good("fn f<T: type(Bits)>(a: B(Wrap(T)), b: B([T; 3])) {}"),
        good("fn f<N: usize>(a: B([u32; N]), b: B(struct { [u32; N], u32, u8, u8, u16 })) {}"),
        bad("Gap"),
        bad("Up"),
        bad("struct { u8, u32 }"),
        (
            "fn f<N: usize>(a: B(struct { [u8; N], u32 })) {}".to_string(),
            no("struct { [u8; N], u32 }"),
        ),
        (
            "fn f<T: type(Bits)>(a: B(struct { T, u8 })) {}".to_string(),
            no("struct { T, u8 }"),
        ),
    ];
    let cases: Vec<(&str, &str)> = cases
        .iter()
        .map(|(text, error)| (text.as_str(), error.as_str()))
        .collect();
    each(with, &cases);
}

// rule: 5.8.1, 5.8.2, 5.8.4, 10.17.1
#[test]
fn packed_structs_and_tags() {
    each(
        "union(u4) Mode { a }\nstruct(u8) Low { a: Mode, b: u4 }",
        &[
            (
                "struct(u16) S { low: Low, on: bool, rest: u7 }\nimpl Copy for Mode {}\nimpl Copy for Low {}\nimpl Copy for S {}",
                "",
            ),
            (
                "struct(u8) S { a: u3, b: u4 }",
                "the fields take 7 bits, and `u8` has 8 (S)",
            ),
            (
                "struct(u8) S { a: f32 }",
                "a field of a packed struct is an integer, a `bool`, a declared all-void union, or a packed struct, and `f32` is none (a)",
            ),
            (
                "struct(i8) S { a: i8 }",
                "the type before the name must be an unsigned integer type, and `i8` is not one (i8)",
            ),
            ("union(u1) U { a, b }", ""),
            ("union(u1) U { a, b, c }", "`2` is not a value of `u1` (c)"),
        ],
    );
}

// rule: 6.1.2, 6.1.6, 7.4.2, 7.4.3
#[test]
fn associated_types() {
    let with = "struct V {}\nimpl Mul(f32) for V { const Output: type = V; fn mul(a: V, b: f32): V { a } }\n\
                impl Mul(V) for V { const Output: type = f32; fn mul(a: V, b: V): f32 { 0.0 } }\n\
                impl Neg for V { const Output: type = u8; fn neg(a: V): u8 { 0 } }\nstruct W(T: type(Copy)) {}\n\
                impl V { pub const Own: type = bool; }";
    each(
        with,
        &[
            ("fn f(a: W(V::Own), b: W((V as Mul(V))::Output)) {}", ""),
            (
                "fn f(a: W((V as Mul(f32))::Output)) {}",
                "`V` does not implement `Copy`, which the parameter `T` of `W` asks for (W((V as Mul(f32))::Output))",
            ),
            (
                "fn f(a: V::Output) {}",
                "`Output` is in several traits that `V` implements; name one as `(T as Trait)::Output` (V::Output)",
            ),
            ("fn f(a: V::Nope) {}", "`V` has no associated type `Nope` (V::Nope)"),
            (
                "fn f<I: type(Iterator)>(a: W(I::Item)) {}",
                "`I::Item` does not implement `Copy`, which the parameter `T` of `W` asks for (W(I::Item))",
            ),
            (
                "fn f<I: type(Iterator)>(a: W(I::Item)) where I::Item: type(Copy) {}",
                "",
            ),
            ("fn f<I: type(Iterator)>(a: W(I::Item)) where I::Item == u8 {}", ""),
            ("fn f<I: type(Iterator(Item = u8))>(a: W(I::Item)) {}", ""),
            ("fn f<'o>(a: W(ListIter(u8, 'o)::Item)) {}", ""),
            ("fn f<T: type(IntoIterator)>(a: ?T::IntoIter::Item) {}", ""),
            (
                "fn f<I: type(Iterator(Nope = u8))>() {}",
                "`core::Iterator` has no constant `Nope` (Nope)",
            ),
            (
                "fn f<T>() where T: type(Copy) {}",
                "only an associated type gets a bound in a `where`; give `T` its bound where it is declared (T)",
            ),
            ("fn f<I: type(Iterator), F: type(fn(I::Item): bool)>(i: I, f: F) {}", ""),
            (
                "struct K(I: type(Iterator)) where I::Item: type(Copy) {}\nfn f(x: &'static K(ListIter(u8, 'static))) {}",
                "",
            ),
            (
                "struct K(I: type(Iterator)) where I::Item == u8 {}\nfn f(x: &'static K(ListIter(u8, 'static))) {}",
                "the `where` of `K` does not hold: `I::Item` is `&'static u8`, and not `u8` (K(ListIter(u8, 'static)))",
            ),
            (
                "struct K(N: usize) where N % 2 == 0 {}",
                "`N % 2 == 0` tells the code nothing that it may rely on, so it is no part of a `where`; check it in a body, by a `comptime if` with an `@error` (N % 2 == 0)",
            ),
            (
                "fn f<T: type>(x: T) where T == u8 {}",
                "`T == u8` tells the code nothing that it may rely on, so it is no part of a `where`; check it in a body, by a `comptime if` with an `@error` (T == u8)",
            ),
            (
                "fn f<T: type>(x: T) where T is type(Copy) {}",
                "`T is type(Copy)` tells the code nothing that it may rely on, so it is no part of a `where`; check it in a body, by a `comptime if` with an `@error` (T is type(Copy))",
            ),
        ],
    );
}

// rule: 6.2.2, 10.13.3
#[test]
fn impl_heads() {
    let head = |ty: &str| {
        format!(
            "an impl is for a type constructor applied to different parameters of the impl, and `{ty}` is not that ({ty})"
        )
    };
    let list = head("[u8]");
    let same = head("Two(T, T)");
    let func = head("fn(T): void").replace("(fn(T): void)", "(fn(T))");
    let object = head("any(X)");
    each(
        "trait X {}\ntrait Y(T: type) {}\nstruct Two(A: type, B: type) {}\nstruct R(T: type, 'o) { x: &'o T }",
        &[
            (
                "impl X for u8 {} impl X for any {} ",
                "the compiler already implements `X` for `any` (X)",
            ),
            (
                "impl<T> X for &T {} impl<T> X for *mut T {} impl<T, N: usize> X for [T; N] {}",
                "",
            ),
            (
                "impl<A, B> X for struct { A, B } {} impl<A, B> X for struct { x: A, y: B } {}",
                "",
            ),
            ("impl<T, 'o> X for R(T, 'o) {} impl<T> Y(T) for R(T) {}", ""),
            ("impl X for [u8] {}", &list),
            ("impl<T> X for Two(T, T) {}", &same),
            ("impl<T> X for fn(T) {}", &func),
            ("impl X for any(X) {}", &object),
            (
                "impl<T> X for u8 {}",
                "nothing gives `T` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with (T)",
            ),
            (
                "impl<T, U> Y(struct { ?T, List(&U) }) for u8 {} impl<N: usize, 'o> Y(R([u8; N], 'o)) for u8 {}",
                "",
            ),
            (
                "impl<T: type(Iterator)> Y(List(T::Item)) for u8 {}",
                "nothing gives `T` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with (T)",
            ),
            (
                "impl<N: usize> Y([u8; N + 1]) for u8 {}",
                "nothing gives `N` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with (N)",
            ),
            (
                "fn Same(T: type): type { T } impl<T> Y(Same(T)) for u8 {}",
                "nothing gives `T` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with (T)",
            ),
            (
                "impl<T> X for R(T, 'static) {}",
                "an impl holds for every origin, so its header cannot name `'static` or a place (R(T, 'static))",
            ),
            (
                "impl<T, 'a, 'b> X for R(T, 'a) where 'a: 'b {}",
                "nothing gives `'b` a value: it must be in the type or in the arguments of the trait, other than where it is only computed with ('b)",
            ),
            ("impl<T: type('static), 'a> X for R(T, 'a) {}", ""),
            ("impl X for ?u8 {}", &head("?u8")),
            (
                "impl<T> X for ?T {} impl<T, E> X for (T!E) {} impl<T> X for *own T {}",
                "",
            ),
        ],
    );
}

// rule: 6.2.4, 6.2.5, 6.2.8, 6.5.9, 10.13.10
#[test]
fn which_impls_may_be() {
    let with = "trait X {}\ntrait Y(T: type) {}\nstruct S(T: type) {}\nstruct A {}";
    let both = "this conflicts with another impl of `Y` for `S(T)` (Y(struct { i32 }))";
    each(
        with,
        &[
            (
                "impl X for A {} impl X for A {}",
                "this conflicts with another impl of `X` for `A` (X)",
            ),
            (
                "impl Y([u8; 3]) for A {} impl Y([u8; 4]) for A {} impl Y([i8; 3]) for A {}",
                "",
            ),
            (
                "impl<T> Y(struct { T }) for S(T) {} impl<T> Y(struct { i32 }) for S(T) {}",
                both,
            ),
            (
                "impl<T> Y(T) for A {} impl Y(u8) for A {}",
                "this conflicts with another impl of `Y` for `A` (Y(u8))",
            ),
            (
                "impl Eq for u8 { fn eq(a: &u8, b: &u8): bool { true } }",
                "the compiler already implements `Eq` for `u8` (Eq)",
            ),
            (
                "impl X for List(u8) {}",
                "an impl is for a type constructor applied to different parameters of the impl, and `List(u8)` is not that (List(u8))",
            ),
            (
                "impl u8 { fn f() {} }",
                "functions can only be added to a type in the package that declares it (u8)",
            ),
            (
                "impl<T> List(T) { fn f() {} }",
                "functions can only be added to a type in the package that declares it (List(T))",
            ),
            (
                "impl<T> S(T) { fn f() {} fn g() {} } impl<T: type(Copy)> S(T) { const g: u8 = 1; }",
                "another impl for this type already has `g` (g)",
            ),
            (
                "impl Send for A {}",
                "`Send` is an unsafe trait, so this must be an `unsafe impl` (Send)",
            ),
            (
                "unsafe impl X for A {}",
                "this impl promises nothing, so it takes no `unsafe` (X)",
            ),
        ],
    );
}

// rule: 6.2.3, 6.2.7, 6.1.4, 10.13.1, 10.13.5, 10.13.9
#[test]
fn impls_match_their_trait() {
    let with = "trait Tr(P: type) is type(Copy) {\n const N: usize;\n const D: usize = 3;\n fn a(x: &Self, y: P): ?Self;\n fn b<T: type(Ord)>(x: T, comptime n: u8) {}\n}\n\
                struct A {}\nimpl Copy for A {}\nstruct B {}\ntrait Lend { const Item('o): type; fn next(it: &mut Self): ?Self::Item('it); }\n\
                trait Q { fn q(a: &Self, b: &Self): &'a Self; }\ntrait It { fn it(x: &Self): some(Iterator); }";
    each(
        with,
        &[
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8): ?A { } }",
                "",
            ),
            (
                "impl Tr(u8) for A { const N: usize = 1; const D: usize = 1; fn a(x: &Self, y: u8): ?Self { } fn b<U: type(Ord)>(x: U, comptime m: u8) { } }",
                "",
            ),
            ("impl Tr(u8) for A {}", "`Tr` also requires `N`, `a` (Tr(u8))"),
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8): ?A { } fn c() {} }",
                "`Tr` has no function `c` (c)",
            ),
            (
                "impl Tr(u8) for A { const N: u8 = 1; fn a(x: &A, y: u8): ?A { } }",
                "`N` differs from the one in `Tr`: its type is `u8`, and `usize` in the trait (N)",
            ),
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8): A { } }",
                "`a` differs from the one in `Tr`: the result is `A`, and `?A` in the trait (a)",
            ),
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8, z: u8): ?A { } }",
                "`a` differs from the one in `Tr`: it has 3 parameters, and the trait's has 2 (a)",
            ),
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8): ?A { } fn b<T: type(Eq)>(x: T, comptime n: u8) { } }",
                "`b` differs from the one in `Tr`: its parameter `T` is not declared as in the trait (b)",
            ),
            (
                "impl Tr(u8) for A { const N: usize = 1; fn a(x: &A, y: u8): ?A { } fn b<T: type(Ord)>(comptime n: u8, x: T) { } }",
                "`b` differs from the one in `Tr`: its parameter `n` is not declared as in the trait (b)",
            ),
            (
                "impl Tr(u8) for B { const N: usize = 1; fn a(x: &B, y: u8): ?B { } }",
                "`B` must also implement `Copy`, which `Tr` requires (Tr(u8))",
            ),
            (
                "impl Lend for B { const Item('a): type = &'a B; fn next(b: &mut B): ?&'b B { } }",
                "",
            ),
            (
                "impl Lend for B { const Item: type = u8; fn next(b: &mut B): ?u8 { } }",
                "`Item` differs from the one in `Lend`: it has 0 parameters known at compile time, and the trait's has 1 (Item)",
            ),
            ("impl Q for A { fn q(x: &A, y: &A): &'x A { } }", ""),
            (
                "impl Q for A { fn q(x: &A, y: &A): &'y A { } }",
                "`q` differs from the one in `Q`: the result does not have the origins it has in the trait (q)",
            ),
            ("impl It for A { fn it(x: &A): some(Iterator) { } }", ""),
            (
                "impl It for A { fn it(x: &A): some(Iterator, Copy) { } }",
                "`it` differs from the one in `It`: its `some(...)` does not promise what the trait's does (it)",
            ),
            (
                "trait V { fn a(x: &Self, f: fn(&Self): &Self): &Self; }\nstruct Z('o) { x: &'o u8 }\n\
          impl V for Z { fn a(x: &Self, f: fn(&Self): &Self): &Self { x } }",
                "",
            ),
            (
                "struct M(T: type) {}\nimpl<T: type(Sized)> Iterator for M(T) { const Item: type = T; fn next(m: &mut Self): ?T { } }",
                "",
            ),
        ],
    );
}

// rule: 6.5.8, 10.3.3, 10.17.9
#[test]
fn copy_and_bits_impls() {
    let not_bits = |ty: &str| {
        format!(
            "`{ty}` cannot be `Bits`: every pattern of its bytes must be a value, for all the arguments the impl allows, with no padding and no `Drop` (Bits)"
        )
    };
    let with = "struct IsCopy(T: type(Copy)) {}\nunion(u2) Four { a, b, c, d }\nunion(u2) Two { a, b }";
    each(
        with,
        &[
            (
                "struct S { x: f32, y: [u8; 4], z: &'static u8, w: ?u8 }\nimpl Copy for S {}",
                "",
            ),
            (
                "struct S { x: List(u8) }\nimpl Copy for S {}",
                "`S` cannot be `Copy`: its field `x` is `List(u8)`, which is not (Copy)",
            ),
            (
                "struct S(T: type) { x: T }\nimpl<T> Copy for S(T) {}",
                "`S(T)` cannot be `Copy`: its field `x` is `T`, which is not (Copy)",
            ),
            (
                "struct S(T: type) { x: T }\nimpl<T: type(Copy)> Copy for S(T) {}\nfn f(x: IsCopy(S(u8))) {}",
                "",
            ),
            (
                "struct S {}\nimpl Copy for S {}\nimpl Drop for S { fn drop(s: &mut S) { } }",
                "`S` cannot be `Copy`: it implements `Drop` (Copy)",
            ),
            (
                "raw union U { a: u8, b: f32 }\nfn f(x: IsCopy(U)) {}",
                "`U` does not implement `Copy`, which the parameter `T` of `IsCopy` asks for (IsCopy(U))",
            ),
            (
                "raw union U { a: u8, b: f32 }\nimpl Copy for U {}\nfn f(x: IsCopy(U)) {}",
                "",
            ),
            (
                "fn f(x: IsCopy(Two)) {}",
                "`Two` does not implement `Copy`, which the parameter `T` of `IsCopy` asks for (IsCopy(Two))",
            ),
            ("fn f(x: IsCopy(?u8), y: IsCopy(u8!bool)) {}", ""),
            (
                "fn f(x: IsCopy(?*own u8)) {}",
                "`?*own u8` does not implement `Copy`, which the parameter `T` of `IsCopy` asks for (IsCopy(?*own u8))",
            ),
            ("struct S { a: u16, b: [u8; 2], c: u32 }\nimpl Bits for S {}", ""),
            ("struct S { a: u8, b: u32 }\nimpl Bits for S {}", &not_bits("S")),
            ("struct S { a: bool }\nimpl Bits for S {}", &not_bits("S")),
            (
                "struct S(T: type) { a: T, b: [T; 3] }\nimpl<T: type(Bits)> Bits for S(T) {}",
                "",
            ),
            (
                "struct S(T: type) { a: T }\nimpl<T> Bits for S(T) {}",
                &not_bits("S(T)"),
            ),
            (
                "struct S(T: type) { a: T, b: u8 }\nimpl<T: type(Bits)> Bits for S(T) {}",
                &not_bits("S(T)"),
            ),
            (
                "struct S { a: u8 }\nimpl Bits for S {}\nimpl Drop for S { fn drop(s: &mut S) { } }",
                &not_bits("S"),
            ),
            // A field of a declared type needs an impl of its own.
            (
                "struct A { x: u8 }\nstruct S { a: A }\nimpl Bits for S {}",
                &not_bits("S"),
            ),
            (
                "struct A { x: u8 }\nimpl Bits for A {}\nstruct S { a: A }\nimpl Bits for S {}",
                "",
            ),
            ("raw union U { a: u32, b: [u8; 4] }\nimpl Bits for U {}", ""),
            ("raw union U { a: u32, b: [u8; 5] }\nimpl Bits for U {}", &not_bits("U")),
            (
                "raw union U(T: type) { a: T, b: T }\nimpl<T: type(Bits)> Bits for U(T) {}",
                "",
            ),
            ("struct(u8) P { a: bool, b: u5, c: Four }\nimpl Bits for P {}", ""),
            (
                "struct(u8) P { a: bool, b: u5, c: Two }\nimpl Bits for P {}",
                &not_bits("P"),
            ),
            ("union E { a }\nimpl Bits for E {}", &not_bits("E")),
            // An open union holds any value of its tag's type.
            ("union E { a, _ }\nimpl Bits for E {}", ""),
            (
                "union(u16) E { a, _ }\nimpl Bits for E {}\nstruct S { a: E, b: u16 }\nimpl Bits for S {}",
                "",
            ),
            ("union(u3) E { a, _ }\nimpl Bits for E {}", &not_bits("E")),
            (
                "union(u16) E { a, _ }\nimpl Bits for E {}\nimpl Drop for E { fn drop(e: &mut E) { } }",
                &not_bits("E"),
            ),
            (
                "union(u16) E { a, _ }\nstruct S { a: E, b: u16 }\nimpl Bits for S {}",
                &not_bits("S"),
            ),
            ("union(u16) E { a, _ }\nstruct(u16) P { a: E }\nimpl Bits for P {}", ""),
        ],
    );
}

// rule: 10.5.4
#[test]
fn drop_impls() {
    let with = "struct S(T: type(Ord)) { t: *mut T }\nstruct B(T: type('o), 'o) { t: &'o T }\nraw union R { a: u8 }\nstruct(u8) P { a: u8 }";
    let drop = "{ fn drop(x: &mut Self) { } }";
    let all = |name: &str| {
        format!(
            "`Drop` cannot be implemented here: `{name}` has one for all of its arguments or for none, so the impl has exactly its parameters and bounds (Drop)"
        )
    };
    let shape = "`Drop` cannot be implemented here: only a struct that is not packed, or a tagged union, has a destructor (Drop)";
    each(
        with,
        &[
            (&format!("impl<T: type(Ord)> Drop for S(T) {drop}"), ""),
            (&format!("impl<U: type(Ord)> Drop for S(U) {drop}"), ""),
            (&format!("impl<T: type(Ord, Copy)> Drop for S(T) {drop}"), &all("S")),
            (&format!("impl<T: type(Ord, 'static)> Drop for S(T) {drop}"), &all("S")),
            (
                &format!("impl<T: type(Ord)> Drop for S(T) where T == u8 {drop}"),
                "`T == u8` tells the code nothing that it may rely on, so it is no part of a `where`; check it in a body, by a `comptime if` with an `@error` (T == u8)",
            ),
            (&format!("impl<T: type('o), 'o> Drop for B(T, 'o) {drop}"), ""),
            (&format!("impl<T, 'o> Drop for B(T, 'o) {drop}"), &all("B")),
            (&format!("impl Drop for R {drop}"), shape),
            (&format!("impl Drop for P {drop}"), shape),
            (
                "union U { a: u8, b }\nimpl Drop for U { fn drop(x: Self) { } }",
                "`drop` differs from the one in `Drop`: parameter 1 is `U`, and `&mut U` in the trait (drop)",
            ),
        ],
    );
}

// rule: 6.2.5, 6.2.9
#[test]
fn who_may_write_an_impl() {
    let owners = "only the package that declares a type implements `Copy` for it (Copy)";
    each(
        "struct A {}\nstruct G(T: type) {}",
        &[
            ("impl Eq for A { fn eq(a: &A, b: &A): bool { true } }", ""),
            (
                "impl Mul(A) for f32 { const Output: type = A; fn mul(a: f32, b: A): A { b } }",
                "",
            ),
            (
                "impl<T> Mul(G(T)) for List(T) { const Output: type = u8; fn mul(a: List(T), b: G(T)): u8 { 0 } }",
                "",
            ),
            // `T` is known once the other operand is.
            (
                "impl<T: type(Sized)> Mul(G(T)) for f32 { const Output: type = T; fn mul(a: f32, b: G(T)): T { } }\n\
          struct Same(T: type(Mul(G(u8), Output = u8))) {}\nfn f(x: Same(f32)) {}",
                "",
            ),
            (
                "impl<T: type(Sized)> Mul(G(T)) for f32 { const Output: type = T; fn mul(a: f32, b: G(T)): T { } }\n\
          struct Same(T: type(Mul(G(u8), Output = u16))) {}\nfn f(x: Same(f32)) {}",
                "`f32` does not implement `Mul(G(u8), Output = u16)`, which the parameter `T` of `Same` asks for (Same(f32))",
            ),
            // No package depends on this one, so it may have any impl.
            (
                "impl Add(char) for char { const Output: type = char; fn add(a: char, b: char): char { a } }",
                "",
            ),
            ("impl<T> Copy for List(T) {}", owners),
            ("impl Copy for str {}", owners),
        ],
    );

    // The same for a package that another one depends on.
    let orphan = "`app` depends on this package, so this impl must be in the package that declares `Add`, the type, or a type given to the trait that holds every parameter of the impl";
    let mut fs = MemoryFileSystem::new();
    fs.insert(
        "lib.hxl",
        "pub struct A {}\npub struct G(T: type) {}\n\
         impl Add(A) for char { const Output: type = A; fn add(a: char, b: A): A { b } }\n\
         impl<T> Add(G(T)) for List(T) { const Output: type = u8; fn add(a: List(T), b: G(T)): u8 { 0 } }\n\
         impl Add(char) for char { const Output: type = char; fn add(a: char, b: char): char { a } }",
    );
    fs.insert(
        "app.hxl",
        "struct Adds(T: type(Add(lib::A))) {}\nfn f(x: Adds(char)) {}",
    );
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)], Target::HOST);
    let lib = db.add_package("lib", "lib.hxl").expect("a new name");
    let app = db.add_package("app", "app.hxl").expect("a new name");
    db.add_dependency(app, lib).expect("no cycle");
    let found: Vec<String> = db
        .declaration_diagnostics(lib)
        .iter()
        .map(|error| error.kind.to_string())
        .collect();
    assert_eq!(found, [orphan]);
    assert_eq!(db.declaration_diagnostics(app), []);
}

/// An impl that only one package may have is not seen by the others.
// rule: 6.2.9
#[test]
fn an_orphan_impl_is_seen_by_its_package_alone() {
    let uses = "struct Eqs(T: type(Eq)) {}\nfn f(x: Eqs(char)) {}";
    let mut fs = MemoryFileSystem::new();
    fs.insert(
        "one.hxl",
        format!("{uses}\nimpl Eq for char {{ fn eq(a: &char, b: &char): bool {{ true }} }}"),
    );
    fs.insert("two.hxl", uses);
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)], Target::HOST);
    let one = db.add_package("one", "one.hxl").expect("a new name");
    let two = db.add_package("two", "two.hxl").expect("a new name");
    let error = "`char` does not implement `Eq`, which the parameter `T` of `Eqs` asks for";
    for _ in 0..2 {
        assert_eq!(db.declaration_diagnostics(one), []);
        let found: Vec<String> = db
            .declaration_diagnostics(two)
            .iter()
            .map(|error| error.kind.to_string())
            .collect();
        assert_eq!(found, [error]);
    }
}

// rule: 10.8.2, 10.8.4, 10.8.5, 7.1.1
#[test]
fn origins_in_signatures() {
    let with = "struct Iter(T: type, 'o) { rest: &'o [T] }\npub struct W { pub items: List(u8), secret: u8, at: Iter(u8, 'static), to: &'static W }\nstruct Two('a, 'b) { a: &'a u8, b: &'b u8 }";
    each(
        with,
        &[
            ("fn f(xs: &[u8]): Iter(u8) { }", ""),
            ("fn f<T>(xs: &[T], other: T): &T { }", ""),
            (
                "fn f(a: &u8, b: &u8): &u8 { }",
                "the origin of the result must be written: 2 parameters have one it could be from (&u8)",
            ),
            ("fn f(a: u8): &u8 { }", ""),
            (
                "fn f(a: &u8, b: &'static u8): &u8 { }",
                "the origin of the result must be written: 2 parameters have one it could be from (&u8)",
            ),
            ("fn f(a: &u8, b: &u8): &'a u8 { }", ""),
            ("fn f(a: &u8, b: ?&u8): &'b u8 { }", ""),
            (
                "fn f(a: &u8, b: List(u8)): &'b u8 { }",
                "`'b` names no origin, since that parameter borrows from nothing ('b)",
            ),
            ("struct S { x: &u8 }", "this needs an origin, as in `&'a T` (&u8)"),
            ("struct S { x: *own any(Copy) }", ""),
            (
                "struct S { x: Iter(u8) }",
                "this needs an origin, as in `&'a T` (Iter(u8))",
            ),
            (
                "const NAME: &str = \"hex\";\nstatic S: Iter(u8) = x();\nfn x(): Iter(u8, 'static) { }",
                "",
            ),
            ("pub fn f(w: &mut W): &mut 'w.items List(u8) { }", ""),
            (
                "pub fn f(w: &mut W): &mut 'w.secret u8 { }",
                "the field `secret` is not visible everywhere this declaration is (secret)",
            ),
            ("fn f(w: &mut W): &mut 'w.secret u8 { }", ""),
            ("fn f(w: &mut W): &mut 'w.nope u8 { }", "`W` has no field `nope` (nope)"),
            (
                "fn f(w: &mut W): &'w.to.secret u8 { }",
                "`&'static W` has no field `secret` (secret)",
            ),
            (
                "fn f(w: W): &'w.items u8 { }",
                "`w` is not a reference, so it borrows from no field ('w.items)",
            ),
            (
                "fn f<'o>(w: &'o W): &'o.items u8 { }",
                "`'o` is not named after a parameter, so it has no fields ('o.items)",
            ),
            (
                "fn f<'o>(w: &mut W): &mut 'o u8 where 'w.secret: 'o, 'w.items: 'o { }",
                "",
            ),
            (
                "impl<T, 'o> Iter(T, 'o) { fn a(x: Self, y: &'o u8): &u8 { } fn b(x: &Self): &T { } }",
                "",
            ),
            (
                "fn f(x: Two('static)) {}",
                "`Two` takes 2 origins, and 1 are given; write all of them or none (Two('static))",
            ),
            (
                "fn f(x: Two(u8, 'static)) {}",
                "`Two` takes 2 origins, and 1 are given; write all of them or none (Two(u8, 'static))",
            ),
            (
                "fn f(x: Iter('static, 'static)) {}",
                "`Iter` takes 1 origins, and 2 are given; write all of them or none (Iter('static, 'static))",
            ),
            ("fn f(g: fn(x: &u8): &'x u8, h: fn(&u8): &u8) {}", ""),
            (
                "fn f(g: fn(&u8, &u8): &u8) {}",
                "the origin of the result must be written: 2 parameters have one it could be from (&u8)",
            ),
            (
                "fn f(a: &'b u8, b: &'a u8) {}",
                "the type of this parameter depends on its own origin (&'b u8)",
            ),
            ("fn f<'a: 'xs, N: usize>(xs: &[[u8; N]], y: &'a u8) {}", ""),
            (
                "fn f(x: &any(Iterator(Item = u8), 'x)) {}",
                "the type of this parameter depends on its own origin (&any(Iterator(Item = u8), 'x))",
            ),
        ],
    );
}

/// What a function type says of its own parameters' origins is part of it, and
/// no other origin is.
// rule: 10.10.3, 10.13.6, 10.15.1
#[test]
fn origins_that_types_keep() {
    let mut p = file(
        "fn a(f: fn(x: &u8, y: &u8): &'x u8) {}\nfn b(g: fn(p: &u8, q: &u8): &'p u8) {}\nfn c(f: fn(x: &u8, y: &u8): &'y u8) {}\n\
         fn d(x: &'static u8, y: &u8, f: fn(x: &'static u8): u8, g: fn(x: &u8): u8) {}\n\
         fn e(w: &mut any(Copy)): *own any(Copy) { }\nfn f(w: *own any(Copy, 'static)) {}",
    );
    assert_eq!(p.errors(), [""; 0]);
    let root = p.db.package_items(p.app).root;
    let mut types = |name: &str| {
        let name = p.db.interner.intern(name);
        let def = p.db.module_scope(root).names[&name].def;
        let signature = p.db.signature(def);
        let tys: Vec<TyId> = signature.params.iter().copied().chain([signature.ret]).collect();
        (
            tys.clone(),
            tys.into_iter().map(|ty| p.db.types.erase(ty)).collect::<Vec<_>>(),
        )
    };
    let ((a, a_erased), (b, _), (c, c_erased)) = (types("a"), types("b"), types("c"));
    assert_eq!(a[0], b[0]);
    assert_ne!(a[0], c[0]);
    assert_ne!(a_erased[0], c_erased[0]);
    let (d, d_erased) = types("d");
    assert_ne!(d[0], d[1]);
    assert_eq!(d_erased[0], d_erased[1]);
    assert_ne!(d_erased[2], d_erased[3]);
    // An origin left out of a trait object is filled as any other is.
    let ((e, e_erased), (f, f_erased)) = (types("e"), types("f"));
    assert_ne!(e[1], f[0]);
    assert_eq!(e_erased[1], f_erased[0]);
}

// rule: 10.12.1, 10.12.2, 10.12.6, 10.12.7, 10.12.8
#[test]
fn field_lists() {
    let with = "pub struct W { pub a: u8, b: struct { c: u8 }, r: &'static W }\nunion U { a: u8 }\nstruct G(T: type) { a: T }\ntrait T { fn m(w: &W); }";
    let of = |ty: &str, param: &str| {
        format!("a field list is only for a reference to a declared struct, and this is a `{ty}` ({param})")
    };
    each(
        with,
        &[
            ("fn f(w: &mut W::{a, b.c}, x: &W::{r}) {}", ""),
            ("fn f<T>(w: &mut G(T)::{a}) {}", ""),
            ("impl W { fn f(w: &mut Self::{a}) {} }", ""),
            ("fn f(w: &W::{d}) {}", "`W` has no field `d` (d)"),
            ("fn f(w: &W::{r.a}) {}", "`&'static W` has no field `a` (a)"),
            (
                "pub fn f(w: &W::{a, b}) {}",
                "the field `b` is not visible everywhere this declaration is (b)",
            ),
            ("fn f(w: &U::{a}) {}", &of("&U", "w: &U::{a}")),
            ("fn f<T>(w: &T::{a}) {}", &of("&T", "w: &T::{a}")),
            (
                "impl T for u8 { fn m(w: &W::{a}) {} }",
                "a method of a trait, or of an impl of one, takes no field lists (w: &W::{a})",
            ),
        ],
    );
    let mut p = file("struct W { a: u8, b: struct { c: u8 } }\nfn f(w: &W::{a, b.c}, x: &W) {}\nfn g(w: &W, x: &W) {}");
    let root = p.db.package_items(p.app).root;
    let mut signature = |name: &str| {
        let name = p.db.interner.intern(name);
        let def = p.db.module_scope(root).names[&name].def;
        p.db.signature(def)
    };
    let (f, g) = (signature("f"), signature("g"));
    assert_eq!(f.params, g.params);
    assert_eq!(f.used.iter().map(|paths| paths.len()).collect::<Vec<_>>(), [2, 0]);
}

// rule: 8.3, 8.4.1, 8.7.5, 10.13.8
#[test]
fn trait_objects_and_opaque_types() {
    let with = "trait Draw { fn draw(x: &Self); }\ntrait Big { fn big(x: &Self): Self; }\nstruct D(T: type(Draw)) { t: &'static T }\nstruct B(T: type(Big)) { t: &'static T }\n\
                struct I(T: type(Iterator)) { t: &'static T }\nstruct C(T: type(Ord)) { t: &'static T }";
    each(
        with,
        &[
            (
                "fn f(x: D(any(Draw, 'static)), y: I(any(Iterator(Item = u8), 'static))) {}",
                "",
            ),
            (
                "fn f(x: B(any(Big))) {}",
                "`any(Big)` does not implement `Big`, which the parameter `T` of `B` asks for (B(any(Big)))",
            ),
            (
                "fn f(x: I(any(Iterator))) {}",
                "`any(Iterator)` does not implement `Iterator`, which the parameter `T` of `I` asks for (I(any(Iterator)))",
            ),
            (
                "fn f(x: C(any(Ord))) {}",
                "`any(Ord)` does not implement `Ord`, which the parameter `T` of `C` asks for (C(any(Ord)))",
            ),
            (
                "impl Draw for any { fn draw(x: &Self) { } }",
                "the compiler already implements `Draw` for `any` (Draw)",
            ),
            (
                "impl Big for any { fn big(x: &Self): u8 { } }",
                "`big` differs from the one in `Big`: the result is `u8`, and `any` in the trait (big)",
            ),
            (
                "trait Own { fn both(x: &Self, y: &Self): u8; }\nimpl Own for any { fn both(x: &Self, y: &Self): u8 { } }\nstruct O(T: type(Own)) { t: &'static T }\n\
          fn f(x: O(any(Own))) {}",
                "",
            ),
            ("fn f(xs: &[i32]): some(Iterator(Item = &i32)) { }", ""),
            (
                "fn f(a: &u8, b: &u8): some(Copy) { }",
                "the origin of the result must be written: 2 parameters have one it could be from (some(Copy))",
            ),
            (
                "fn f(x: some(Copy)) {}",
                "`some(...)` is only allowed in the result of a function that has a body (some(Copy))",
            ),
            (
                "struct S { x: some(Copy) }",
                "`some(...)` is only allowed in the result of a function that has a body (some(Copy))",
            ),
            (
                "fn f(x: fn(): some(Copy)) {}",
                "`some(...)` is only allowed in the result of a function that has a body (some(Copy))",
            ),
        ],
    );
}

// rule: 6.1.6
#[test]
fn fixed_constants() {
    let with = "trait Source { const Item: type(Copy); fn next(s: &mut Self): Self::Item; }\ntrait Bytes is type(Source(Item = u8)) {}\ntrait Of(T: type) { const Item: type; }";
    each(
        with,
        &[
            ("fn f(x: &any(Source(Item = u8))) {}", ""),
            (
                "fn f(x: &any(Source(Item = List(u8)))) {}",
                "`List(u8)` does not implement `Copy`, which `Item` is declared with (Source(Item = List(u8)))",
            ),
            (
                "fn f<T: type(Source(Item = u8), Source(Item = u16))>(x: T) {}",
                "`Item` is fixed as `u8` and as `u16` (type(Source(Item = u8), Source(Item = u16)))",
            ),
            (
                "fn f(x: &any(Bytes, Source(Item = u16))) {}",
                "`Item` is fixed as `u8` and as `u16` (any(Bytes, Source(Item = u16)))",
            ),
            ("fn f<T: type(Bytes, Source(Item = u8))>(x: T) {}", ""),
            ("fn f<T: type(Of(u8, Item = u8), Of(u16, Item = u16))>(x: T) {}", ""),
        ],
    );
}

// rule: 6.5, 10.17.9, 10.24.1
#[test]
fn what_the_compiler_implements() {
    let with = "struct Plain {}\nstruct Full { a: u16, b: [u8; 2], c: u32 }\nstruct Ptr { p: *u8 }\nunion(u16) Open { a, _ }\n\
                struct Tree { kids: List(Tree), next: ?*own Tree }\nstruct Link { p: *u8, next: ?*own Link }\n\
                struct IsBits(T: type(Bits)) {}\nstruct IsSend(T: type(Send)) {}\nstruct IsAdd(T: type(Add(T, Output = T))) {}\nstruct IsShl(T: type(Shl(u8))) {}\n\
                struct IsDefault(T: type(Default)) {}\nstruct Looks(T: type(Reflect)) {}";
    let no = |ty: &str, bound: &str, of: &str| {
        format!("`{ty}` does not implement `{bound}`, which the parameter `T` of `{of}` asks for ({of}({ty}))")
    };
    each(
        with,
        &[
            (
                "fn f(a: IsBits(u32), b: IsBits([struct { f32, u32 }; 3]), c: IsBits(simd(u8, 16))) {}",
                "",
            ),
            ("fn f(a: IsBits(Full)) {}", &no("Full", "Bits", "IsBits")),
            ("fn f(a: IsBits(Open)) {}", &no("Open", "Bits", "IsBits")),
            ("impl Bits for Open {}\nfn f(a: IsBits(Open)) {}", ""),
            ("fn f(a: IsBits(bool)) {}", &no("bool", "Bits", "IsBits")),
            ("fn f(a: IsBits(u12)) {}", &no("u12", "Bits", "IsBits")),
            (
                "fn f(a: IsSend(Tree), b: IsSend(&'static Full), c: IsSend(fn(*u8): void), d: IsSend(?u8)) {}",
                "",
            ),
            ("fn f(a: IsSend(Ptr)) {}", &no("Ptr", "Send", "IsSend")),
            ("fn f(a: IsSend(Link)) {}", &no("Link", "Send", "IsSend")),
            ("fn f(a: IsSend(List(Ptr))) {}", &no("List(Ptr)", "Send", "IsSend")),
            (
                "fn f(a: &IsSend(*own any(Send)), b: &IsSend(*own any(Eq, Send))) {}",
                "",
            ),
            (
                "fn f(a: IsSend(*own any(Eq))) {}",
                &no("*own any(Eq)", "Send", "IsSend"),
            ),
            ("fn f(a: IsAdd(u8), b: IsShl(i64)) {}", ""),
            (
                "fn f(a: IsAdd(bool)) {}",
                &no("bool", "Add(bool, Output = bool)", "IsAdd"),
            ),
            ("fn f(a: IsDefault(struct { u8, i12 })) {}", ""),
            (
                "fn f(a: IsDefault(struct { u8, *u8 })) {}",
                &no("struct { u8, *u8 }", "Default", "IsDefault"),
            ),
            (
                "fn f<T: type(Eq)>(a: Looks(Plain), b: Looks(List(Ptr)), c: Looks(T), d: Looks(List(T))) {}",
                "",
            ),
            ("fn f<T>(a: Looks(List(T))) {}", &no("List(T)", "Reflect", "Looks")),
            (
                "impl Reflect for Plain {}",
                "only the compiler implements `Reflect` (Reflect)",
            ),
            ("impl Lane for Plain {}", "only the compiler implements `Lane` (Lane)"),
        ],
    );
}

// rule: 6.5.5, 10.14.4, 10.22.17
#[test]
fn call_traits() {
    let with = "struct IsCall(T: type(fn(u8): bool)) {}\nstruct IsMut(T: type(mut fn(u8): bool)) {}\nstruct IsOnce(T: type(move fn(u8): bool)) {}\n\
                struct IsCopy(T: type(Copy)) {}\nstruct Own {}\nimpl CallMut(struct { u8 }) for Own { const Output: type = bool; fn call_mut(f: &mut Self, args: struct { u8 }): bool { } }";
    let no = |ty: &str, bound: &str, of: &str| {
        format!("`{ty}` does not implement `{bound}`, which the parameter `T` of `{of}` asks for ({of}({ty}))")
    };
    each(
        with,
        &[
            (
                "fn f(a: IsCall(fn(u8): bool), b: IsMut(fn(u8): bool), c: IsOnce(fn(u8): bool)) {}",
                "",
            ),
            (
                "fn f(a: IsCall(fn(u8): u8)) {}",
                &no("fn(u8): u8", "Call(struct { u8 }, Output = bool)", "IsCall"),
            ),
            (
                "fn f(a: IsCall(unsafe fn(u8): bool)) {}",
                &no("unsafe fn(u8): bool", "Call(struct { u8 }, Output = bool)", "IsCall"),
            ),
            (
                "fn f(a: IsOnce(extern \"C\" fn(u8): bool)) {}",
                &no(
                    "extern \"C\" fn(u8): bool",
                    "CallOnce(struct { u8 }, Output = bool)",
                    "IsOnce",
                ),
            ),
            ("fn f(a: IsMut(Own), b: IsOnce(Own)) {}", ""),
            (
                "fn f(a: IsCall(Own)) {}",
                &no("Own", "Call(struct { u8 }, Output = bool)", "IsCall"),
            ),
            (
                "impl CallOnce(struct { u8 }) for Own { const Output: type = bool; fn call_once(f: Self, args: struct { u8 }): bool { } }",
                "the compiler already implements `CallOnce` for `Own` (CallOnce(struct { u8 }))",
            ),
            ("fn f<F: type(fn(u8): bool)>(a: IsMut(F), b: IsOnce(F)) {}", ""),
            (
                "fn f<F: type(move fn(u8): bool)>(a: IsMut(F)) {}",
                &no("F", "CallMut(struct { u8 }, Output = bool)", "IsMut"),
            ),
            // The three share one result, whichever it is read through.
            (
                "fn f<F: type(Call(struct { u8 }))>(a: IsCopy((F as CallOnce(struct { u8 }))::Output)) where F::Output: type(Copy) {}",
                "",
            ),
            (
                "fn f(g: &mut any(mut fn(u8): bool), h: *own any(move fn(&u8): &u8)) {}",
                "",
            ),
            (
                "fn f<F: type(unsafe fn())>() {}",
                "a function type stands for a call trait here, whose calls are safe, so it takes no `unsafe` or `extern` (unsafe fn())",
            ),
        ],
    );
}

// rule: 6.3.4, 6.4.22, 6.5.2, 6.5.3, 6.5.6, 6.5.7, 6.5.11, 6.5.12, 10.3.3
#[test]
fn traits_of_types_with_no_declaration() {
    let with = "struct Eqs(T: type(Eq, Ord)) {}\nstruct Clones(T: type(Clone)) {}\nstruct Copies(T: type(Copy)) {}\n\
                struct Defaults(T: type(Default)) {}\nstruct Threads(T: type(Send, Sync)) {}\nstruct Plain {}\n\
                struct Dup { x: List(u8) }\nimpl Clone for Dup { fn clone(d: &Self): Self { } }";
    let no = |ty: &str, bound: &str, of: &str| {
        format!("`{ty}` does not implement `{bound}`, which the parameter `T` of `{of}` asks for ({of}({ty}))")
    };
    let mut cases: Vec<(String, String)> = Vec::new();
    let compared = [
        "struct { u8, bool, i32, u12, u8, u8, u8, u8, u8, u8, u8, u8 }",
        "struct { x: u8, y: ?u12 }",
        "?struct { u8, ?bool }",
        "union { a: u8, c: struct { u8, i64 } }",
    ];
    for ty in compared {
        let text = format!("fn f(a: Eqs({ty}), c: Copies({ty}), d: Threads({ty})) {{}}");
        cases.push((text, String::new()));
    }
    for ty in [
        "u7",
        "fn(u8): bool",
        "extern \"C\" fn(u8): bool",
        "struct { Dup, u12 }",
        "union { a: Dup, b: u8 }",
    ] {
        cases.push((format!("fn f(a: Clones({ty})) {{}}"), String::new()));
    }
    for ty in ["[f32; 4]", "never", "*mut Plain", "simd(f32, 8)", "&'static Plain"] {
        cases.push((format!("fn f(a: Copies({ty})) {{}}"), String::new()));
    }
    for ty in ["i64", "struct { u8, u16 }", "struct { x: u8, y: struct { i3 } }"] {
        cases.push((format!("fn f(a: Defaults({ty})) {{}}"), String::new()));
    }
    let lacking = [
        ("struct { Plain, u8 }", "Eq", "Eqs"),
        ("union { a: Plain, b: u8 }", "Eq", "Eqs"),
        ("union { a: Plain, b: u8 }", "Clone", "Clones"),
        ("struct { &mut 'static u8 }", "Clone", "Clones"),
        ("&mut 'static u8", "Copy", "Copies"),
        ("union { a: Dup, b }", "Copy", "Copies"),
        ("?Dup", "Copy", "Copies"),
        ("*own u8", "Copy", "Copies"),
        ("Plain", "Copy", "Copies"),
        ("union { a: u8, b: u8 }", "Default", "Defaults"),
        ("union { a: *u8 }", "Send", "Threads"),
    ];
    for (ty, bound, of) in lacking {
        cases.push((format!("fn f(a: {of}({ty})) {{}}"), no(ty, bound, of)));
    }
    let cases: Vec<(&str, &str)> = cases
        .iter()
        .map(|(text, error)| (text.as_str(), error.as_str()))
        .collect();
    each(with, &cases);
}

/// What the compiler implements, `core` cannot (spec 6.2.4).
// rule: 6.2.4, 6.5.12
#[test]
fn an_impl_of_core_conflicts_with_the_compiler() {
    let core = format!("{CORE}\nimpl Clone for i32 {{ fn clone(x: &i32): i32 {{ }} }}");
    let mut db = Db::new(Box::new(MemoryFileSystem::new()), &[("core.hxl", &core)], Target::HOST);
    let found: Vec<String> = db
        .declaration_diagnostics(Db::CORE)
        .iter()
        .map(|error| error.kind.to_string())
        .collect();
    assert_eq!(found, ["the compiler already implements `Clone` for `i32`"]);
}

/// A type with a core union that `core` leaves out is an error, not a panic.
#[test]
fn a_core_without_its_unions() {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", "fn f(x: ?u8): u8!u8 { }");
    let mut db = Db::new(Box::new(fs), &[("core.hxl", "")], Target::HOST);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    let found: Vec<String> = db
        .declaration_diagnostics(app)
        .iter()
        .map(|error| error.kind.to_string())
        .collect();
    assert_eq!(found, ["`core` has no `Option`", "`core` has no `Result`"]);
}

// rule: 5.2.13, 10.22.1, 10.22.2, 10.22.9, 10.22.15, 10.22.16, 10.10.3
#[test]
fn foreign_code() {
    let with = "extern struct Window;\n#[repr(C)] struct Point { x: f32, y: [i32; 2] }\nstruct Loose { x: f32 }\nraw union Any { a: u8, b: Point }\n\
                #[repr(C)] union(i32) Code { ok = 0, bad = -1, _ }\nunion(i32) Tag { ok }\nstruct(u32) Flags { a: bool, b: u31 }\n#[repr(C)] struct Bad { x: u8, y: Loose }";
    let no = |ty: &str| format!("`{ty}` cannot cross to foreign code ({ty})");
    each(
        with,
        &[
            (
                "extern \"C\" { fn open(name: *u8, w: i32): ?*mut Window; fn close(w: *mut Window); static errors: u32; fn log(f: &u8, ...): i32; }",
                "",
            ),
            (
                "extern \"C\" { fn a(p: Point, u: Any, c: Code, f: Flags, w: &Window, cb: ?extern \"C\" fn(i32): void, o: ?&Point, v: ?*void): never; }",
                "",
            ),
            ("extern \"C\" fn go<T>(user: ?*void, code: i32, t: *T): bool { }", ""),
            ("extern \"C\" { fn a(p: Loose); }", &no("Loose")),
            ("extern \"C\" { fn a(p: Bad); }", &no("Bad")),
            ("extern \"C\" { fn a(p: Tag); }", &no("Tag")),
            ("extern \"C\" { fn a(p: &str); }", &no("&str")),
            ("extern \"C\" { fn a(p: &[u8]); }", &no("&[u8]")),
            ("extern \"C\" { fn a(p: ?u8); }", &no("?u8")),
            ("extern \"C\" { fn a(p: *own u8); }", &no("*own u8")),
            ("extern \"C\" { fn a(p: [u8; 4]); }", &no("[u8; 4]")),
            ("extern \"C\" { fn a(p: void); }", &no("void")),
            ("extern \"C\" { fn a(p: u12); }", &no("u12")),
            ("extern \"C\" { fn a(p: fn(u8): u8); }", &no("fn(u8): u8")),
            ("extern \"C\" { fn a(): u8!u8; }", &no("u8!u8")),
            (
                "extern \"C\" { static a: &str; }",
                "`&'static str` cannot cross to foreign code (a)",
            ),
            ("extern \"C\" fn a(x: &str) {}", &no("&str")),
            (
                "fn f(x: extern \"C\" fn(&str): void) {}",
                "`&str` cannot cross to foreign code (extern \"C\" fn(&str): void)",
            ),
            (
                "extern \"C\" { fn a<T>(x: *T); fn b<'o>(x: &'o u8, y: &'o u8): &'o u8; }",
                "a function of an `extern` block has no parameters known at compile time but origins (T)",
            ),
            (
                "extern \"D\" { fn a(); }",
                "`D` is not a calling convention: there is only `C` (\"D\")",
            ),
            (
                "extern \"D\" fn a() {}",
                "`D` is not a calling convention: there is only `C` (\"D\")",
            ),
            (
                "fn f(x: Window) {}",
                "`Window` has no fixed size, so it can only be behind a reference or a raw pointer (Window)",
            ),
            (
                "fn f(x: *own Window) {}",
                "`*own Window` cannot be dropped, since only foreign code knows what a `Window` is (*own Window)",
            ),
            (
                "impl Window { fn show(w: &mut Self) {} }\ntrait X {}\nimpl X for Window {}",
                "",
            ),
            (
                "impl Copy for Window {}",
                "`Window` must also implement `Sized`, which `Copy` requires (Copy)\n    `Window` cannot be `Copy`: what it holds is not known (Copy)",
            ),
            (
                "struct IsSend(T: type(Send)) {}\nfn f(x: IsSend(&mut 'static Window)) {}",
                "`&mut 'static Window` does not implement `Send`, which the parameter `T` of `IsSend` asks for (IsSend(&mut 'static Window))",
            ),
            (
                "struct IsSend(T: type(Send)) {}\nunsafe impl Send for Window {}\nfn f(x: IsSend(&mut 'static Window)) {}",
                "",
            ),
        ],
    );

    let mut p = file(
        "extern struct W;\nextern \"C\" { fn a(x: &u8, ...); }\nunsafe extern \"C\" fn b() {}\nfn c(p: ?*W, f: unsafe extern \"C\" fn(): void, g: extern \"C\" fn(): void) {}",
    );
    assert_eq!(p.errors(), [""; 0]);
    let root = p.db.package_items(p.app).root;
    let mut signature = |name: &str| {
        let name = p.db.interner.intern(name);
        let def = p.db.module_scope(root).names[&name].def;
        p.db.signature(def)
    };
    let (a, b, c) = (signature("a"), signature("b"), signature("c"));
    assert!(a.marks.is_unsafe && a.marks.abi.is_some() && a.variadic);
    assert!(b.marks.is_unsafe && b.marks.abi.is_some() && !b.variadic);
    assert_eq!(c.params[1], c.params[2]);
    assert_eq!(p.db.layout(c.params[0]).map(|layout| layout.size), Ok(8));
}

// rule: 5.3.2, 5.3.8, 5.7.3
#[test]
fn open_unions() {
    check("union(i32) R { ok = 0, bad = 1, _ }", &[]);
    layouts(
        "union(u8) Open { a, _ }\nunion(u3) Few { a, _ }",
        &[
            ("Open", "1/1 [1] tag 1: [0]"),
            ("?Open", "2/1 [1, 1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("Few", "1/1 [1] tag 1: [0] free 0+1: 8 x248"),
            ("u8 is 1..", "1/1 free 0+1: 0 x1"),
            ("?(u8 is 1..)", "1/1 [0, 0] none 0+1: 0"),
            ("u8 is ..10 | 20..", "1/1 free 0+1: 10 x10"),
            ("i8 is -3..5", "1/1 free 0+1: 5 x248"),
            ("i8 is -3..0", "1/1 free 0+1: 0 x253"),
            ("u64 is ..5", "8/8 free 0+8: 5 x18446744073709551611"),
            ("char is 'b'..", "4/4 free 0+4: 0 x98"),
            ("?Few", "1/1 [0, 0] none 0+1: 8 free 0+1: 9 x247"),
        ],
    );
}

// rule: 5.10.1, 5.10.2, 5.10.3, 5.10.13, 5.10.15
#[test]
fn pattern_types() {
    each(
        "const Low: type = u8 is ..10;\nconst Below(N: usize): type = u8 is ..N;\ntrait T {}\nconst TEN: u8 = 10;",
        &[
            (
                "fn f(x: u8 is 1 | TEN.. | 2 + 1..=5, y: char is 'a'.., z: isize is ..0) {}",
                "",
            ),
            ("fn f<N: usize>(x: usize is ..N, y: usize is 2..N * 2 + 1) {}", ""),
            ("fn f(x: u8 is 1..): u8 is 1.. { x }", ""),
            ("fn f(x: u8 is 5..5) {}", "no value is in this range (5..5)"),
            ("fn f(x: u8 is 1 | 9..=3) {}", "no value is in this range (9..=3)"),
            ("fn f(x: u8 is 5..300) {}", "`300` is not a value of `u8` (300)"),
            ("fn f(x: char is 1..2) {}", "`1` is not a value of `char` (1)"),
            ("fn f(x: Below(256)) {}", ""),
            ("fn f(x: Below(257)) {}", "`256` is not a value of `u8` (f)"),
            (
                "fn f(x: f32 is 1..2) {}",
                "`is` with values after it makes a type of an integer type or `char`, and `f32` is neither (f32)",
            ),
            (
                "fn f(x: Low is 1..2) {}",
                "`is` with values after it makes a type of an integer type or `char`, and `u8 is 0..10` is neither (Low)",
            ),
            (
                "impl T for Low {}",
                "an impl is for a type constructor applied to different parameters of the impl, and `u8 is 0..10` is not that (Low)",
            ),
            (
                "union(Low) U { a }",
                "the tag of a union, and a packed struct, is of a plain integer type, and not of `u8 is 0..10` (Low)",
            ),
            (
                "struct(u8) S { a: u7 is 1.., b: bool }",
                "a field of a packed struct is an integer, a `bool`, a declared all-void union, or a packed struct, and `u7 is 1..` is none (a)",
            ),
            (
                "fn f(x: simd(Low, 4)) {}",
                "`u8 is 0..10` cannot be the lane of a vector (Low)",
            ),
            ("extern \"C\" { fn f(x: Low, y: char is 'a'..); }", ""),
        ],
    );
}

// rule: 7.6.6, 10.18.2, 10.18.8
#[test]
fn constants_and_statics() {
    each(
        "struct P { p: *u8 }\nstruct H(N: usize) {}",
        &[
            (
                "static S: P = x;\nconst x: u8 = 0;",
                "a static is shared by every thread, and `P` is not `Sync` (S)",
            ),
            ("#[thread_local] static S: P = x;\nconst x: u8 = 0;", ""),
            ("const A: usize = B + 1;\nconst B: usize = 2;\nfn f(x: H(A)) {}", ""),
            (
                "const A: usize = B + 1;\nconst B: usize = A;\nfn f(x: [u8; A]) {}",
                "`A` depends on itself (A)",
            ),
            (
                "const A: usize = len();\nfn len(): usize { 1 }\nfn f(x: [u8; A]) {}",
                "",
            ),
        ],
    );
}

/// Every declaration that needs its own answer ends.
#[test]
fn cycles_end() {
    each(
        "",
        &[
            (
                "trait T is type(T) {}\ntrait A is type(B) {} trait B is type(A) {}\nstruct S(X: type(A)) {}\nfn f<X: type(B)>(x: S(X)) {}",
                "",
            ),
            (
                "struct S(T: type(X(S(u8)))) {}\ntrait X(T: type) {}",
                "`u8` does not implement `X(S(u8))`, which the parameter `T` of `S` asks for (S(u8))",
            ),
            ("fn f<N: [u8; N]>() {}", "`[u8; N]` depends on itself ([u8; N])"),
            ("trait T { const A: type(Sized, Iterator(Item = Self::A)); }", ""),
        ],
    );
}

/// A type is written with any depth of nesting (spec 1.2).
#[test]
fn deep_types() {
    let depth = 5_000;
    check(&format!("fn f(x: {}u8) {{}}", "?".repeat(depth)), &[]);
    let nested = format!("{}u8{}", "List(".repeat(300), ")".repeat(300));
    check(&format!("fn f(x: {nested}) {{}}"), &[]);
}
