//! Tests of the types of declarations. A test names the rules it covers in a
//! `// rule: <id>` comment, after the language definition.

use std::path::Path;

use super::{
    layout::{Layout, NoLayout, Tag, Unused},
    ty::TyId,
};
use crate::{db::Db, diagnostics::DiagnosticKind, resolve::PackageId, source::MemoryFileSystem};

/// Enough of `core` for the tests, with what the definition gives it.
const CORE: &str = r#"
pub trait Copy { derive {} }
pub trait Discard {}
pub trait Bits {}
pub trait Int {}
pub trait Float {}
pub trait Lane {}
pub unsafe trait Send {}
pub unsafe trait Sync {}
pub trait Drop { fn drop(x: Self); }
pub trait Clone { fn clone(x: &Self): Self; derive { fn clone(x: &Self): Self { } } }
pub trait Default { fn default(): Self; derive { fn default(): Self { } } }
pub trait Eq { fn eq(a: &Self, b: &Self): bool; derive { fn eq(a: &Self, b: &Self): bool { true } } }
pub union Ordering { less, equal, greater }
pub trait Ord is type(Eq) { fn cmp(a: &Self, b: &Self): Ordering; derive { fn cmp(a: &Self, b: &Self): Ordering { .equal } } }
pub trait Hash { fn hash<H: type(Hasher)>(x: &Self, h: &mut H); }
pub trait Hasher { fn finish(h: &Self): u64; }
pub trait Add(Rhs: type(?Discard)) { const Output: type(?Discard); fn add(a: Self, b: Rhs): Self::Output; }
pub trait Mul(Rhs: type(?Discard)) { const Output: type(?Discard); fn mul(a: Self, b: Rhs): Self::Output; }
pub trait Shl(Rhs: type(?Discard)) { const Output: type(?Discard); fn shl(a: Self, b: Rhs): Self::Output; }
pub trait Neg { const Output: type(?Discard); fn neg(a: Self): Self::Output; }
pub trait From(T: type(?Discard)) { fn from(x: T): Self; }
pub trait Iterator { const Item: type(?Discard); fn next(it: &mut Self): ?Self::Item; }
pub trait IntoIterator { const IntoIter: type(Iterator, ?Discard); fn into_iter(x: Self): Self::IntoIter; }
pub trait CallOnce(Args: type(?Discard)) { const Output: type(?Discard); fn call_once(f: Self, args: Args): Self::Output; }
pub trait Call(Args: type(?Discard)) { const Output: type(?Discard); fn call(f: &Self, args: Args): Self::Output; }

impl<T: type(Eq)> Eq for &T { fn eq(a: &Self, b: &Self): bool { true } }
impl<T: type(Ord)> Ord for &T { fn cmp(a: &Self, b: &Self): Ordering { .equal } }
impl Eq for str { fn eq(a: &str, b: &str): bool { true } }

pub struct List(T: type(?Discard)) { buf: *mut [T], len: usize }
impl<T> List(T) { pub fn new(): List(T) { } }
impl<T> Drop for List(T) { fn drop(x: List(T)) { } }
unsafe impl<T: type(Send)> Send for List(T) {}
pub struct Box(T: type(?Discard)) { ptr: *mut T }
impl<T> Drop for Box(T) { fn drop(x: Box(T)) { } }
pub struct UnsafeCell(T: type(?Discard)) { value: T }
pub struct ListIter(T: type, 'o) { rest: &'o [T] }
impl<T, 'o> Iterator for ListIter(T, 'o) {
    const Item: type = &'o T;
    fn next(it: &mut Self): ?Self::Item { null }
}
"#;

struct Program {
    db: Db,
    app: PackageId,
}

fn file(text: &str) -> Program {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", text);
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)]);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    Program { db, app }
}

impl Program {
    /// Every error but those in bodies, which only stand in here, as `message
    /// (source text)`.
    fn errors(&mut self) -> Vec<String> {
        self.errors_in(self.app)
    }

    fn errors_in(&mut self, package: PackageId) -> Vec<String> {
        let mut found = self.db.diagnostics(package);
        found.retain(|error| !matches!(error.kind, DiagnosticKind::Body(_)));
        let text = |error: &crate::diagnostics::Diagnostic| {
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

/// Every type error in the samples of the language definition comes from a
/// name a sample leaves out, which gives none.
#[test]
fn the_samples_of_the_definition() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../hex-syntax/conformance");
    let mut samples = 0;
    for entry in std::fs::read_dir(dir).expect("the samples") {
        let text = std::fs::read_to_string(entry.expect("a file").path()).expect("a text file");
        for case in text.split("//# case: ").skip(1) {
            let (head, body) = case.split_once("//# as: ").expect("what the case is");
            let (form, body) = body.split_once('\n').expect("the text of the case");
            let source = match form.trim() {
                "items" => body.to_string(),
                "statements" => format!("fn sample() {{\n{body}}}\n"),
                _ => continue,
            };
            samples += 1;
            let mut p = file(&source);
            let found = p.db.diagnostics(p.app);
            let error = found.iter().find(|error| matches!(error.kind, DiagnosticKind::Type(_)));
            assert!(error.is_none(), "{}: {}", head.trim(), error.expect("one").kind);
        }
    }
    assert!(samples > 30, "{samples} samples");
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
                "`any` has no fixed size, so it can only be behind a reference or a raw pointer (any)",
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
            ("fn f(x: Box(str)) {}", ""),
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
            ("struct Node { next: ?Box(Self), at: &'static Node }", ""),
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
            ("struct A(T: type) { a: ?Box(A(?T)) }", ""),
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

// rule: 5.5.1, 5.5.3, 5.5.5, 7.6.8, 7.6.10
#[test]
fn computed_and_transparent_types() {
    let with = "struct Pair(A: type, B: type) { a: A, b: B }\nconst Twice(T: type): type = Pair(T, T);\n\
                fn Make(T: type): type { T }\nconst Num = type(Copy, Ord);\ntrait Is(T: type) {}";
    each(
        with,
        &[
            (
                "impl Drop for Pair(u8, u8) { fn drop(x: Self) {} }",
                "an impl is for a type constructor applied to different parameters of the impl, and `Pair(u8, u8)` is not that (Pair(u8, u8))",
            ),
            ("fn f(x: Twice(u8)) {}", ""),
            ("fn f<T>(x: Make(T), y: ?Make(T)) {}", ""),
            (
                "fn f(x: Make(u8)) {}",
                "`Make(u8)` has to run at compile time, which is not supported yet (Make(u8))",
            ),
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
            ("trait T {}\nfn f(x: T) {}", "`T` is not a type (T)"),
            (
                "const Odd = type(Send, 'static);",
                "`?Discard` and origins are only allowed in the bound of a declaration ('static)",
            ),
            (
                "const Odd = type(?Discard);",
                "`?Discard` and origins are only allowed in the bound of a declaration (?Discard)",
            ),
            ("fn f<T: type(u8)>() {}", "`u8` is not a trait (u8)"),
        ],
    );
}

// rule: 5.6.10, 7.1.4, 5.9.1
#[test]
fn bounds_of_arguments() {
    let with = "linear struct Lin {}\nstruct Any(T: type) {}\nstruct Lax(T: type(?Discard)) {}\nstruct Key(T: type(Ord)) {}\nstruct Plain {}";
    each(
        with,
        &[
            ("fn f(x: Any(u8), y: Lax(Lin), z: Key(struct { u8, ?bool })) {}", ""),
            (
                "fn f(x: Any(Lin)) {}",
                "`Lin` does not implement `Discard`, which the parameter `T` of `Any` asks for (Any(Lin))",
            ),
            (
                "fn f(x: Any(?Lin)) {}",
                "`?Lin` does not implement `Discard`, which the parameter `T` of `Any` asks for (Any(?Lin))",
            ),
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
            (
                "fn f<T: type(?Discard)>(x: Any(T)) {}",
                "`T` does not implement `Discard`, which the parameter `T` of `Any` asks for (Any(T))",
            ),
            ("fn f(x: simd(f32, 8), y: simd(bool, 4)) {}", ""),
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
    let mut wrong = String::new();
    for (ty, expected) in cases {
        let mut p = file(&format!("{with}\nfn f(x: {ty}) {{}}"));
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
        Some(Tag::Unused { offset, bytes, null }) => out.push_str(&format!(" null {offset}+{bytes}: {null}")),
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
            ("simd(bool, 16)", "2/2"),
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

// rule: 5.7.2, 5.7.3, 10.17.2
#[test]
fn layouts_of_optionals() {
    layouts(
        "trait X {}\ntrait Y {}\nunion(u8) Full { a: u32, b }\nunion C { red, green }\nraw union R { a: bool }\nstruct(u8) P { a: bool, b: u7 }\n\
         struct Node { value: i32, next: ?Box(Node) }",
        &[
            ("bool", "1/1 free 0+1: 2 x254"),
            ("char", "4/4 free 0+4: 1114112 x4293853184"),
            ("u3", "1/1 free 0+1: 8 x248"),
            ("i3", "1/1 free 0+1: 4 x248"),
            ("u63", "8/8 free 0+8: 9223372036854775808 x9223372036854775808"),
            ("i12", "2/2 free 0+2: 2048 x61440"),
            ("?bool", "1/1 [0] null 0+1: 2 free 0+1: 3 x253"),
            ("??bool", "1/1 [0] null 0+1: 3 free 0+1: 4 x252"),
            ("?char", "4/4 [0] null 0+4: 1114112 free 0+4: 1114113 x4293853183"),
            ("?u8", "2/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("??u8", "2/1 [0] null 0+1: 2 free 0+1: 3 x253"),
            ("?i32", "8/4 [4] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?void", "1/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?&'static u8", "8/8 [0] null 0+8: 0"),
            ("??&'static u8", "16/8 [8] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?*mut u8", "8/8 [0] null 0+8: 0"),
            ("?&'static str", "16/8 [0] null 0+8: 0"),
            ("?&'static [u8]", "16/8 [0] null 0+8: 0"),
            ("&'static any(X, Y)", "24/8 free 0+8: 0 x1"),
            ("&'static any", "16/8 free 0+8: 0 x1"),
            ("?Box(u8)", "8/8 [0] null 0+8: 0"),
            ("Node", "16/8 [8, 0]"),
            ("?C", "4/4 [0] null 0+4: 2 free 0+4: 3 x4294967293"),
            ("?Full", "8/4 [0] null 0+1: 2 free 0+1: 3 x253"),
            (
                "?struct { u32, bool, &'static u8 }",
                "16/8 [0] null 12+1: 2 free 12+1: 3 x253",
            ),
            ("?R", "2/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?P", "2/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?[bool; 2]", "3/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?fn(): void", "8/8 [0] null 0+8: 0"),
            ("?extern \"C\" fn(): void", "8/8 [0] null 0+8: 0"),
            ("??fn(): void", "16/8 [8] tag 1: [0, 1] free 0+1: 2 x254"),
            ("?UnsafeCell(bool)", "2/1 [1] tag 1: [0, 1] free 0+1: 2 x254"),
        ],
    );
}

// rule: 5.6.2, 9.14.3, 12.8.9
#[test]
fn layouts_of_what_a_body_chooses() {
    let mut p = file(
        "trait X {} impl X for u16 {}\nfn a(): some(X) { 1u16 }\nfn b(x: u8, y: u64): some(Call(struct {})) { move || { x; y; } }\n\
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
            (
                "#[repr(C)] fn f() {}",
                "only a struct or a union has a layout for `repr` to set (repr(C))",
            ),
        ],
    );
}

// rule: 5.3.7, 10.17.9
#[test]
fn bits_and_padding() {
    let no = |ty: &str| format!("`{ty}` does not implement `Bits`, which the parameter `T` of `B` asks for (B({ty}))");
    let with = "struct B(T: type(Bits)) {}\n#[repr(C)] struct Gap { a: u8, b: u32, c: u8, d: u16 }\nstruct Set { a: u8, b: u32, c: u8, d: u16 }\n\
                #[repr(align(8))] struct Up { a: u32 }\n#[repr(align(4))] struct Same { a: u32 }\nstruct Len(N: usize) { a: [u8; N], b: u32 }\n\
                struct Wrap(T: type) { x: T }";
    let bad = |ty: &str| (format!("fn f(a: B({ty})) {{}}"), no(ty));
    let good = |text: &str| (text.to_string(), String::new());
    let cases = [
        good("fn f(a: B(Set), b: B(Same), c: B(Len(4)), d: B(struct { u8, u32, u8, u16 })) {}"),
        good("fn f<T: type(Bits)>(a: B(Wrap(T)), b: B([T; 3])) {}"),
        good("fn f<N: usize>(a: B([u32; N]), b: B(struct { [u32; N], u32, u8, u8, u16 })) {}"),
        bad("Gap"),
        bad("Up"),
        bad("Len(3)"),
        bad("struct { u8, u32 }"),
        ("fn f<N: usize>(a: B(Len(N))) {}".to_string(), no("Len(N)")),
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
                "struct(u16) S { low: Low, on: bool, rest: u7 }\nimpl Copy for S {}",
                "the compiler already implements `Copy` for `S` (Copy)",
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
            (
                "linear struct(u8) S { a: u8 }",
                "a packed struct is `Copy`, so it cannot be `linear` (S)",
            ),
            (
                "struct(u8) S { a: u8 }\nimpl Drop for S { fn drop(x: S) {} }",
                "`Drop` cannot be implemented here: `S` is `Copy` (Drop)",
            ),
            ("union(u1) U { a, b }", ""),
            ("union(u1) U { a, b, c }", "`2` is not a value of `u1` (c)"),
        ],
    );
}

// rule: 6.1.2, 6.1.6, 7.4.4, 7.4.5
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
                "struct K(N: usize) where N % 2 == 0 {}\nfn f(x: K(3)) {}",
                "`where N % 2 == 0` has to run at compile time, which is not supported yet (K(3))",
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
                "nothing gives `T` a value: it must be a parameter of the type, or a whole argument of the trait (T)",
            ),
            (
                "impl<T> Y(List(T)) for u8 {}",
                "nothing gives `T` a value: it must be a parameter of the type, or a whole argument of the trait (T)",
            ),
            (
                "impl<T> X for R(T, 'static) {}",
                "an impl holds for every origin, so its header cannot name `'static` or a place (R(T, 'static))",
            ),
            (
                "impl<T, 'a, 'b> X for R(T, 'a) where 'a: 'b {}",
                "nothing gives `'b` a value: it must be a parameter of the type, or a whole argument of the trait ('b)\n    \
          the `where` of an impl cannot mention origins ('a)",
            ),
        ],
    );
}

// rule: 6.2.4, 6.2.5, 6.2.8, 6.5.9, 10.13.10
#[test]
fn which_impls_may_be() {
    let with = "trait X {}\ntrait Y(T: type) {}\nstruct S(T: type) {}\nstruct A {}\nstruct Pair(T: type, U: type) {}";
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
                "this impl must be in the package that declares `Eq` or the type (Eq)",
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
                "impl Discard for A {}",
                "only the compiler implements `Discard` (Discard)",
            ),
            (
                "impl Send for A {}",
                "`Send` is an unsafe trait, so this must be an `unsafe impl` (Send)",
            ),
            (
                "unsafe impl X for A {}",
                "this impl promises nothing, so it takes no `unsafe` (X)",
            ),
            ("impl<T> From(T) for S(T) { fn from(x: T): S(T) { } }", ""),
            (
                "impl<T> From(T) for A { fn from(x: T): A { } }",
                "the compiler already implements `From` for `A` (From(T))",
            ),
            (
                "impl<T, U> From(Pair(T, U)) for Pair(U, T) { fn from(x: Pair(T, U)): Self { } }",
                "the compiler already implements `From` for `Pair(U, T)` (From(Pair(T, U)))",
            ),
        ],
    );
}

// rule: 6.2.3, 6.2.7, 6.1.4, 10.13.1, 10.13.5, 10.13.9
#[test]
fn impls_match_their_trait() {
    let with = "trait Tr(P: type) is type(Copy) {\n const N: usize;\n const D: usize = 3;\n fn a(x: &Self, y: P): ?Self;\n fn b<T: type(Ord)>(x: T, comptime n: u8) {}\n}\n\
                struct A {}\nimpl Copy for A {}\nstruct B {}\ntrait Lend { const Item('o): type; fn next(it: &mut Self): ?Self::Item({it}); }\n\
                trait Q { notrap fn q(a: &Self, b: &Self): &{a} Self; }\ntrait It { fn it(x: &Self): some(Iterator); }";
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
                "impl Lend for B { const Item('a): type = &'a B; fn next(b: &mut B): ?&{b} B { } }",
                "",
            ),
            (
                "impl Lend for B { const Item: type = u8; fn next(b: &mut B): ?u8 { } }",
                "`Item` differs from the one in `Lend`: it has 0 parameters known at compile time, and the trait's has 1 (Item)",
            ),
            ("impl Q for A { notrap fn q(x: &A, y: &A): &{x} A { } }", ""),
            (
                "impl Q for A { fn q(x: &A, y: &A): &{x} A { } }",
                "`q` differs from the one in `Q`: the trait's is `notrap` (q)",
            ),
            (
                "impl Q for A { notrap fn q(x: &A, y: &A): &{x, y} A { } }",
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
                "struct M(T: type) {}\nimpl<T> Iterator for M(T) { const Item: type = T; fn next(m: &mut Self): ?T { } }",
                "",
            ),
        ],
    );
}

// rule: 10.3.3, 10.3.5, 10.3.6, 10.3.7, 10.17.7
#[test]
fn kinds_of_type() {
    let with = "linear struct Fd { n: i32 }\nstruct P { x: f32 }\nimpl Copy for P {}";
    let held = "holds `Fd`, which cannot be discarded; implement `Drop` for";
    each(
        with,
        &[
            (
                "struct S { fd: Fd }",
                &format!("`S` {held} `S` or declare it `linear` (fd)"),
            ),
            (
                "union U { a: u8, b: struct { u8, Fd } }",
                "`U` holds `struct { u8, Fd }`, which cannot be discarded; implement `Drop` for `U` or declare it `linear` (b)",
            ),
            ("linear struct S { fd: Fd }", ""),
            ("struct S { fd: Fd }\nimpl Drop for S { fn drop(s: S) { } }", ""),
            (
                "struct S(T: type) { t: T, fd: Fd }",
                &format!("`S` {held} `S` or declare it `linear` (fd)"),
            ),
            ("struct S(T: type(?Discard)) { t: T }", ""),
            (
                "struct S(I: type(Iterator)) { it: I, at: ?I::Item, all: List(I::Item) }",
                "",
            ),
            ("struct S { x: P, y: [u8; 4], z: &'static u8 }\nimpl Copy for S {}", ""),
            (
                "struct S { x: List(u8) }\nimpl Copy for S {}",
                "`S` cannot be `Copy`: its field `x` is `List(u8)`, which is not (Copy)",
            ),
            (
                "struct S(T: type) { x: T }\nimpl<T> Copy for S(T) {}",
                "`S(T)` cannot be `Copy`: its field `x` is `T`, which is not (Copy)",
            ),
            ("struct S(T: type) { x: T }\nimpl<T: type(Copy)> Copy for S(T) {}", ""),
            (
                "impl Copy for Fd {}",
                "`Fd` cannot be `Copy`: it is declared `linear` (Copy)",
            ),
            (
                "struct S {}\nimpl Copy for S {}\nimpl Drop for S { fn drop(s: S) { } }",
                "`S` cannot be `Copy`: it implements `Drop` (Copy)",
            ),
            (
                "raw union U { a: u8, b: f32 }\nfn f(x: K(U)) {}\nstruct K(T: type(Copy)) {}",
                "",
            ),
            (
                "raw union U { a: u8, b: List(u8) }",
                "`U` holds `List(u8)`, which cannot be discarded; implement `Drop` for `U` or declare it `linear` (b)",
            ),
            (
                "fn f(x: List(Fd), y: ?List(Fd)) {}\nstruct T { x: List(Fd) }",
                "`T` holds `List(Fd)`, which cannot be discarded; implement `Drop` for `T` or declare it `linear` (x)",
            ),
        ],
    );
}

// rule: 10.5.4
#[test]
fn drop_impls() {
    let with = "struct S(T: type(Ord, ?Discard)) { t: *mut T }\nlinear struct L {}\nmod m { pub struct M {} }";
    let drop = "{ fn drop(x: Self) { } }";
    each(
        with,
        &[
            (&format!("impl<T: type(Ord)> Drop for S(T) {drop}"), ""),
            (&format!("impl<T: type(Eq, Ord, ?Discard)> Drop for S(T) {drop}"), ""),
            (
                &format!("impl<T: type(Ord, Copy)> Drop for S(T) {drop}"),
                "`Drop` cannot be implemented here: `S` does not ask for `Copy`, so its destructor cannot (Drop)",
            ),
            (
                &format!("impl Drop for L {drop}"),
                "`Drop` cannot be implemented here: `L` is declared `linear`, so it never ends by itself (Drop)",
            ),
            (
                &format!("impl Drop for m::M {drop}"),
                "`Drop` cannot be implemented here: the impl must be in the module that declares `M` (Drop)",
            ),
        ],
    );
}

// rule: 10.8.2, 10.8.4, 10.8.5, 7.1.1
#[test]
fn origins_in_signatures() {
    let with = "struct Iter(T: type, 'o) { rest: &'o [T] }\npub struct W { pub items: List(u8), secret: u8, at: Iter(u8, 'static) }\nstruct Two('a, 'b) { a: &'a u8, b: &'b u8 }";
    each(
        with,
        &[
            ("fn f(xs: &[u8]): Iter(u8) { }", ""),
            ("fn f<T>(xs: &[T], other: T): &T { }", ""),
            (
                "fn f(a: &u8, b: &u8): &u8 { }",
                "the origin of the result must be written: 2 parameters have one it could be from (&u8)",
            ),
            (
                "fn f(a: u8): &u8 { }",
                "the origin of the result must be written: 0 parameters have one it could be from (&u8)",
            ),
            ("fn f(a: &u8, b: &u8): &{a, b} u8 { }", ""),
            (
                "fn f(a: &u8, b: List(u8)): &{b} u8 { }",
                "`b` borrows from nothing, so it names no origin (b)",
            ),
            ("fn f(a: &&u8): &{*a} u8 { }", ""),
            (
                "fn f(a: u8): &{*a} u8 { }",
                "`a` is not a reference, so `*a` is not a place (*a)",
            ),
            ("struct S { x: &u8 }", "this needs an origin, as in `&'a T` (&u8)"),
            (
                "struct S { x: Iter(u8) }",
                "this needs an origin, as in `&'a T` (Iter(u8))",
            ),
            (
                "const NAME: &str = \"hex\";\nstatic S: Iter(u8) = x();\nfn x(): Iter(u8, 'static) { }",
                "",
            ),
            ("pub fn f(w: &mut W): &mut {w.items} List(u8) { }", ""),
            (
                "pub fn f(w: &mut W): &mut {w.secret} u8 { }",
                "the field `secret` is not visible everywhere this declaration is (secret)",
            ),
            ("fn f(w: &mut W): &mut {w.secret} u8 { }", ""),
            (
                "fn f(w: &mut W): &mut {w.nope} u8 { }",
                "`&mut W` has no field `nope` (nope)",
            ),
            (
                "impl<T, 'o> Iter(T, 'o) { fn a(x: Self, y: &'o u8): &u8 { } fn b(x: &Self): &T { } }",
                "",
            ),
            (
                "impl<T, 'o> Iter(T, 'o) { fn a(x: Self): &u8 { } }",
                "the origin of the result must be written: 0 parameters have one it could be from (&u8)",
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
            ("fn f(g: fn(x: &u8): &{x} u8, h: fn(&u8): &u8) {}", ""),
            (
                "fn f(g: fn(&u8, &u8): &u8) {}",
                "the origin of the result must be written: 2 parameters have one it could be from (&u8)",
            ),
            (
                "fn f(a: &{b} u8, b: &{a} u8) {}",
                "the type of this parameter depends on its own origin (&{b} u8)",
            ),
            ("fn f<'a: {xs}, N: usize>(xs: &[[u8; N]], y: &'a u8) {}", ""),
            (
                "fn f(x: &any(Iterator(Item = u8), {x})) {}",
                "the type of this parameter depends on its own origin (&any(Iterator(Item = u8), {x}))",
            ),
        ],
    );
}

// rule: 10.12.1, 10.12.4, 10.12.5
#[test]
fn views() {
    each(
        "struct W { a: u8, b: struct { c: u8 } }\nunion U { a: u8 }",
        &[
            ("fn f(w: &mut W::{a, b.c}) {}", ""),
            (
                "fn f(w: W::{a}) {}",
                "a view of some fields can only be behind a reference (W::{a})",
            ),
            ("fn f(w: &W::{d}) {}", "`W` has no field `d` (d)"),
            (
                "fn f(w: &U::{a}) {}",
                "a view shows fields of a struct, and `U` is not one (U)",
            ),
            (
                "fn f<T>(w: &T::{a}) {}",
                "a view shows fields of a struct, and `T` is not one (T)",
            ),
            ("fn f(w: &W::{a}, x: &{w.b} u8) {}", "`&W::{a}` has no field `b` (b)"),
        ],
    );
}

// rule: 8.3, 8.4.1, 8.7.5, 10.13.8
#[test]
fn trait_objects_and_opaque_types() {
    let with = "trait Draw { fn draw(x: &Self); }\ntrait Big { fn big(x: &Self): Self; }\nstruct D(T: type(Draw, ?Discard)) { t: &'static T }\nstruct B(T: type(Big)) { t: &'static T }\n\
                struct I(T: type(Iterator)) { t: &'static T }\nstruct C(T: type(Ord)) { t: &'static T }";
    each(
        with,
        &[
            ("fn f(x: D(any(Draw)), y: I(any(Iterator(Item = u8)))) {}", ""),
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
                "impl Draw for any { fn draw(x: &any) { } }",
                "the compiler already implements `Draw` for `any` (Draw)",
            ),
            (
                "impl Big for any { fn big(x: &any): u8 { } }",
                "`big` differs from the one in `Big`: the result is `u8`, and `any` in the trait (big)",
            ),
            (
                "trait Own { fn own(x: &Self, y: &Self): u8; }\nimpl Own for any { fn own(x: &Self, y: &Self): u8 { } }\nstruct O(T: type(Own)) { t: &'static T }\n\
          fn f(x: O(any(Own))) {}",
                "",
            ),
            ("fn f(xs: &[i32]): some(Iterator(Item = &i32)) { }", ""),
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

// rule: 6.5, 10.17.9, 10.24.1
#[test]
fn what_the_compiler_implements() {
    let with = "struct Pad { a: u8, b: u32 }\nstruct Full { a: u16, b: [u8; 2], c: u32 }\nstruct Ptr { p: *u8 }\nunion E { a }\n\
                struct Tree { kids: List(Tree) }\nstruct Has(T: type(?Discard), K: type) {}\n\
                struct IsBits(T: type(Bits)) {}\nstruct IsSend(T: type(Send)) {}\nstruct IsAdd(T: type(Add(T, Output = T))) {}\nstruct IsShl(T: type(Shl(u8))) {}\n\
                struct IsCall(T: type(fn(u8): bool)) {}\nstruct IsSafe(T: type(notrap fn(u8): bool)) {}\nstruct IsFrom(T: type, S: type(From(T))) {}\nstruct IsDefault(T: type(Default)) {}";
    let no = |ty: &str, bound: &str, of: &str| {
        format!("`{ty}` does not implement `{bound}`, which the parameter `T` of `{of}` asks for ({of}({ty}))")
    };
    each(
        with,
        &[
            (
                "fn f(a: IsBits(u32), b: IsBits(Full), c: IsBits([struct { f32, u32 }; 3]), d: IsBits(simd(u8, 16))) {}",
                "",
            ),
            ("fn f(a: IsBits(Pad)) {}", &no("Pad", "Bits", "IsBits")),
            (
                "struct Me { a: Self, b: u8 }\nfn f(a: IsBits(Me)) {}",
                "`Me` holds itself by value, so it has no finite size: `Me` holds `Me` (Me)",
            ),
            ("fn f(a: IsBits(bool)) {}", &no("bool", "Bits", "IsBits")),
            ("fn f(a: IsBits(u12)) {}", &no("u12", "Bits", "IsBits")),
            (
                "fn f(a: IsSend(Tree), b: IsSend(&'static Full), c: IsSend(fn(*u8): void)) {}",
                "",
            ),
            ("fn f(a: IsSend(Ptr)) {}", &no("Ptr", "Send", "IsSend")),
            ("fn f(a: IsSend(List(Ptr))) {}", &no("List(Ptr)", "Send", "IsSend")),
            ("fn f(a: IsAdd(u8), b: IsAdd(f32), c: IsShl(i64)) {}", ""),
            (
                "fn f(a: IsAdd(bool)) {}",
                &no("bool", "Add(bool, Output = bool)", "IsAdd"),
            ),
            ("fn f(a: IsCall(fn(u8): bool), b: IsSafe(notrap fn(u8): bool)) {}", ""),
            (
                "fn f(a: IsCall(fn(u8): u8)) {}",
                &no("fn(u8): u8", "Call(struct { u8 }, Output = bool)", "IsCall"),
            ),
            (
                "fn f(a: IsSafe(fn(u8): bool)) {}",
                &no("fn(u8): bool", "notrap Call(struct { u8 }, Output = bool)", "IsSafe"),
            ),
            (
                "fn f(a: IsFrom(E, E), b: IsFrom(union { a: u8 }, union { b: u8, a: u8 })) {}",
                "",
            ),
            ("fn f<T>(a: IsFrom(T, T)) {}", ""),
            (
                "fn f<T, U>(a: IsFrom(T, U)) {}",
                "`U` does not implement `From(T)`, which the parameter `S` of `IsFrom` asks for (IsFrom(T, U))",
            ),
            (
                "fn f(a: IsFrom(union { a: u8 }, union { b: u8, a: u16 })) {}",
                "`union { b: u8, a: u16 }` does not implement `From(union { a: u8 })`, which the parameter `S` of `IsFrom` asks for \
          (IsFrom(union { a: u8 }, union { b: u8, a: u16 }))",
            ),
            ("fn f(a: IsDefault(struct { ?u8, bool })) {}", ""),
            (
                "fn f(a: IsDefault(struct { ?u8, *u8 })) {}",
                &no("struct { ?u8, *u8 }", "Default", "IsDefault"),
            ),
        ],
    );
}

// rule: 6.3.4, 6.4.22, 6.5.2, 6.5.3, 6.5.6, 6.5.7, 6.5.11, 10.3.3
#[test]
fn traits_of_types_with_no_declaration() {
    let with = "struct Eqs(T: type(Eq, Ord, Hash)) {}\nstruct Clones(T: type(Clone)) {}\nstruct Copies(T: type(Copy)) {}\n\
                struct Defaults(T: type(Default)) {}\nstruct Threads(T: type(Send, Sync)) {}\nstruct Plain {}\n\
                struct Dup { x: List(u8) }\nimpl Clone for Dup { fn clone(d: &Self): Self { } }";
    let no = |ty: &str, bound: &str, of: &str| {
        format!("`{ty}` does not implement `{bound}`, which the parameter `T` of `{of}` asks for ({of}({ty}))")
    };
    let mut cases: Vec<(String, String)> = Vec::new();
    // Every kind of anonymous type, with parts that have every trait.
    let all = [
        "struct { u8, bool, char, i32, u12, f64, u8, u8, u8, u8, u8, u8, u8, u8 }",
        "struct { x: u8, y: ?u12 }",
        "?struct { u8, ?bool }",
        "[struct { a: u8 }; 4]",
        "union { a: u8, b, c: struct { u8, never } }",
        "union { a, b }",
        "void",
        "never",
        "?void",
    ];
    for ty in all {
        let text = format!("fn f(a: Eqs({ty}), b: Clones({ty}), c: Copies({ty}), d: Threads({ty})) {{}}");
        cases.push((text, String::new()));
    }
    let clones = [
        "&'static Plain",
        "*mut Plain",
        "fn(u8): bool",
        "simd(f32, 8)",
        "struct { Dup, u12 }",
        "union { a: Dup, b }",
    ];
    for ty in clones {
        cases.push((format!("fn f(a: Clones({ty})) {{}}"), String::new()));
    }
    for ty in [
        "void",
        "struct { void, ?u8 }",
        "struct { x: u8, y: ?Plain }",
        "[f32; 4]",
        "char",
    ] {
        cases.push((format!("fn f(a: Defaults({ty})) {{}}"), String::new()));
    }
    let lacking = [
        ("struct { Plain, u8 }", "Eq", "Eqs"),
        ("union { a: Plain, b }", "Eq", "Eqs"),
        ("union { a: Plain, b }", "Clone", "Clones"),
        ("&mut 'static u8", "Clone", "Clones"),
        ("struct { &mut 'static u8 }", "Clone", "Clones"),
        ("union { a: Dup, b }", "Copy", "Copies"),
        ("?Dup", "Copy", "Copies"),
        ("union { a, b }", "Default", "Defaults"),
        ("[Plain; 2]", "Default", "Defaults"),
        ("never", "Default", "Defaults"),
        ("union { a: *u8 }", "Send", "Threads"),
    ];
    for (ty, bound, of) in lacking {
        cases.push((format!("fn f(a: {of}({ty})) {{}}"), no(ty, bound, of)));
    }
    cases.push((
        "struct S { x: u8 }\nfn f(a: Clones(S)) {}".to_string(),
        no("S", "Clone", "Clones"),
    ));
    let cases: Vec<(&str, &str)> = cases
        .iter()
        .map(|(text, error)| (text.as_str(), error.as_str()))
        .collect();
    each(with, &cases);
}

// rule: 5.3.2, 6.7.1, 6.7.2, 6.7.4, 6.7.6
#[test]
fn derives() {
    let with = "struct Clones(T: type(Clone)) {}\nstruct Copies(T: type(Copy)) {}\nstruct Defaults(T: type(Default)) {}\n\
                struct Eqs(T: type(Eq)) {}\nstruct Plain {}\ntrait Named { fn name(x: &Self): &str; derive { fn name(x: &Self): &str { \"\" } } }\n\
                trait Bare { fn m(x: &Self); }\ntrait Of(T: type) { fn m(x: &T); }\nunsafe trait Sure {}";
    each(
        with,
        &[
            (
                "#[derive(Copy, Clone)] struct P { x: u8 } fn f(a: Copies(P), b: Clones(P)) {}",
                "",
            ),
            ("#[derive(Default)] union U { a, b: u8 } fn f(a: Defaults(U)) {}", ""),
            ("#[derive(Named)] struct P {} fn f(p: &P): &str { p.name() }", ""),
            (
                "#[derive(Clone)] struct W(T: type) { x: T } fn f(a: Clones(W(u8))) {}",
                "",
            ),
            (
                "#[derive(Clone)] struct W(T: type) { x: T } fn f(a: Clones(W(Plain))) {}",
                "`W(Plain)` does not implement `Clone`, which the parameter `T` of `Clones` asks for (Clones(W(Plain)))",
            ),
            (
                "#[derive(Clone)] struct W(T: type, N: usize, 'o) { x: &'o T, y: [u8; N] } fn f(a: Clones(W(u8, 2, 'static))) {}",
                "",
            ),
            ("#[derive(Copy, Clone, Eq)] union C { a, b } fn f(a: Eqs(C)) {}", ""),
            (
                "#[derive(Ord)] struct P { x: u8 }",
                "`P` must also implement `Eq`, which `Ord` requires (Ord)",
            ),
            (
                "#[derive(Copy)] struct P { x: Box(u8) }",
                "`P` cannot be `Copy`: its field `x` is `Box(u8)`, which is not (Copy)",
            ),
            (
                "#[derive(Clone)] struct P { x: u8 }\nimpl Clone for P { fn clone(x: &P): P { } }",
                "this conflicts with another impl of `Clone` for `P` (Clone)",
            ),
            (
                "#[derive(Bare)] struct P {}",
                "`Bare` has no `derive` block, so it is implemented by an `impl` (Bare)",
            ),
            ("#[derive(Plain)] struct P {}", "`Plain` is not a trait (Plain)"),
            ("#[derive(Nope)] struct P {}", "cannot find `Nope` in this scope (Nope)"),
            (
                "#[derive(Clone)] fn f() {}",
                "only a declared struct or union derives a trait (derive(Clone))",
            ),
            (
                "#[derive(\"x\")] struct P {}",
                "`derive` lists the names of traits (derive(\"x\"))",
            ),
            (
                "trait T(A: type) { derive {} }",
                "a trait with parameters cannot be derived, since `#[derive]` gives no arguments (T)",
            ),
            (
                "unsafe trait T { derive {} }",
                "an unsafe trait cannot be derived: an impl of it is a promise, written `unsafe impl` (T)",
            ),
            ("trait T { fn a(); fn b() {} derive {} }", "`T` also requires `a` (T)"),
            (
                "trait T { fn a(x: u8); derive { fn a(x: u16) {} } }",
                "`a` differs from the one in `T`: parameter 1 is `u16`, and `u8` in the trait (a)",
            ),
            ("trait T { derive { fn a() {} } }", "`T` has no function `a` (a)"),
        ],
    );
}

/// What the compiler implements, `core` cannot (spec 6.2.4).
// rule: 6.2.4, 6.5.11
#[test]
fn an_impl_of_core_conflicts_with_the_compiler() {
    let core = format!("{CORE}\nimpl<T: type(Clone)> Clone for ?T {{ fn clone(x: &?T): ?T {{ }} }}");
    let mut db = Db::new(Box::new(MemoryFileSystem::new()), &[("core.hxl", &core)]);
    let found: Vec<String> = db
        .diagnostics(Db::CORE)
        .iter()
        .filter(|error| !matches!(error.kind, DiagnosticKind::Body(_)))
        .map(|error| error.kind.to_string())
        .collect();
    assert_eq!(found, ["the compiler already implements `Clone` for `?T`"]);
}

// rule: 7.6.6, 10.18.2
#[test]
fn constants_and_statics() {
    each(
        "linear struct L {}\nstruct P { p: *u8 }\nstruct H(N: usize) {}",
        &[
            (
                "static S: P = x;\nconst x: u8 = 0;",
                "a static is shared by every thread, and `P` is not `Sync` (S)",
            ),
            ("const C: L = L {};", "a constant cannot have the linear type `L` (C)"),
            ("const A: usize = B + 1;\nconst B: usize = 2;\nfn f(x: H(A)) {}", ""),
            (
                "const A: usize = B + 1;\nconst B: usize = A;\nfn f(x: [u8; A]) {}",
                "`A` depends on itself (A)",
            ),
            (
                "const A: usize = len();\nfn len(): usize { 1 }\nfn f(x: [u8; A]) {}",
                "`A` has to run at compile time, which is not supported yet (A)",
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
            ("trait T { const A: type(Iterator(Item = Self::A)); }", ""),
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
