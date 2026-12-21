//! Tests for body checking: the types inferred for locals, and the errors
//! reported in function and constant bodies.

use super::super::{
    display,
    test_support::{app, errors, item},
};

/// The type of each local of `fn f` in `src`, by name, in declaration
/// order, after checking `src` without errors.
fn locals(src: &str) -> Vec<(String, String)> {
    let (mut db, app) = app(src);
    let found = errors(src);
    assert_eq!(found, Vec::<String>::new(), "{src}");
    let f = item(&mut db, app, "f");
    let body = db.typed_body(f);
    let res = db.resolve_def(f);
    res.locals
        .iter()
        .enumerate()
        .map(|(index, local)| {
            let id = crate::resolve::LocalId::new(index);
            let local_id = body.root_local(id).expect("every local is declared");
            let ty = body[local_id].ty;
            (db.name(local.name.name).to_string(), display::show(&mut db, ty))
        })
        .collect()
}

/// `locals`, as `name: type` strings, for compact expectations.
fn typed(src: &str) -> Vec<String> {
    locals(src)
        .into_iter()
        .map(|(name, ty)| format!("{name}: {ty}"))
        .collect()
}

#[test]
fn literals_and_inference() {
    assert_eq!(
        typed(
            "fn f() {
                let a = 1;
                let b: u8 = 2;
                let c = 1.5;
                let d = b + 3;
                let e = \"hi\";
                let g = 'x';
                let h: ?int = 5;
                let i = -a;
            }"
        ),
        [
            "a: i64", "b: u8", "c: f64", "d: u8", "e: &str", "g: char", "h: ?i64", "i: i64"
        ]
    );
}

#[test]
fn type_errors() {
    assert_eq!(
        errors("fn f() { let x: int = true; }"),
        ["expected `i64`, found `bool`"]
    );
    assert_eq!(
        errors("fn f() { let x: u8 = 300; }"),
        ["integer literal `300` does not fit in `u8`"]
    );
    assert_eq!(
        errors("fn f() { let x: u8 = -1; }"),
        ["integer literal `-1` does not fit in `u8`"]
    );
    assert_eq!(
        errors("fn f() { let x = null; }"),
        ["cannot infer a type here; add a type annotation"]
    );
    assert_eq!(errors("fn f(): int { 1.5 }"), ["expected `i64`, found `{float}`"]);
    assert_eq!(
        errors("fn f() { let x = int; }"),
        ["`int` is a type, which cannot be used as a value here"]
    );
    // A call through a type names no type, though name resolution leaves
    // such paths to the type checker.
    assert_eq!(
        errors("fn f() { let s: String::new(); }"),
        ["`String::new` is not a type"]
    );
}

#[test]
fn structs_fields_and_unions() {
    let structs = "struct P { x: int, y: int } struct T { int, bool } union U { a: int, none }";
    assert_eq!(
        typed(&format!(
            "{structs} fn f() {{
                let p = P {{ x: 1, y: 2 }};
                let q: P = .{{ x: 3, y: 4 }};
                let a = p.x;
                let t = T {{ 1, true }};
                let b = t.1;
                let u: U = .{{ a: 1 }};
                let n: U = .{{ none }};
            }}"
        )),
        ["p: P", "q: P", "a: i64", "t: T", "b: bool", "u: U", "n: U"]
    );
    assert_eq!(
        errors(&format!("{structs} fn f() {{ let p = P {{ x: 1 }}; }}")),
        ["missing field(s) `y`"]
    );
    assert_eq!(
        errors(&format!("{structs} fn f() {{ let p = P {{ x: 1, y: 2, z: 3 }}; }}")),
        ["no field `z` on `P`"]
    );
    assert_eq!(
        errors(&format!("{structs} fn f() {{ let u: U = .{{ a: 1, none }}; }}")),
        ["a union literal or pattern names exactly one field"]
    );
    assert_eq!(
        typed(&format!(
            "{structs} fn f(u: U, r: &U, o: ?U) {{ let a = u.a; let b = r.a; let c = o?.a; }}"
        )),
        ["u: U", "r: &U", "o: ?U", "a: ?i64", "b: ?i64", "c: ?i64"]
    );
    for body in ["u.a = 1;", "let r = &u.a;", "let r = &mut u.a;"] {
        assert_eq!(
            errors(&format!("{structs} fn f() {{ var u: U = .{{ a: 1 }}; {body} }}")),
            ["a union field cannot be assigned or borrowed; assign a whole variant instead"],
            "{body}"
        );
    }
}

#[test]
fn tuples_without_a_type() {
    // With no type given or expected, positional values make a tuple.
    assert_eq!(
        typed("fn f(o: ?int) { let t = .{ 1, true }; let n = .{ t, o }; let a = n.0.1; }"),
        [
            "o: ?i64",
            "t: struct { i64, bool }",
            "n: struct { struct { i64, bool }, ?i64 }",
            "a: bool"
        ]
    );
    assert_eq!(
        errors("fn f() { let t = .{ nope, 1 }; }"),
        ["cannot find `nope` in this scope"]
    );
    // Named or no values still need a type to fill.
    for body in ["let s = .{ a: 1 };", "let s = .{};"] {
        assert_eq!(
            errors(&format!("fn f() {{ {body} }}")),
            ["cannot infer a type here; add a type annotation"],
            "{body}"
        );
    }
}

#[test]
fn methods_and_generics() {
    let src = "struct P { x: int }
        impl P { fn get(p: &Self): int { p.x } fn make(x: int): P { P { x } } }
        fn max<T: type(Ord)>(a: T, b: T): T { if a < b { b } else { a } }
        fn f() {
            var v = List::new();
            v.push(1);
            let n = v.len();
            let p = P::make(2);
            let g = p.get();
            let m = max(1, 2);
            let s: &[int] = &v;
        }";
    assert_eq!(
        typed(src),
        ["v: List(i64)", "n: i64", "p: P", "g: i64", "m: i64", "s: &[i64]"]
    );
    assert_eq!(
        errors("fn f() { let v = List::new(); v.push(1); }"),
        ["cannot borrow `&mut` an immutable place; declare it with `var`"]
    );
    // The result of a generic call is an associated type, `T::Output`,
    // known once the call's arguments are checked, before the operator on
    // it is.
    assert_eq!(
        errors(
            "fn add<T: type(Add(T))>(a: T, b: T): T::Output { a + b }
             fn f(): int { let x: int = 2; let y = add(x, 3); (add(x, 3) + 1) - (-y) }"
        ),
        [] as [&str; 0]
    );
    // Associated constants: one name in two traits, and an associated type,
    // which is a value only at compile time.
    assert_eq!(
        errors(
            "trait K { const N: int; } trait J { const N: int; } struct S {}
             impl K for S { const N: int = 1; } impl J for S { const N: int = 2; }
             fn f(): int { S::N }"
        ),
        ["`N` on `S` could be the constant of more than one trait; name one as `(S as Trait)::N`"]
    );
    assert_eq!(
        errors("fn f<T: type(Add(T))>(x: T) { let t = T::Output; }"),
        ["`T::Output` is a type, which cannot be used as a value here"]
    );
    // Without the trait named, one type's impls of `Mul(int)` and `Mul(V)`
    // leave `V::Output` open; a trait named must be implemented.
    let mul = "struct V {}
               impl Mul(int) for V { const Output: type = V; fn mul(a: Self, k: int): V { a } }
               impl Mul(V) for V { const Output: type = int; fn mul(a: Self, b: V): int { 0 } }";
    assert_eq!(
        errors(&format!("{mul} fn f(x: V::Output) {{}}")),
        ["`V::Output` could be the associated type of more than one impl; name one as `(V as Trait)::Output`"]
    );
    assert_eq!(
        errors(&format!("{mul} fn f(x: (V as Mul(V))::Output): int {{ x }}")),
        [] as [&str; 0]
    );
    assert_eq!(
        errors(&format!("{mul} fn f(x: (V as Add(V))::Output) {{}}")),
        ["`V` does not implement `Add(V)`"]
    );
    assert_eq!(
        errors(&format!(
            "{mul} trait K {{ const N: int; }} fn f(): int {{ (V as K)::N }}"
        )),
        ["`V` does not implement `K`"]
    );
    // A type given the wrong number of arguments is reported once, and is
    // the error type after that, so its uses report nothing more.
    assert_eq!(
        errors("fn f(): ControlFlow(never) { .{ proceed } }"),
        ["`ControlFlow` takes 2 argument(s) but 1 were given"]
    );
    assert_eq!(
        errors("fn f() { let x: [int; 0 - 1] = []; }"),
        ["an array cannot have -1 elements; its length must be a non-negative `int`"]
    );
    // Types with no size are held only behind references: where a type is
    // written, where a local's type is inferred, and in each instance.
    let no_size =
        |ty: &str| format!("`{ty}` has no size, so it cannot be held by value; put it behind a reference, as `&{ty}`");
    for (src, expected) in [
        ("fn f(x: [int]) {}", no_size("[i64]")),
        ("struct S { s: str } fn f() {}", no_size("str")),
        ("fn f() { let a: [str; 2]; }", no_size("str")),
        ("fn f() { let o: ?any; }", no_size("any")),
        ("fn f(s: &str) { let x = *s; }", no_size("str")),
        (
            "fn f() { let v: List(str) = List::new(); }",
            "`List(str)` holds `str` by value, which has no size; put it behind a reference".to_string(),
        ),
        (
            "fn f(): int { @sizeof(any) }",
            "`any` has no size; `@sizeof`, `@alignof` and `@layout` take a type that can be held by value".to_string(),
        ),
    ] {
        assert_eq!(errors(src), [expected], "{src}");
    }
    assert_eq!(
        errors("fn g<T>(): int { @sizeof(T) } fn f(): int { g<str>() }"),
        [
            "`str` has no size; `@sizeof`, `@alignof` and `@layout` take a type that can be held by value",
            "`g<str>` is used here; the errors in it are reported where they are"
        ]
    );
    // Behind a reference, a generic parameter may stand for one.
    assert_eq!(
        errors("fn id<T>(x: &T): &T { x } fn f(): int { id(\"hi\").len() }"),
        [] as [&str; 0]
    );
    // Something other than a name applied to arguments is no type. Found
    // by the fuzzer.
    assert_eq!(
        errors("struct M {} fn f(): int { let o = .M(1)::id(); 0 }"),
        ["`.M(1)` is not a type"]
    );
    // A unary operator's operand is not given an optional where one is
    // expected. Found by the fuzzer's generated programs.
    assert_eq!(
        errors("fn f(): ?int { let a: ?int = -(if true { 3 } else { 4 }); a }"),
        [] as [&str; 0]
    );
    // A trait's supertraits must be implemented too. Found by the fuzzer.
    assert_eq!(
        errors(
            "trait A { fn a(s: &Self): int; } trait B is type(A) { fn b(s: &Self): int; } struct S {} impl B for S { fn b(s: &Self): int { 1 } }"
        ),
        ["`S` does not implement `A`, which `B` requires"]
    );
    // Only a trait's constant may go without a value. Found by the fuzzer.
    assert_eq!(
        errors("fn f(): int { const N: int; 1 }"),
        ["this constant has no value; only a trait's constant may leave it to the impls"]
    );
    // Generic code that uses itself with ever larger arguments has no last
    // instance; it is stopped at the use that starts the chain (spec 12.8).
    assert_eq!(
        errors("fn f<T>(x: T): int { f(&x) } fn g(): int { f(1) }"),
        [
            "`f` uses itself with ever larger types from here: its types nest more than 64 levels deeper than at this use, past hex's limit"
        ]
    );
    assert_eq!(
        errors("fn f<N: int>(): int { f<N + 1>() } fn g(): int { f<0>() }"),
        [
            "`f` uses itself with ever larger arguments from here: it is nested in itself more than 512 times, past hex's limit"
        ]
    );
    // A chain goes on through the comparisons the compiler writes itself, as
    // for `?T`: growth through them is stopped too. Found in the audit.
    assert_eq!(
        errors(
            "struct W(T: type) { v: T } impl<T: type(Eq)> Eq for W(T) { fn eq(a: &Self, b: &Self): bool { let x: ?W(W(T)) = null; x == x } } fn g(): int { let a = W(int) { v: 1 }; if a == a { 1 } else { 0 } }"
        ),
        [
            "`eq` uses itself with ever larger types from here: its types nest more than 64 levels deeper than at this use, past hex's limit"
        ]
    );
    // The limit is on growth, not on the types written: a deep type written
    // out is passed to generic code as any other.
    let deep = "?".repeat(70);
    assert_eq!(
        errors(&format!(
            "fn id<T>(x: T): T {{ x }} fn g(): int {{ let x: {deep}int = null; let y = id(x); 0 }}"
        )),
        Vec::<String>::new()
    );
    // A value variable is never bound to a value that holds it: one
    // array cannot be both `N` and `N + 1` long.
    assert_eq!(
        errors(
            "fn mk<N: int>(): [int; N] { [0; N] } fn take<N: int>(a: [int; N], b: [int; N + 1]) {} fn g(): int { let y = mk(); take(y, y); 0 }"
        ),
        ["expected `[i64; 1 + _]`, found `[i64; _]`"]
    );
    // A bound with a value argument gives its methods, and a type's impl
    // with one is found for a method call.
    assert_eq!(
        errors(
            "trait X(M: int) { fn name(s: &Self): int; } struct S {} impl X(5) for S { fn name(s: &Self): int { 5 } } fn call<U: type(X(5))>(u: &U): int { u.name() + X::name(u) } fn g(): int { let s = S {}; call(&s) + s.name() }"
        ),
        Vec::<String>::new()
    );
    // Generic recursion that ends is not stopped.
    assert_eq!(
        errors(
            "fn sum<N: int>(): int { comptime if N > 0 { N + sum<N - 1>() } else { 0 } } fn g(): int { sum<100>() }"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        errors("struct P {} fn f(): int { P::NONE }"),
        ["no associated item `NONE` on `P`"]
    );
    assert_eq!(
        errors("fn f() { let v = List::filled(3, String::new()); }"),
        ["`String` does not implement `Copy`"]
    );
    assert_eq!(
        errors("fn max<T: type(Ord)>(a: T, b: T): T { a } fn f() { let m = max(1, true); }"),
        ["expected `{integer}`, found `bool`"]
    );
    // A path that breaks off inside modules is reported by name resolution
    // alone, not again as a type.
    for src in [
        "mod m {} fn f() { m::nope(); }",
        "mod m {} fn f() { m::nope::g(); }",
        "fn f() { package::nope::g(); }",
        "fn f() { nope::g(); }",
    ] {
        assert_eq!(errors(src), [] as [&str; 0], "{src}");
    }
    assert_eq!(
        errors("struct P {} fn f(p: P) { p.nothing(); }"),
        ["no method `nothing` on `P`"]
    );
    assert_eq!(
        errors("struct P {} fn f() { let b = P {} == P {}; }"),
        ["`P` does not implement `Eq`"]
    );
}

#[test]
fn operators_through_traits() {
    assert_eq!(
        typed(
            "struct V { x: f32 }
             impl Mul(f32) for V { const Output: type = V; fn mul(a: Self, b: f32): V { a } }
             fn f(v: V) { let w = v * 2.0; let k = 1 << 3; let b = 1 == 2; }"
        ),
        ["v: V", "w: V", "k: i64", "b: bool"]
    );
    assert_eq!(
        errors("struct V {} fn f(v: V) { let w = v + v; }"),
        ["`V` does not implement `Add(V)`"]
    );
    assert_eq!(errors("fn f(x: u8) { let y = -x; }"), ["`u8` does not implement `Neg`"]);
}

#[test]
fn counted_ranges() {
    assert_eq!(
        typed("fn f(a: u8) { let r = a..+3; let s = 1..+=2; }"),
        ["a: u8", "r: Range(u8)", "s: RangeInclusive(i64)"]
    );
    assert_eq!(errors("fn f() { let r = 1..+true; }").len(), 1);
    assert_eq!(
        errors(
            "struct B {} impl Move for B {}
             impl Add(B) for B { const Output: type = B; fn add(a: Self, b: B): B { a } }
             fn f(a: B, b: B) { let r = a..+b; }"
        ),
        ["the start of a counted range is used twice, so its type must be `Copy`"]
    );
}

#[test]
fn control_flow() {
    assert_eq!(
        typed(
            "fn f(c: bool): int {
                let a = if c { 1 } else { 2 };
                let b = loop { break 3; };
                var i = 0;
                while i < 10 { i += 1; }
                for j in 0..10 {}
                let arr = [1, 2, 3];
                for x in &arr {}
                if c { return a; }
                b
            }"
        ),
        [
            "c: bool",
            "a: i64",
            "b: i64",
            "i: i64",
            "j: i64",
            "arr: [i64; 3]",
            "x: &i64"
        ]
    );
    assert_eq!(
        errors("fn f(c: bool) { let a = if c { 1 }; }"),
        ["expected `void`, found `{integer}`"]
    );
    assert_eq!(
        errors("fn f() { while true { break 1; } }"),
        ["only `loop` can break with a value"]
    );
    assert_eq!(
        errors("fn f() { for x in 5 {} }"),
        ["`{integer}` cannot be iterated by `for`"]
    );
    assert_eq!(errors("fn f(): int { return true; }"), ["expected `i64`, found `bool`"]);
    assert_eq!(
        errors("fn f() { let x = 1; x = 2; }"),
        ["cannot assign to an immutable place; declare it with `var`"]
    );
}

#[test]
fn matches_must_be_exhaustive() {
    let color = "enum Color { Red, Green, Blue }";
    assert_eq!(
        errors(&format!(
            "{color} fn f(c: Color): int {{ match c {{ .Red => 1, .Green => 2 }} }}"
        )),
        ["`match` does not cover `.Blue`"]
    );
    assert!(
        errors(&format!(
            "{color} fn f(c: Color): int {{ match c {{ .Red => 1, _ => 2 }} }}"
        ))
        .is_empty()
    );
    assert_eq!(
        errors("fn f(o: ?int): int { match o { v! => v } }"),
        ["`match` does not cover `null`"]
    );
    assert!(errors("fn f(o: ?int): int { match o { v! => v, null => 0 } }").is_empty());
    assert_eq!(
        errors("fn f(b: bool, o: ?bool): int { match o { true! => 1, null => 0 } }"),
        ["`match` does not cover `false!`"]
    );
    assert_eq!(
        errors("fn f(x: int): int { match x { 1 => 1, 2 => 2 } }"),
        ["`match` does not cover `0`"]
    );
    assert_eq!(
        errors("union U { a: int, b: bool } fn f(u: U): int { match u { .{ a } => a } }"),
        ["`match` does not cover `.{ b: _ }`"]
    );
    assert_eq!(
        errors("fn f(o: ?int) { let v! = o; }"),
        ["this pattern does not match `null`; use `let ... else`, `if let`, or `match`"]
    );
    assert_eq!(
        errors("fn f(xs: [?int; 2]) { for v! in xs {} }"),
        ["this pattern does not match `null`; use `if let` or `match`"]
    );
    assert_eq!(
        errors("fn f(o: ?int): int { let v! = o else { return 0; }; v }"),
        [] as [&str; 0]
    );
    assert_eq!(
        errors("fn f(o: ?int) { let v! = o else { 1 }; }"),
        [
            "the `else` of a `let ... else` must leave, by `return`, `break`, `continue`, or a trap, but its type is `{integer}`"
        ]
    );
}

#[test]
fn try_and_catch() {
    assert_eq!(
        typed("fn f(o: ?int): ?int { let x = try o; let y = o catch 0; x + y }"),
        ["o: ?i64", "x: i64", "y: i64"]
    );
    assert_eq!(
        errors("fn f(o: ?int): int { let x = try o; x }"),
        ["`i64` does not implement `FromResidual(?never)`"]
    );
}

#[test]
fn closures_and_casts() {
    assert_eq!(
        typed(
            "fn f() {
                let add = |a: int, b: int| a + b;
                let s = add(1, 2);
                let double: fn(int): int = |x| x * 2;
                let d = double(4);
                let byte = 300 as u8;
                let real = s as f32;
            }"
        ),
        // A closure's parameters are declared before the `let` that holds it.
        [
            "a: i64",
            "b: i64",
            "add: closure(i64, i64): i64",
            "s: i64",
            "x: i64",
            "double: fn(i64): i64",
            "d: i64",
            "byte: u8",
            "real: f32"
        ]
    );
    assert_eq!(
        errors("fn f() { let c = true as f32; }"),
        ["cannot cast `bool` as `f32`"]
    );
}

#[test]
fn deferred_checking() {
    // A call after the closure decides its parameter's type.
    assert_eq!(
        typed("fn f() { let double = |x| x * 2; let n: int = double(21); }"),
        ["x: i64", "double: closure(i64): i64", "n: i64"]
    );
    // A use after the literal decides its struct.
    assert_eq!(
        typed(
            "struct Point { x: int, y: int }
             fn draw(p: Point) {}
             fn f() { var p = .{ x: 1, y: 2 }; draw(p); let o = .{}; let e: Empty = o; }
             struct Empty {}"
        ),
        ["p: Point", "o: Empty", "e: Empty"]
    );
    // Checking one decides the types another waits on: `b`'s call decides
    // `y`, and `b`'s body then decides `x`.
    assert_eq!(
        typed("fn f() { let a = |x| x + 1; let b = |y| a(y); let n: int = b(2); }"),
        [
            "x: i64",
            "a: closure(i64): i64",
            "y: i64",
            "b: closure(i64): i64",
            "n: i64"
        ]
    );
    // A function type expected later than the closure is written.
    assert_eq!(
        typed("fn apply(g: fn(int): int): int { g(1) } fn f() { let g = |x| x + 1; let n = apply(g); }"),
        ["x: i64", "g: closure(i64): i64", "n: i64"]
    );
    // A use that needs the type before anything decides it.
    assert_eq!(
        errors("fn f() { let double = |x| x * 2; let n = double(21) * 3; }"),
        ["cannot infer a type here; add a type annotation"]
    );
    // The field access cannot wait, and nothing after it decides the
    // literal's type either.
    assert_eq!(
        errors("struct Point { x: int } fn f() { let p = .{ x: 1 }; let n = p.x; }"),
        [
            "cannot infer a type here; add a type annotation",
            "cannot infer a type here; add a type annotation"
        ]
    );
    // Nothing decides the types: the closure is checked as it stands, and
    // the literal needs a type.
    assert_eq!(
        errors("fn f() { let g = |x| x * 2; }"),
        ["cannot infer a type here; add a type annotation"]
    );
}

#[test]
fn closures_for_generic_parameters() {
    // A bound may name an earlier parameter's associated type, and a
    // `Call` bound that leaves `Output` open is called as `F::Output`.
    assert!(
        errors(
            "fn apply<I: type(Iterator), F: type(Call(struct { I::Item }))>(it: I, f: F): ?F::Output {
                var it = it;
                let x = try it.next();
                f(x)
            }"
        )
        .is_empty()
    );
    // A closure passed for a generic parameter takes its types from the
    // parameter's bound, with the receiver's item type known.
    assert_eq!(
        typed(
            "fn f() {
                let m = (0..4).into_iter().map(|x| x * 2);
                let n: int = m.count();
            }"
        ),
        ["x: i64", "m: Mapped(RangeIter(i64), closure(i64): i64)", "n: i64"]
    );
    // Where an optional is expected, a literal fills its value.
    assert_eq!(
        typed("struct P { x: int } fn f() { let p: ?P = .{ x: 1 }; let q: ?struct { int, bool } = .{ 1, true }; }"),
        ["p: ?P", "q: ?struct { i64, bool }"]
    );
}

#[test]
fn defer_cannot_be_left() {
    for (body, what) in [
        ("defer { return; }", "return"),
        ("loop { defer break; }", "break"),
        ("for i in 0..3 { defer { continue; } }", "continue"),
    ] {
        assert_eq!(
            errors(&format!("fn f() {{ {body} }}")),
            [format!("`{what}` cannot leave a `defer`")],
            "{body}"
        );
    }
    assert_eq!(
        errors("fn f(o: ?int): ?int { defer { let _ = try o; } o }"),
        ["`try` cannot leave a `defer`"]
    );
    // Jumps that stay inside the `defer`, and a closure's own `return`.
    assert!(
        errors(
            "fn f() {
                defer {
                    for i in 0..3 { if i == 1 { break; } }
                    let g = || { return 3; };
                    let _ = g();
                }
            }"
        )
        .is_empty()
    );
    // A block given to `defer` must give `void`; an expression's value is
    // dropped.
    assert_eq!(errors("fn f() { defer { 1 } }"), ["expected `void`, found `{integer}`"]);
    assert!(errors("fn g(): int { 1 } fn f() { defer g(); }").is_empty());
}

#[test]
fn copy_needs_copy_elements() {
    assert_eq!(
        errors(
            "fn f() { var a = [List::new(), List::new()]; let b: [List(int); 2] = [List::new(), List::new()]; @copy(&mut a, &b); }"
        ),
        ["`List(i64)` does not implement `Copy`"]
    );
}

#[test]
fn constants() {
    assert!(errors("const A: int = 1; const B = A; fn f(): int { A + B }").is_empty());
    assert_eq!(
        errors("const A = B; const B = A;"),
        ["the type of `A` depends on itself"]
    );
}

#[test]
fn more_ways_to_reach_methods() {
    let src = "trait Show { fn show(s: &Self): int; }
        struct P { x: int }
        impl Show for P { fn show(s: &Self): int { s.x } }
        struct Pair(T: type) { a: T, b: T }
        fn twice(p: &P): int { p.x * 2 }
        fn first<N: int>(a: [int; N]): int { a[0] }
        fn make<T>(): ?T { null }
        fn through<T: type(Show)>(t: &T): int { t.show() }
        fn f(d: &any(Show), o: ?P) {
            let a = d.show();
            let p = P { x: 1 };
            let b = p.show();
            let c = p.twice();
            let pair = Pair { a: 1, b: 2 };
            let n = first([1, 2, 3]);
            let m = make<bool>();
            let t = through(&p);
            let h = @alloc(P { x: 2 });
            let y = o?.x;
            let z = o?.show();
            let w = y or 0;
        }";
    assert_eq!(
        typed(src),
        [
            "d: &any(Show)",
            "o: ?P",
            "a: i64",
            "p: P",
            "b: i64",
            "c: i64",
            "pair: Pair(i64)",
            "n: i64",
            "m: ?bool",
            "t: i64",
            "h: &mut P",
            "y: ?i64",
            "z: ?i64",
            "w: i64"
        ]
    );
}

#[test]
fn patterns_bind_through_references() {
    assert_eq!(
        typed(
            "struct P { x: int, y: bool }
             fn f(p: &P, q: &mut P) {
                 let P { x, y } = p;
                 let .{ x: a, .. } = q;
                 let arr = [1, 2, 3];
                 let s = &arr[0..2];
             }"
        ),
        [
            "p: &P",
            "q: &mut P",
            "x: &i64",
            "y: &bool",
            "a: &mut i64",
            "arr: [i64; 3]",
            "s: &[i64]"
        ]
    );
    assert_eq!(
        errors(
            "union U { v: List(int), n: int }
             fn f(u: &U) { match u { .{ v } => {}, .{ n } => {} } }"
        ),
        [
            "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference"
        ]
    );
    // Through a reference, a payload pattern that binds nothing only tests
    // which field is present, and binding a `Copy` part of a `Move` payload
    // takes nothing away.
    assert_eq!(
        errors(
            "struct S { len: int, items: List(int) }
             union U { v: List(int), s: S, n: int }
             fn f(u: &U): int { match u { .{ v: _ } => 0, .{ s: .{ len, items: _ } } => len, .{ n } => n } }"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(
            "struct S { len: int, items: List(int) }
             union U { s: S, n: int }
             fn f(u: &U) { match u { .{ s: .{ len: _, items } } => {}, .{ n: _ } => {} } }"
        ),
        [
            "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference"
        ]
    );
    // An optional is a union of `null` and its value: through a reference
    // its value is copied, never bound in place, and a `Move` value cannot
    // be taken. `?.` calls a method that borrows the value on a copy, and
    // one that borrows it `&mut` on the value taken out and put back, which
    // needs the optional to be a mutable place.
    assert_eq!(
        errors(
            "fn f(o: &?List(int)): int { match o { v! => v.len(), null => 0 } }
             fn g(o: &?List(int)): int { (*o)?.len() or 0 }
             fn h(o: &mut ?List(int)) { (*o)?.push(1); }
             fn i(o: &?List(int)) { (*o)?.push(1); }
             fn k(o: &?int): int { match o { v! => v, null => 0 } }"
        ),
        [
            "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference",
            "cannot borrow `&mut` a place reached through a shared reference `&`; it needs a `&mut`",
        ]
    );
    // A field read is a by-value match on its variant: through a reference
    // a `Move` payload cannot be taken, and by value it moves the union.
    assert_eq!(
        errors(
            "union U { v: List(int), n: int }
             fn f(u: &U) { let v = u.v; }"
        ),
        [
            "a `Move` payload can only be taken from a union or optional held by value; use `@take` or `@replace` behind a reference"
        ]
    );
    assert_eq!(
        typed(
            "union U { v: List(int), n: int }
             fn f(u: U, r: &U) { let n = r.n; let v = u.v; }"
        ),
        ["u: U", "r: &U", "n: ?i64", "v: ?List(i64)"]
    );
}

#[test]
fn privacy_and_builtins() {
    assert_eq!(
        errors("mod m { pub struct S { a: int } } fn f(s: m::S): int { s.a }"),
        ["`a` is private"]
    );
    assert_eq!(
        errors("fn f() { let x = @nothing(1); }"),
        ["unknown builtin `@nothing`"]
    );
    assert_eq!(
        errors("fn f() { var x = 1; let y = @take(&mut x); }"),
        ["`i64` does not implement `Empty`"]
    );
}

#[test]
fn slices_exist_only_behind_references() {
    assert_eq!(
        errors("fn f(v: [int; 3]) { let s = v[0..1]; }"),
        ["a slice exists only behind a reference; write `&` or `&mut` in front"]
    );
    assert_eq!(
        errors("fn f(v: [int; 3]) { let s = &v[0..1]; let t = &v[..]; }"),
        Vec::<String>::new()
    );
}

#[test]
fn trait_objects_call_only_dynamic_methods() {
    let src = "trait Shape {
                   fn area(s: &Self): int;
                   fn copied(s: &Self): Self;
                   fn scaled<T>(s: &Self, by: T): int;
                   fn unit(): int;
               }
               fn f(s: &any(Shape)): int { s.area() + s.copied().area() + s.scaled(2) + Shape::area(s) }";
    assert_eq!(
        errors(src),
        [
            "`copied` cannot be called on a trait object: it names `Self` outside its receiver",
            "`scaled` cannot be called on a trait object: it has generic or comptime parameters",
        ]
    );
}

#[test]
fn trait_objects_implement_only_whole_traits() {
    let base = "trait Area { fn area(s: &Self): int; }
                trait Shape { fn area(s: &Self): int; fn copied(s: &Self): Self; }
                trait Sized2 { const N: int; fn n(s: &Self): int; }
                trait Same is type(Eq) { fn id(s: &Self): int; }
                fn area<T: type(Area)>(x: &T): int { x.area() }
                fn shape<T: type(Shape)>(x: &T): int { x.area() }
                fn sized<T: type(Sized2)>(x: &T): int { x.n() }
                fn same<T: type(Same)>(x: &T): int { x.id() }";
    assert_eq!(
        errors(&format!("{base} fn f(a: &any(Area)): int {{ area(a) }}")),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(&format!("{base} fn f(a: &any(Shape)): int {{ shape(a) }}")),
        [
            "`any(Shape)` does not implement `Shape`: `copied` cannot be called through it, because it names `Self` outside its receiver"
        ]
    );
    assert_eq!(
        errors(&format!("{base} fn f(a: &any(Sized2)): int {{ sized(a) }}")),
        ["`any(Sized2)` does not implement `Sized2`: it does not fix the associated const `N`"]
    );
    // A trait required by the one asked for counts too.
    assert_eq!(
        errors(&format!("{base} fn f(a: &any(Same)): int {{ same(a) }}")),
        [
            "`any(Same)` does not implement `Same`: `eq` cannot be called through it, because it names `Self` outside its receiver"
        ]
    );
}

#[test]
fn for_finds_its_iterator_by_the_rules() {
    // A reference iterates through `Iterable`, or `IterableMut` behind
    // `&mut`; an iterator is used itself; anything else needs
    // `IntoIterator`.
    assert_eq!(
        errors("fn f() { for x in 5 {} }"),
        ["`{integer}` cannot be iterated by `for`"]
    );
    assert_eq!(
        errors("struct S {} fn f(s: &S) { for x in s {} }"),
        ["`&S` cannot be iterated by `for`"]
    );
    // A `&mut` to an iterator advances it in place; a `&` to one does not
    // iterate.
    assert_eq!(
        errors("fn f(it: &RangeIter(int)) { for x in it {} }"),
        ["`&RangeIter(i64)` cannot be iterated by `for`"]
    );
    assert!(errors("fn f(it: &mut RangeIter(int)) { for x in it {} }").is_empty());
    // Only ranges of integers and `char` count, so a float range does not.
    assert_eq!(
        errors("fn f() { for x in 0.5..2.0 {} }"),
        [
            "`Range(f64)` does not implement `IntoIterator`",
            "`RangeIter(f64)` does not implement `Iterator`"
        ]
    );
    // The pattern takes the iterator's `Item`.
    assert_eq!(
        errors("fn f(m: &Map(int, bool)) { for .{ k, x } in m { let b: bool = *k; } }"),
        ["expected `bool`, found `i64`"]
    );
}

#[test]
fn deref_goes_only_where_the_traits_allow() {
    // `String` has `Deref` but no `DerefMut`, so its `str` is never `&mut`.
    assert_eq!(
        errors("fn f() { var s = String::from(\"ab\"); let m: &mut str = &mut s; }"),
        ["expected `&mut str`, found `&mut String`"]
    );
    assert_eq!(
        errors("fn f() { var s = String::from(\"ab\"); for c in &mut s {} }"),
        ["`&mut String` cannot be iterated by `for`"]
    );
    // A `List`'s target is a slice, never a `str`.
    assert_eq!(
        errors("fn f() { let v = List::from([1]); let x: &str = &v; }"),
        ["expected `&str`, found `&List({integer})`"]
    );
}
