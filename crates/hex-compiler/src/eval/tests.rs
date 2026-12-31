//! Tests of code that runs at compile time. A test names the rules it covers
//! in a `// rule: <id>` comment, after the language definition.

use crate::{
    bodies::tests::{file, file_for},
    eval::Limits,
    resolve::DefKind,
    types::items::ConstKind,
};

/// Each constant and static of `text` has the value given for it.
#[track_caller]
fn gives(text: &str, expected: &[(&str, &str)]) {
    let mut p = file(text);
    let app = p.app;
    let errors = p.errors(app);
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    let mut found: Vec<(String, String)> = Vec::new();
    for def in p.db.package_items(app).defs.clone() {
        let is_value = matches!(p.db.def(def).kind, DefKind::Const | DefKind::Static);
        // Those of a trait are for each type that implements it.
        if is_value
            && p.db.member_args(def).is_empty()
            && let ConstKind::Value { ty, .. } = p.db.const_item(def).kind
        {
            let ty = p.db.types.erase(ty);
            let id = p.db.const_data(def).expect("a constant without an error has a value");
            found.push((p.db.name_of(def), p.db.show_data(id, ty)));
        }
    }
    let mut wrong = String::new();
    for &(name, value) in expected {
        let is = found
            .iter()
            .find(|(own, _)| own == name)
            .map(|(_, value)| value.as_str());
        if is != Some(value) {
            wrong.push_str(&format!(
                "{name} is\n  {}\nnot\n  {value}\n",
                is.unwrap_or("not declared")
            ));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// Each text, after `with`, has the one error beside it.
#[track_caller]
fn fails(with: &str, cases: &[(&str, &str)]) {
    let mut wrong = String::new();
    for &(text, error) in cases {
        let mut p = file(&format!("{with}\n{text}"));
        let app = p.app;
        let found = p.errors(app);
        if found != [error] {
            wrong.push_str(&format!(
                "{text}\n  is\n    {}\n  not\n    {error}\n",
                found.join("\n    ")
            ));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

// rule: 7.6.1, 7.6.6, 9.3.4, 9.3.5, 9.3.6, 13.2.1, 13.2.3
#[test]
fn numbers() {
    gives(
        "
        fn add(a: i32, b: i32): i32 { a + b }
        const SUM: i32 = add(2, 3) * 4;
        const DIVIDED: [i32; 6] = [7 / 2, -7 / 2, 7 % -2, -7 % 2, low() % -1, 7 / -2];
        fn low(): i32 { -2147483648 }
        const SHIFTED: struct { i32, i32, u32, u3 } = .{ -8 >> 1, 1 << 31, 0x80000000 >> 31, 5 << 1 };
        const SATURATED: [i8; 6] = [100 +| 100, -100 -| 100, 100 *| -2, 3 <<| (6 as u8), -3 <<| (6 as u8), 0 <<| (9 as u8)];
        const WRAPPED: [i8; 3] = [100 +% 100, -100 -% 100, 100 *% 3];
        const LARGEST: struct { u64, u64 } = .{ all() *% all(), all() *| all() };
        fn all(): u64 { 18446744073709551615 }
        const BITS: struct { u8, i5, bool } = .{ ~5, ~5 & 15 | 1, true ^ true };
        const FLOATS: [f32; 4] = [16777217 as f32, 1.5 % 1.0, -1.0 / 0.0, 1.0 / 3.0];
        const WIDE: f64 = 1.0 / 3.0;
        ",
        &[
            ("SUM", "20"),
            ("DIVIDED", "[3, -3, 1, -1, 0, -3]"),
            ("SHIFTED", "{-4, -2147483648, 1, 2}"),
            ("SATURATED", "[127, -128, -128, 127, -128, 0]"),
            ("WRAPPED", "[-56, 56, 44]"),
            ("LARGEST", "{1, 18446744073709551615}"),
            ("BITS", "{250, 11, false}"),
            ("FLOATS", "[16777216.0, 0.5, -inf, 0.33333334]"),
            ("WIDE", "0.3333333333333333"),
        ],
    );
}

// rule: 9.5.2, 9.5.3, 9.5.4, 9.5.6, 9.5.7, 9.5.8, 9.5.9, 9.5.14
#[test]
fn casts() {
    gives(
        "
        union(i16) Code { ok = 0, bad = -3, _ }
        union(u8) Color { red = 7, green }
        fn at(x: i32): i32 { x }
        const INTS: struct { u8, i8, i64, u64, u3 } = .{ at(300) as u8, at(200) as i8, at(-1) as i64, at(-1) as u64, at(13) as u3 };
        const FROM_FLOAT: struct { i32, i32, u8, i32 } = .{ -1.9 as i32, 1e20 as i32, -5.0 as u8, (0.0 / 0.0) as i32 };
        const OTHERS: [i32; 5] = [true as i32, 'a' as i32, Color::green as i32, Code::bad as i32, (at(9) as Code) as i32];
        const LETTER: char = 65 as u8 as char;
        ",
        &[
            ("INTS", "{44, -56, -1, 18446744073709551615, 5}"),
            ("FROM_FLOAT", "{-1, 2147483647, 0, 0}"),
            ("OTHERS", "[1, 97, 8, -3, 9]"),
            ("LETTER", "'A'"),
        ],
    );
}

// rule: 5.3.7, 5.7.3, 5.8.1, 5.8.3, 10.17.8, 10.18.1, 10.18.3, 10.18.6
#[test]
fn values_of_each_kind() {
    gives(
        "
        struct Point { x: i32, y: f32 }
        const POINT: Point = Point { x: 1, y: 1.5 };
        const TEXT: &str = \"héllo\";
        const CUT: &str = &TEXT[0..3];
        struct(u8) Packed { a: bool, b: u3, c: i4 }
        fn packed(): Packed { mut x := Packed { a: true, b: 5, c: -3 }; x.b = 2; x }
        const PACKED: Packed = packed();
        const READ: i32 = (PACKED.b as i32) + (PACKED.c as i32);
        fn some<T>(x: T): ?T { x }
        const EMPTY: ??bool = .none;
        const OPTIONS: struct { ?&i32, ?bool, ??bool, ?*own i32, ?void } = .{ .none, true, some(.none), .none, some({}) };
        raw union Word { small: u8, all: u32 }
        const WORD: u32 = unsafe { word().all };
        fn word(): Word { Word { small: 7 } }
        static TABLE: [i32; 3] = [READ, 2, 3];
        const FROM: i32 = TABLE[0] + TABLE[2];
        const PLACE: &'static [i32; 3] = &TABLE;
        const PART: &'static [i32] = &PLACE[1..];
        static LOOP: Node = Node { next: &OTHER, id: 1 };
        static OTHER: Node = Node { next: &LOOP, id: 2 };
        struct Node { next: &'static Node, id: i32 }
        const ROUND: i32 = LOOP.next.next.next.id;
        ",
        &[
            ("POINT", "{x: 1, y: 1.5}"),
            ("TEXT", "\"héllo\""),
            ("CUT", "\"hé\""),
            ("PACKED", "{a: 1, b: 2, c: -3}"),
            ("READ", "-1"),
            ("EMPTY", ".none"),
            ("OPTIONS", "{.none, .some(true), .some(.none), .none, .some}"),
            ("WORD", "7"),
            ("FROM", "2"),
            ("PLACE", "&[-1, 2, 3]"),
            ("PART", "&[2, 3]"),
            ("ROUND", "2"),
        ],
    );
}

// rule: 6.6.3, 8.1.1, 8.3.1, 8.6.2, 10.14.4, 10.14.8, 12.4.1
#[test]
fn calls() {
    gives(
        "
        trait Shape { fn area(s: &Self): i32; fn twice(s: &Self): i32 { s.area() * 2 } }
        struct Square { side: i32 }
        struct Rect { w: i32, h: i32 }
        impl Shape for Square { fn area(s: &Self): i32 { s.side * s.side } }
        impl Shape for Rect { fn area(s: &Self): i32 { s.w * s.h } fn twice(s: &Self): i32 { 7 } }
        fn sum(shapes: &[&any(Shape)]): i32 { mut n := 0; for s in shapes.iter() { n += s.twice() + s.area(); } n }
        const OBJECTS: i32 = sum(&[&Square { side: 3 }, &Rect { w: 2, h: 5 }]);
        fn largest<T: type(Copy, Ord)>(xs: &[T], first: T): T {
            mut most := first;
            for x in xs.iter() { if *x > most { most = *x; } }
            most
        }
        const GENERIC: struct { i32, u8 } = .{ largest(&[1, 5, 3], 0), largest(&[7, 2], 1 as u8) };
        const LARGER: i32 = larger(4, 9);
        trait Sided { const SIDES: i32; const NAME: &'static str = \"shape\"; const TWICE: i32 = Self::SIDES * 2; }
        impl Sided for Square { const SIDES: i32 = 4; }
        impl Sided for Rect { const SIDES: i32 = LARGER; const NAME: &'static str = \"rect\"; }
        fn told<T: type(Sided)>(x: T): struct { i32, i32, &'static str } { .{ T::SIDES, T::TWICE, T::NAME } }
        const TOLD: struct { i32, i32, &str } = told(Square { side: 1 });
        const TOLD2: struct { i32, i32, &str } = told(Rect { w: 1, h: 1 });

        fn apply<F: type(fn(i32): i32)>(f: F, x: i32): i32 { f(f(x)) }
        fn count(): i32 { mut n := 0; mut add := |k| n += k; add(3); add(4); n }
        fn once(): usize { mut s := List::new(); s.push(1); f := || s; g := f(); g.count() }
        fn adder(n: i32): some(fn(i32): i32) { move |x| x + n }
        fn boxed(n: i32): *own any(fn(i32): i32) { alloc(move |x| x * n) }
        fn double(x: i32): i32 { x * 2 }
        const CLOSURES: [i32; 6] = [
            apply(|x| x + 1, 5), count(), once() as i32, adder(10)(5), boxed(3)(4), apply(double, 3),
        ];
        fn by_mut<F: type(mut fn(i32): i32)>(f: &mut F): i32 { f(1) + f(2) }
        fn by_move<F: type(move fn(i32): i32)>(f: F): i32 { f(1) }
        fn by_object(f: &mut any(mut fn(i32): i32)): i32 { f(3) + f(4) }
        fn ways(): [i32; 4] {
            mut n := 0;
            a := by_mut(&mut |x| { n += x; n });
            b := by_object(&mut |x| { n += x; n });
            [a, b, by_move(|x| x + n), by_move(double)]
        }
        const WAYS: [i32; 4] = ways();
        const TABLE: [fn(i32): i32; 2] = [double, |x| x - 1];
        const POINTED: i32 = TABLE[0](4) + TABLE[1](4);
        ",
        &[
            ("OBJECTS", "44"),
            ("GENERIC", "{5, 7}"),
            ("LARGER", "9"),
            ("TOLD", "{4, 8, \"shape\"}"),
            ("TOLD2", "{9, 18, \"rect\"}"),
            ("CLOSURES", "[7, 7, 1, 15, 12, 12]"),
            ("WAYS", "[4, 16, 11, 2]"),
            ("TABLE", "[`app::double`, a call of a `<closure>`]"),
            ("POINTED", "11"),
        ],
    );
}

// rule: 7.6.3, 10.4.9, 10.20.7, 10.20.9, 10.25.3
#[test]
fn heap_and_drops() {
    gives(
        "
        struct Log { items: *mut List(i32), id: i32 }
        impl Drop for Log { fn drop(x: &mut Self) { unsafe { (*x.items).push(x.id); } } }
        union Some { log: Log, none }
        fn order(): [i32; 9] {
            mut seen := List::new();
            p := @raw_mut(seen);
            {
                a := Log { items: p, id: 1 };
                b := Log { items: p, id: 2 };
                c := .{ Log { items: p, id: 3 }, Log { items: p, id: 4 } };
                boxed := alloc(Log { items: p, id: 5 });
                array := [Log { items: p, id: 6 }, Log { items: p, id: 7 }];
                object: *own any(Debugged) = alloc(Log { items: p, id: 8 });
                held := Some { log: Log { items: p, id: 9 } };
                empty: Some = .none;
                discard(b);
            }
            mut out := [0 ** 9];
            for i in 0..9 { out[i as usize] = seen[i]; }
            out
        }
        trait Debugged {}
        impl Debugged for Log {}
        const ORDER: [i32; 9] = order();

        union Tree { leaf: i32, node: struct { *own Tree, *own Tree } }
        fn depth(t: &Tree): i32 {
            match t {
                .{ leaf: _ } => 1,
                .{ node: .{ a, b } } => 1 + larger(depth(&**a), depth(&**b)),
            }
        }
        fn tree(n: i32): Tree {
            if n == 0 { return .{ leaf: 0 }; }
            .{ node: .{ alloc(tree(n - 1)), alloc(tree(0)) } }
        }
        const DEPTH: i32 = depth(&tree(20));

        fn chain(): i32 {
            [1, 2, 3, 4, 5, 6].iter().map(|x| *x * 10).filter(|x| *x > 20).fold(0, |a, b| a + b)
        }
        const CHAIN: i32 = chain();
        fn squares(): List(i32) { (0..50).map(|x| x * x).collect() }
        const SQUARE: i32 = squares()[49];
        const EMPTY: usize = none().count();
        fn none(): List(i32) { List::new() }
        fn doubled(): i32 {
            mut all := squares();
            for x in all.iter_mut() { *x *= 2; }
            all[7]
        }
        const DOUBLED: i32 = doubled();
        ",
        &[
            ("ORDER", "[2, 9, 8, 6, 7, 5, 3, 4, 1]"),
            ("DEPTH", "21"),
            ("CHAIN", "180"),
            ("SQUARE", "2401"),
            ("DOUBLED", "98"),
        ],
    );
}

// rule: 6.5.2, 6.5.3, 6.5.6, 6.5.7, 6.5.12, 7.7.13, 7.7.14, 7.7.41, 11.3.21, 11.3.22, 11.3.23, 11.3.26
#[test]
fn what_the_compiler_implements() {
    gives(
        "
        struct Show(T: type) { x: T }
        impl<T: type(Debug)> Format for Show(T) {
            fn fmt(x: &Self, out: &mut Formatter, spec: &FormatSpec): void!WriteError { T::debug(&x.x, out) }
        }
        fn shows<T: type(Debug)>(x: T, text: &str): bool {
            mut s := String::new();
            _ := write(&mut s, Show { x });
            *s == *text
        }
        fn one(x: i32): i32 { x }
        const NAMED: struct { a: i32, b: struct { u8, bool } } = .{ a: -5, b: .{ 2, true } };
        fn pick(n: i32): union { num: i32, none, pair: struct { bool, i32 } } {
            if n == 0 { .{ num: 5 } } else if n == 1 { .none } else { .{ pair: .{ true, 2 } } }
        }
        const SHOWN: [bool; 9] = [
            shows(.{ 1, true }, \".{ 1, true }\"), shows(NAMED, \".{ a: -5, b: .{ 2, true } }\"),
            shows(-128 as i8, \"-128\"), shows(18446744073709551615 as u64, \"18446744073709551615\"),
            shows(|x: i32| x, \"<closure>\"), shows(one, \"<fn>\"),
            shows(pick(0), \".{ num: 5 }\"), shows(pick(1), \".none\"), shows(pick(2), \".{ pair: .{ true, 2 } }\"),
        ];

        struct Words { all: [u64; 4], used: usize }
        impl Hasher for Words { fn write(h: &mut Self, x: u64) { h.all[h.used] = x; h.used += 1; } fn finish(h: &Self): u64 { 0 } }
        fn hashed<T: type(Hash)>(x: T): [u64; 4] {
            mut h := Words { all: [99 ** 4], used: 0 };
            T::hash(&x, &mut h);
            h.all
        }
        const HASHED: [[u64; 4]; 2] = [hashed(.{ 1, true, -1 }), hashed(pick(2))];

        fn cloned<T: type(Clone)>(x: &T): T { T::clone(x) }
        fn clones(): [i32; 3] {
            mut l := List::new();
            l.push(1);
            t := .{ l, 2, pick(0) };
            mut u := cloned(&t);
            u.0.push(5);
            [u.0.count() as i32, t.0.count() as i32, u.1]
        }
        const CLONES: [i32; 3] = clones();
        fn default_of<T: type(Default)>(): T { T::default() }
        const DEFAULTS: struct { i32, struct { bool, u8 }, ?i32 } = default_of();
        fn cmp<T: type(Ord)>(a: T, b: T): Ordering { T::cmp(&a, &b) }
        const ORDERS: [Ordering; 5] = [
            cmp(1, 2), cmp(.{ 1, true }, .{ 1, false }), cmp(pick(0), pick(1)), cmp(pick(2), pick(2)), cmp(5 as u8, 5),
        ];
        const EQUALS: [bool; 4] = [pick(0) == pick(0), pick(0) < pick(1), pick(2) >= pick(2), pick(2) != pick(1)];
        const PARTS: [bool; 6] = [
            .{ 1, 2.5f32 } == .{ 1, 2.5f32 }, .{ 1, 2 } < .{ 1, 3 }, [1, 2] < [1, 2], [1, 2] <= [1, 2],
            .{ 1, \"ab\" } == .{ 1, \"ab\" }, .{ (0.0f32 / 0.0f32), } == .{ (0.0f32 / 0.0f32), },
        ];
        const SLICES: [bool; 4] = [
            [1, 2, 3][..2] == [1, 2][..], [1, 2, 3][..2] < [1, 2, 0][..], [1, 2, 3][..] < [1, 2][..], [3][..] > [1, 2][..],
        ];
        fn arith<T: type(Add(T, Output = T), Mul(T, Output = T), Shl(u8, Output = T), Copy)>(a: T, b: T): T {
            ((a + b) * b) << 1
        }
        const ARITH: struct { i32, u8 } = .{ arith(2, 3), arith(10, 5) };
        const TAGS: struct { &str, bool } = .{ @tagname(pick(2)), @tag(pick(1)) == .none };
        struct Pair { a: i32, b: i32 }
        fn taken(): i32 { .{ a, b } := @destruct(Pair { a: 3, b: 4 }); a * b }
        const TAKEN: i32 = taken();
        ",
        &[
            ("SHOWN", "[true, true, true, true, true, true, true, true, true]"),
            ("HASHED", "[[1, 1, 18446744073709551615, 99], [2, 1, 2, 99]]"),
            ("CLONES", "[2, 1, 2]"),
            ("DEFAULTS", "{0, {false, 0}, .none}"),
            ("ORDERS", "[.less, .greater, .less, .equal, .equal]"),
            ("EQUALS", "[true, true, true, true]"),
            ("PARTS", "[true, true, false, true, true, false]"),
            ("SLICES", "[true, true, false, true]"),
            ("ARITH", "{30, 150}"),
            ("TAGS", "{\"pair\", true}"),
            ("TAKEN", "12"),
        ],
    );
}

// rule: 4.6.29, 12.5.2
#[test]
fn traps_are_shown_at_the_caller() {
    fails(
        "#[at_caller] fn get(i: usize): i32 { [1][i] }
         #[at_caller] fn next(i: usize): i32 { get(i + 1) }
         #[at_caller] fn stop(x: i32): i32 { @panic(\"no {x}\") }
         fn call(f: fn(usize): i32): i32 { f(1) }
         fn within(): i32 { get(4) }",
        &[
            (
                "const A: i32 = get(2);",
                "the index is 2, and there are 1 elements (get(2))",
            ),
            (
                "const A: i32 = next(2);",
                "the index is 3, and there are 1 elements (next(2))",
            ),
            ("const A: i32 = stop(2);", "panic: no 2 (stop(2))"),
            (
                "const A: i32 = within();",
                "the index is 4, and there are 1 elements, while computing `app::A` (get(4))",
            ),
            // As a value, it has no caller.
            (
                "const A: i32 = call(get);",
                "the index is 1, and there are 1 elements, while computing `app::A` ([1][i])",
            ),
        ],
    );
}

// rule: 12.1.2, 12.1.3, 12.1.4, 12.1.5, 12.1.7, 12.1.8, 13.1.1, 7.7.40
#[test]
fn traps() {
    fails(
        "fn at<T>(x: T): T { x }\nfn none(): ?i32 { .none }",
        &[
            ("const A: i32 = 1 / at(0);", "division by zero (1 / at(0))"),
            ("const A: i32 = 1 % at(0);", "division by zero (1 % at(0))"),
            (
                "const A: i32 = at(-2147483648) / -1;",
                "integer overflow (at(-2147483648) / -1)",
            ),
            ("const A: i8 = -at(-128);", "integer overflow (-at(-128))"),
            ("const A: u8 = 1 << at(8);", "integer overflow (1 << at(8))"),
            ("const A: u8 = 1 << at(-1);", "integer overflow (1 << at(-1))"),
            ("const A: u3 = at(7) + 1;", "integer overflow (at(7) + 1)"),
            (
                "const A: i32 = more(2147483647); fn more(x: i32): i32 { x + 1 }",
                "integer overflow, while computing `app::A` (x + 1)",
            ),
            ("fn f(): i32 { comptime (1 / at(0)) }", "division by zero (1 / at(0))"),
            (
                "const A: i32 = none() catch @panic(\"no value\");",
                "panic: no value (@panic(\"no value\"))",
            ),
            (
                "const A: i32 = [1, 2, 3][at(3)];",
                "the index is 3, and there are 3 elements ([1, 2, 3][at(3)])",
            ),
            (
                "const A: i32 = [1, 2, 3][at(1)..at(4)][0];",
                "the range is 1..4, and there are 3 elements ([1, 2, 3][at(1)..at(4)])",
            ),
            (
                "const A: i32 = [1, 2, 3][less()]; fn less(): i8 { -1 }",
                "the index is negative or too large, and there are 3 elements ([1, 2, 3][less()])",
            ),
            (
                "const A: i32 = [1, 2, 3][less()..][0]; fn less(): i8 { -1 }",
                "a bound of the range is negative or too large, and there are 3 elements ([1, 2, 3][less()..])",
            ),
            (
                "const A: &str = &\"héllo\"[0..at(2)];",
                "a `str` is cut inside a character (\"héllo\"[0..at(2)])",
            ),
            (
                "const A: i32 = @panic(\"no way\");",
                "panic: no way (@panic(\"no way\"))",
            ),
            (
                "const A: i32 = { x := 3; @panic(\"no {x}\") };",
                "panic: no 3 (@panic(\"no {x}\"))",
            ),
            // What fails in `core` is told where the program calls it.
            (
                "const A: i32 = empty()[at(1)]; fn empty(): List(i32) { List::new() }",
                "the index is 1, and there are 0 elements (empty()[at(1)])",
            ),
        ],
    );
}

// rule: 7.6.2, 12.5.2
#[test]
fn limits() {
    fails(
        "",
        &[
            (
                "const A: i32 = f(); fn f(): i32 { loop {} }",
                "this takes more than 10000000 steps to compute, while computing `app::A` (loop {})",
            ),
            (
                "const A: i32 = f(1000); fn f(n: i32): i32 { if n == 0 { 0 } else { f(n - 1) } }",
                "this takes more than 512 calls inside one another, while computing `app::A` (f(n - 1))",
            ),
            (
                "const A: usize = f(); fn f(): usize { xs := [0 as u64 ** 40000000]; xs[0..1].len() }",
                "out of memory (f())",
            ),
        ],
    );
    let text = "const A: ?i32 = f(); fn f(): ?i32 { unsafe { match core::heap::alloc(1 << 40, 8) { _! => 1, .none => .none } } }";
    gives(text, &[("A", ".none")]);
    let mut p = file("const A: i32 = f(); fn f(): i32 { mut n := 0; while n < 100 { n += 1; } n }");
    p.db.set_limits(Limits { steps: 50, ..Limits::default() });
    let app = p.app;
    let error = "this takes more than 50 steps to compute, while computing `app::A` (n += 1)";
    assert_eq!(p.errors(app), [error]);
}

// rule: 7.6.3, 7.6.6, 10.15.9, 10.18.7, 10.18.9
#[test]
fn what_a_constant_cannot_be() {
    fails(
        "use core::ptr;",
        &[
            (
                "const A: List(i32) = f(); fn f(): List(i32) { mut l := List::new(); l.push(1); l }",
                "this value holds a pointer into a heap block that ends when it is computed; `ptr::make_static` keeps one (A)",
            ),
            (
                "const A: struct { *i32, } = f(); fn f(): struct { *i32, } { x := 1; .{ @raw(x), } }",
                "this value holds a pointer to a local, which ends when it is computed (A)",
            ),
            (
                "const A: i32 = f(); fn f(): i32 { A }",
                "the value of `app::A` depends on itself (A)",
            ),
            (
                "const A: usize = f(); fn f(): usize { x := 1; @raw(x) as usize }",
                "an address is not known at compile time, while computing `app::A` (@raw(x) as usize)",
            ),
            (
                "extern \"C\" { fn abs(x: i32): i32; } const A: i32 = unsafe { abs(1) };",
                "`abs` is not written in Hexlang, so it cannot be called at compile time (abs(1))",
            ),
            (
                "struct Cell { c: core::UnsafeCell(i32) } unsafe impl Sync for Cell {}
                static S: Cell = Cell { c: core::UnsafeCell::new(1) }; const A: i32 = f(&S.c);
                fn f(x: &core::UnsafeCell(i32)): i32 { unsafe { *(x as *core::UnsafeCell(i32) as *i32) } }",
                "what `app::S` holds changes at run time, so it cannot be used at compile time, while computing `app::A` \
                 (*(x as *core::UnsafeCell(i32) as *i32))",
            ),
        ],
    );
    // An empty list has no block, and a block can be kept.
    gives(
        "
        const EMPTY: List(i32) = List::new();
        const KEPT: &'static [&'static i32] = kept();
        fn kept(): &'static [&'static i32] {
            unsafe {
                one := (core::heap::alloc(4, 4) catch @panic(\"no value\")) as *mut i32;
                core::ptr::write(one, 5);
                all := (core::heap::alloc(16, 8) catch @panic(\"no value\")) as *mut &'static i32;
                core::ptr::write(all, &*one);
                core::ptr::write(core::ptr::offset_mut(all, 1), &7);
                core::ptr::make_static(all);
                core::ptr::make_static(one);
                &*core::ptr::slice(all, 2)
            }
        }
        ",
        &[("EMPTY", "{data: <pointer>, room: 0, used: 0}"), ("KEPT", "&[&5, &7]")],
    );
}

// rule: 10.15.8, 10.21.6, 10.21.9, 10.21.10, 10.21.14, 10.21.15, 10.25.4
#[test]
fn undefined_behaviour() {
    fails(
        "use core::{heap, ptr};\nfn four(): *mut i32 { (heap::alloc(4, 4) catch @panic(\"no value\")) as *mut i32 }",
        &[
            (
                "const A: i32 = unsafe { *f() }; fn f(): *i32 { x := 1; @raw(x) }",
                "undefined behaviour: a pointer to a local is used after the local ended (*f())",
            ),
            (
                "const A: i32 = unsafe { p := four(); ptr::write(p, 1); heap::free(p as *mut u8, 4, 4); *p };",
                "undefined behaviour: a pointer into a heap block is used after the block was freed (*p)",
            ),
            (
                "const A: void = unsafe { p := four() as *mut u8; heap::free(p, 4, 4); heap::free(p, 4, 4); };",
                "undefined behaviour: a pointer into a heap block is used after the block was freed (heap::free(p, 4, 4))",
            ),
            (
                "const A: void = unsafe { heap::free(four() as *mut u8, 8, 4); };",
                "undefined behaviour: a heap block is freed or resized with another layout than it was made with \
                 (heap::free(four() as *mut u8, 8, 4))",
            ),
            (
                "const A: i32 = unsafe { *four() };",
                "undefined behaviour: a value is read where none was written (*four())",
            ),
            (
                "const A: i32 = f(); fn f(): i32 { xs := [1, 2]; p := @raw(xs) as *u8 as *mut u8;
                unsafe { *(ptr::offset(p, 1) as *i32) } }",
                "undefined behaviour: a pointer that is not aligned to 4 is used, while computing `app::A` \
                 (*(ptr::offset(p, 1) as *i32))",
            ),
            (
                "const A: i32 = unsafe { *ptr::offset(four(), 1) };",
                "undefined behaviour: bytes 4 to 8 are used of a block that has 4 (*ptr::offset(four(), 1))",
            ),
            (
                "const A: i32 = unsafe { *ptr::offset(four(), 2) };",
                "undefined behaviour: a pointer is moved out of its block (ptr::offset(four(), 2))",
            ),
            (
                "const A: i32 = unsafe { *ptr::dangling<i32>() };",
                "undefined behaviour: a pointer that points at nothing is used (*ptr::dangling<i32>())",
            ),
            (
                "const A: bool = unsafe { bitcast(bool, 2 as u8) };",
                "undefined behaviour: 2 is no value of `bool` (bitcast(bool, 2 as u8))",
            ),
            (
                "const A: char = unsafe { bitcast(char, 0xD800 as u32) };",
                "undefined behaviour: 55296 is no value of `char` (bitcast(char, 0xD800 as u32))",
            ),
            (
                "const A: u8 is ..10 = unsafe { core::num::narrow_unchecked<u8 is ..10>(12) };",
                "undefined behaviour: 12 is no value of `u8 is 0..10` (core::num::narrow_unchecked<u8 is ..10>(12))",
            ),
            (
                "const A: i16 is -5..-2 = { x: i16 = -9; p: *i16 = &x; unsafe { *(p as *(i16 is -5..-2)) } };",
                "undefined behaviour: -9 is no value of `i16 is -5..-2` (*(p as *(i16 is -5..-2)))",
            ),
            (
                "const A: Ordering = unsafe { bitcast(Ordering, 9 as u32) };",
                "undefined behaviour: the tag 9 is no value of `Ordering` (A)",
            ),
            (
                "const A: usize = unsafe { bitcast(usize, &1) };",
                "undefined behaviour: bytes of a pointer are read as a number (bitcast(usize, &1))",
            ),
            (
                "static S: i32 = 1; const A: void = unsafe { *(&S as *i32 as *mut i32) = 2; };",
                "undefined behaviour: static data is written to (*(&S as *i32 as *mut i32) = 2)",
            ),
        ],
    );
}

// rule: 6.5.5, 9.6.3, 10.14.4, 10.14.9, 10.14.11
#[test]
fn declared_functions() {
    gives(
        "
        fn double(x: i32): i32 { x * 2 }
        fn half(x: i32): i32 { x / 2 }
        fn id<T>(x: T): T { x }
        fn apply<F: type(fn(i32): i32)>(f: F, x: i32): i32 { f(x) }
        fn size<F>(f: F): usize { sizeof(F) }
        const SIZE: usize = size(double);
        const R: i32 = apply(double, 4);
        const R2: i32 = apply(id, 5);
        const R3: i32 = apply(id<i32>, 6);
        fn table(b: bool): i32 { fs: [fn(i32): i32; 2] = [double, half]; mut f: fn(i32): i32 = double; if b { f = half; } fs[1](8) + f(100) }
        const T: i32 = table(true);
        fn held(): i32 { f := double; p: fn(i32): i32 = f; g := f; (g(1) + p(2)) + f(3) }
        const H: i32 = held();
        struct Button { on_click: ?fn(i32): i32 }
        fn click(b: &Button): i32 { match b.on_click { .none => 0, f! => f(7) } }
        fn ui(): i32 { a := Button { on_click: double }; b := Button { on_click: |x| x + 1 }; c := Button { on_click: .none }; (click(&a) + click(&b)) + click(&c) }
        const UI: i32 = ui();
        trait Area { fn area(x: &Self): i32; fn twice(x: &Self): i32 { Self::area(x) * 2 } }
        struct Sq { s: i32 }
        impl Area for Sq { fn area(x: &Self): i32 { x.s * x.s } }
        fn map1<T, F: type(fn(&T): i32)>(x: &T, f: F): i32 { f(x) }
        fn gen<T: type(Area)>(x: &T): i32 { map1(x, T::twice) + map1(x, T::area) }
        const TR: i32 = gen(&Sq { s: 3 });
        fn obj(o: &any(fn(i32): i32)): i32 { o(20) }
        const O: i32 = obj(&double);
        extern \"C\" fn c_add(x: i32): i32 { x + 1 }
        const C1: i32 = apply(c_add, 1);
        struct Runner(F: type(fn(i32): i32)) { f: F }
        const RUN: usize = sizeof(Runner(fn(i32): i32));
        fn runner(): usize { r := Runner { f: double }; size(r) }
        const RUN0: usize = runner();
        ",
        &[
            ("SIZE", "0"),
            ("R", "8"),
            ("R2", "5"),
            ("R3", "6"),
            ("T", "54"),
            ("H", "12"),
            ("UI", "22"),
            ("TR", "27"),
            ("O", "40"),
            ("C1", "2"),
            ("RUN", "8"),
            ("RUN0", "0"),
        ],
    );
}

// rule: 7.7.43
#[test]
fn notes() {
    let mut p = file(
        "
        const A: i32 = f(3);
        fn f(n: i32): i32 {
            for i in 0..n { note(@fmt(\"at {i}\")); }
            n
        }
        ",
    );
    let app = p.app;
    let shown = [0, 1, 2].map(|i| format!("at {i} (note(@fmt(\"at {{i}}\")))"));
    assert_eq!(p.errors(app), shown);
}

// rule: 8.6.2, 12.3.1, 12.3.2
#[test]
fn type_ids() {
    gives(
        "
        struct Point(T: type) { x: T }
        fn found(x: &any(Reflect, 'static)): i32 {
            if p! := x.cast(Point(i32)) { p.x } else if q! := x.cast(Point(u8)) { q.x as i32 } else { 0 }
        }
        const CASTS: [i32; 3] = [found(&Point { x: 5 }), found(&Point { x: 6 as u8 }), found(&7)];
        ",
        &[("CASTS", "[5, 6, 0]")],
    );
    let mut p = file(
        "
        struct Grid(T: type, N: usize) { x: [T; N] }
        const A: ?&Grid(fn(&i32, u8): &str, 3) = .none;
        const B: ?struct { a: i32, b: List(bool) } = .none;
        const C: ?*mut any(Ord, Eq) = .none;
        ",
    );
    let mut names = Vec::new();
    for def in p.db.package_items(p.app).defs.clone() {
        if let ConstKind::Value { ty, .. } = p.db.const_item(def).kind {
            let ty = p.db.types.erase(ty);
            names.push(p.db.canonical_name(ty));
        }
    }
    let expected = [
        "Option(&app::Grid(fn(&i32, u8): &'0 str, 3))",
        "Option(struct { a: i32, b: List(bool) })",
        "Option(*mut any(Eq, Ord))",
    ];
    assert_eq!(names, expected);
}

// rule: 7.2.5, 7.5.3, 7.5.6, 10.15.4
#[test]
fn branches_that_arguments_decide() {
    gives(
        "
        trait Kinded is type(Reflect) { fn kind(x: &Self): i32 { comptime if Self == i32 { 1 } else if Self == bool { 2 } else { 3 } } }
        impl Kinded for i32 {}
        impl Kinded for bool {}
        impl Kinded for char {}
        const KINDS: [i32; 3] = [1.kind(), true.kind(), 'a'.kind()];

        struct Pair(T: type) { a: T, b: T }
        impl<T: type(Reflect, Copy)> Pair(T) {
            const WIDE: bool = comptime if sizeof(T) > 4 { true } else { false };
            fn one(p: &Self): T { comptime if Self::WIDE { p.a } else { p.b } }
            fn each<F: type(fn(T): i32)>(p: &Self, f: F): i32 {
                g := |x: T|: i32 { comptime if T == i32 { f(x) + 1000 } else { f(x) } };
                g(p.a) + g(p.b)
            }
        }
        const ONE: struct { i32, f64 } = .{ Pair { a: 1, b: 2 }.one(), Pair { a: 1.5, b: 2.5 }.one() };
        const EACH: struct { i32, i32 } = .{ Pair { a: 1, b: 2 }.each(|x| x * 2), Pair { a: 1.5, b: 2.5 }.each(|x| 3) };

        fn count<N: usize>(): i32 { mut n := 0; loop { n += 1; comptime if N == 3 { if n == 30 { break; } } else { break; } } n }
        fn grab<N: usize>(): i32 { loop { x: i32 = 5; comptime if N == 1 { break x; } else { break x * 2; } } }
        const LOOPS: [i32; 4] = [count<3>(), count<4>(), grab<1>(), grab<2>()];

        fn make<T: type(Reflect)>(x: T): some(fn(): i32) { move || comptime if T == i32 { x } else { 0 } }
        const MADE: [i32; 2] = [make(7)(), make(true)()];

        fn late<T: type(Reflect)>(): i32 { x: i32; comptime if T == i32 { x = 4; } else { x = 5; } x }
        const LATE: [i32; 2] = [late<i32>(), late<u8>()];

        fn fact<N: i32>(): i32 { comptime if N == 0 { 1 } else { N * fact<(N - 1)>() } }
        const FACT: i32 = fact<5>();

        union Shape { round: f32, square: struct { w: i32, h: i32 }, none }
        fn shape(n: i32): Shape {
            if n == 0 { .none } else if n == 1 { .{ round: 2.5 } } else { .{ square: .{ w: n - 1, h: 7 } } }
        }
        fn area<S: i32>(): i32 {
            comptime match shape(S) {
                .{ square: s } if s.w > 1 => s.w * s.h,
                .{ square: _ } => 1,
                .{ round: r } => comptime (r as i32),
                .none => 0,
            }
        }
        const AREAS: [i32; 4] = [area<0>(), area<1>(), area<2>(), area<4>()];
        const PICKED: [i32; 2] = [comptime match \"ab\" { \"cd\" => 1, \"ab\" => 2, _ => 3 }, comptime match 7 { 1 | 2 => 1, n => n * 2 }];

        fn try_it<T: type(Reflect)>(x: T): i32!u8 {
            comptime if T == i32 { y: i32!u8 = .{ err: 3 }; return (try y) + x; } else { 9 }
        }
        const TRIED: [i32; 2] = [try_it(1) catch |e| e as i32, try_it(true) catch 0];

        fn total<T: type(Reflect)>(xs: &[T]): i32 {
            mut sum := 0;
            for x in xs.iter() {
                comptime if T == i32 { if *x == 2 { continue; } sum += *x; } else { sum += 1; if sum == 2 { break; } }
            }
            sum
        }
        const TOTALS: [i32; 2] = [total(&[1, 2, 3]), total(&[true, false, true])];

        fn len<T: type(Reflect)>(x: &T): usize { comptime if T == str { x.len() } else { 0 } }
        const LENGTHS: [usize; 2] = [len(\"hello\"), len(&1)];
        fn has<T: type(Reflect)>(x: T): [bool; 3] { comptime [T is type(Copy), T is type(Add(T, Output = T)), T is type(Add(T, Output = bool))] }
        const IS: [[bool; 3]; 2] = [has(1), has(alloc(1))];
        fn end<T: type(Reflect)>(x: T): i32 { comptime if T == *own i32 { y := x; *y } else { z := alloc(x); 0 } }
        const ENDED: [i32; 2] = [end(alloc(3)), end(2)];
        ",
        &[
            ("KINDS", "[1, 2, 3]"),
            ("ONE", "{2, 1.5}"),
            ("EACH", "{2006, 6}"),
            ("LOOPS", "[30, 1, 5, 10]"),
            ("MADE", "[7, 0]"),
            ("LATE", "[4, 5]"),
            ("FACT", "120"),
            ("AREAS", "[0, 2, 1, 21]"),
            ("PICKED", "[2, 14]"),
            ("TRIED", "[3, 9]"),
            ("TOTALS", "[4, 2]"),
            ("LENGTHS", "[5, 0]"),
            ("IS", "[[true, true, false], [false, false, false]]"),
            ("ENDED", "[3, 0]"),
        ],
    );
}

// rule: 7.5.3, 10.22.11
#[test]
fn types_that_the_target_decides() {
    use crate::target::{Arch, Os, Target};
    let text = "
        use core::c;
        const Word: type = comptime if 1 == 2 { u16 } else if 2 == 2 { u32 } else { u64 };
        const SIZES: [usize; 3] = [sizeof(Word), sizeof(c::long), sizeof(c::ulong)];
        const LEAST: c::char = c::char::MIN;
    ";
    let cases = [
        (Arch::X86_64, Os::Linux, "[4, 8, 8]", "-128"),
        (Arch::X86_64, Os::Windows, "[4, 4, 4]", "-128"),
        (Arch::Aarch64, Os::Linux, "[4, 8, 8]", "0"),
        (Arch::Aarch64, Os::Macos, "[4, 8, 8]", "-128"),
    ];
    for (arch, os, sizes, least) in cases {
        let mut p = file_for(Target::new(arch, os), text);
        let app = p.app;
        assert_eq!(p.errors(app), Vec::<String>::new());
        for (name, value) in [("SIZES", sizes), ("LEAST", least)] {
            let defs = p.db.package_items(app).defs.clone();
            let def = defs.into_iter().find(|&def| p.db.name_of(def) == name).unwrap();
            let ConstKind::Value { ty, .. } = p.db.const_item(def).kind else { panic!("{name} is a value") };
            let id = p.db.const_data(def).expect("it has no error");
            assert_eq!(p.db.show_data(id, ty), value, "{name} for {arch:?} and {os:?}");
        }
    }
}

/// Arguments that hold the same are one, wherever each was computed.
// rule: 7.6.5
#[test]
fn arguments_that_are_the_same() {
    let count = |calls: &str| {
        let mut p = file(&format!(
            "struct P {{ x: f64, s: &'static str }} union U {{ a: i32, b: i32, c }}
             fn text(): &'static str {{ \"none\" }} const TWO: &'static [i32] = &[1, 2];
             fn f<T>(comptime x: T) {{}}
             fn unset(): &'static [u8] {{
                 layout := core::mem::layout([u8; 4]) catch @panic(\"no layout\");
                 room := core::Global {{}}.alloc(layout) catch @panic(\"no memory\");
                 unsafe {{ core::ptr::make_static(room); &(*(room as *mut [u8; 4]))[..] }}
             }}
             pub fn main() {{ {calls} }}"
        ));
        let app = p.app;
        let errors = p.errors(app);
        assert!(errors.is_empty(), "{calls}\n{}", errors.join("\n"));
        p.db.eval.arguments.len()
    };
    for (calls, expected) in [
        ("f(P { x: 1.5, s: \"none\" }); f(P { x: 0.5 + 1.0, s: text() });", 1),
        ("f(P { x: 1.5, s: \"none\" }); f(P { x: 1.5, s: \"nine\" });", 2),
        ("f(P { x: 0.0, s: \"\" }); f(P { x: -0.0, s: \"\" });", 2),
        ("f(U { a: 1 }); f(U { a: 2 - 1 }); f(U { b: 1 }); f(U::c); f(U::c);", 3),
        ("f(TWO); f(comptime &TWO[..]); f(comptime &TWO[1..]);", 2),
        ("f(@typeinfo(P)); f(@typeinfo(P)); f(@typeinfo(U));", 2),
        ("f(1.5f32); f(1.5f64);", 2),
        // Bytes without a value are the same as no others.
        ("f(unset()); f(unset());", 2),
    ] {
        assert_eq!(count(calls), expected, "{calls}");
    }
}

// rule: 7.6.1, 12.5.2
#[test]
fn what_does_not_fit_in_an_instruction() {
    gives(
        "struct Far { pad: [u8; 70000], n: i32, s: &'static str, inner: struct { i8, f32 } }
         fn change(f: &mut Far): i32 { f.n *= 2; f.inner.0 -= 1; f.s = \"new\"; f.n + (f.inner.0 as i32) + (f.pad[69999] as i32) }
         fn far(): Far { Far { pad: [1u8 ** 70000], n: 21, s: \"old\", inner: .{ -127, 0.5 } } }
         const FAR: i32 = { mut f := far(); change(&mut f) };
         const TEXT: &'static str = { mut f := far(); _ := change(&mut f); f.s };

         struct Wide { xs: [u64; 40], id: u16 }
         impl Copy for Wide {}
         impl Clone for Wide { fn clone(x: &Self): Self { *x } }
         fn pick(ws: &[Wide], i: usize, j: usize): u64 { ws[i].xs[j] + (ws[i].id as u64) }
         const PICKED: u64 = { mut ws := [Wide { xs: [3u64 ** 40], id: 0 } ** 5]; ws[4].id = 7; ws[4].xs[39] = 100; pick(&ws, 4, 39) };",
        &[("FAR", "-85"), ("TEXT", "\"new\""), ("PICKED", "107")],
    );
    // Each takes three registers, and those past the last one are in memory.
    let mut text = "const A: usize = f(\"four\"); fn f(a0: &str): usize { ".to_string();
    for index in 1..17_000 {
        text.push_str(&format!("a{index} := a{}; ", index - 1));
    }
    text.push_str("a16999.len() + a1.len() }");
    gives(&text, &[("A", "8")]);
}

// rule: 5.2.14, 9.2.1
#[test]
fn values_made_of_what_was_there() {
    gives(
        "const SWAPPED: struct { i32, i32 } = { mut t := .{ 1, 2 }; t = .{ t.1, t.0 }; t };
         const OPTIONAL: ?struct { i32, i32 } = { mut t: ?struct { i32, i32 } = .{ 1, 2 }; if v! := t { t = .{ v.1 + 1, v.0 }; } t };
         const ROWS: [[i32; 3]; 2] = { mut a := [[1, 2, 3], [4, 5, 6]]; a[0] = a[1]; a[1][2] = a[0][0]; a };
         struct(u8) Low { a: u3, b: bool, c: i4 }
         struct(u16) High { low: Low, x: i8 }
         const HIGH: High = { mut h := High { low: Low { a: 7, b: true, c: -8 }, x: -1 }; h.low.c += 3; h.x -= 1; h };
         const LOW: Low = HIGH.low;",
        &[
            ("SWAPPED", "{2, 1}"),
            ("OPTIONAL", ".some({3, 1})"),
            ("ROWS", "[[4, 5, 6], [4, 5, 4]]"),
            ("HIGH", "{low: 191, x: -2}"),
            ("LOW", "{a: 7, b: 1, c: -5}"),
        ],
    );
}
