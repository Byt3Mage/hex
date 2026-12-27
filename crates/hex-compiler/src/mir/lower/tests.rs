//! Tests of lowering. A test names the rules it covers in a `// rule: <id>`
//! comment, after the language definition.

use crate::{
    bodies::tests::{Program, file},
    mir::{Body, checked, lower::lower, verify},
    resolve::PackageId,
};

/// Every body of `package`, lowered and verified, before and after its moves are
/// checked.
#[track_caller]
pub(crate) fn check_all(p: &mut Program, package: PackageId) {
    let items = p.db.package_items(package);
    for &def in &items.defs {
        let lowered = [lower(&mut p.db, def), checked(&mut p.db, def)];
        let all: Vec<&Body> = lowered
            .iter()
            .flat_map(|lowered| lowered.body.iter().chain(&lowered.closures).chain(&lowered.computed))
            .collect();
        for body in all {
            let wrong = verify::verify(&mut p.db, Some(def), body, &body.tables);
            let text = p.db.show_mir(body, &body.tables);
            assert!(wrong.is_empty(), "{}\n{text}", wrong.join("\n"));
        }
    }
}

#[test]
fn the_core_of_the_tests_lowers() {
    let mut p = file("");
    check_all(&mut p, crate::db::Db::CORE);
}

/// Functions that the tests call.
const HELPERS: &str = "
fn len(s: &String): i32 { 0 }
fn make(): String { String::new() }
fn keep(s: String) {}
fn two(a: i32, b: i32) {}
";

/// The function `f` of `text`, with its closures and what it computes at compile
/// time, is lowered to `expected`.
#[track_caller]
fn lowers(text: &str, expected: &str) {
    let mut p = file(&format!("{HELPERS}{text}"));
    let app = p.app;
    let errors = p.errors(app);
    assert!(errors.is_empty(), "{errors:?}");
    check_all(&mut p, app);
    let name = p.db.interner.intern("f");
    let root = p.db.package_items(app).root;
    let def = p.db.module_scope(root).names[&name].def;
    let lowered = lower(&mut p.db, def);
    let all = lowered.body.iter().chain(&lowered.closures).chain(&lowered.computed);
    let found: Vec<String> = all.map(|body| p.db.show_mir(body, &body.tables)).collect();
    let found = found.join("\n");
    assert!(found == expected, "found:\n{found}\nexpected:\n{expected}");
}

// rule: 10.4.9, 10.7.2, 10.7.3
#[test]
fn each_exit_runs_what_is_left() {
    lowers(
        "
        fn f(early: bool): bool {
            a := make();
            defer two(1, 2);
            b := make();
            if early { return false; }
            keep(b);
            true
        }
        ",
        r#"fn app::f(early: bool): bool {
    let a: String;
    let b: String;
    let %4: void;

bb0:
    a = call app::make();
    b = call app::make();
    switch copy early { 1 => bb1, _ => bb2 };

bb1:
    %0 = false;
    drop b;
    end b;
    %4 = call app::two(1i32, 2i32);
    drop a;
    end a;
    end early;
    return;

bb2:
    %4 = call app::keep(move b);
    %0 = true;
    drop b;
    end b;
    %4 = call app::two(1i32, 2i32);
    drop a;
    end a;
    end early;
    return;
}
"#,
    );
}

// rule: 10.7.7, 10.7.11, 10.7.12, 10.7.13, 9.13.2
#[test]
fn errdefer_runs_when_the_function_fails() {
    lowers(
        "
        fn f(o: ?i32): ?i32 {
            errdefer two(1, 2);
            x := try o;
            if x > 3 { return .none; }
            return o;
        }
        ",
        r#"fn app::f(o: ?i32): ?i32 {
    let x: i32;
    let %3: u8;
    let %4: void;
    let %5: bool;
    let %6: u8;

bb0:
    %3 = tag o;
    switch copy %3 { 1 => bb2, _ => bb1 };

bb1:
    %0 = .{ none: void };
    %4 = call app::two(1i32, 2i32);
    end o;
    return;

bb2:
    x = copy o.some!;
    %5 = copy x > 3i32;
    switch copy %5 { 1 => bb3, _ => bb4 };

bb3:
    %0 = .{ none: void };
    end x;
    %4 = call app::two(1i32, 2i32);
    end o;
    return;

bb4:
    %0 = copy o;
    %6 = tag %0;
    switch copy %6 { 0 => bb5, _ => bb6 };

bb5:
    end x;
    %4 = call app::two(1i32, 2i32);
    end o;
    return;

bb6:
    end x;
    end o;
    return;
}
"#,
    );
}

// rule: 10.7.5, 9.11.6
#[test]
fn deferred_statements_run_each_time_round() {
    lowers(
        "
        fn f(xs: &[i32]): i32 {
            mut n := 0;
            outer: for x in xs.iter() {
                s := make();
                loop {
                    defer n += 1;
                    if *x == 1 { continue :outer; }
                    if *x == 2 { break :outer; }
                    break;
                }
            }
            n
        }
        ",
        r#"fn app::f(xs: &[i32]): i32 {
    let mut n: i32;
    let %3: SliceIter(i32);
    let %4: ?&i32;
    let %5: &mut SliceIter(i32);
    let %6: u8;
    let x: &i32;
    let s: String;
    let %9: bool;
    let %10: bool;

bb0:
    n = 0i32;
    %3 = call <impl [T]>::iter(i32)(copy xs);
    goto bb1;

bb1:
    %5 = &mut %3;
    %4 = call <SliceIter(i32) as Iterator>::next(move %5);
    %6 = tag %4;
    switch copy %6 { 1 => bb2, _ => bb9 };

bb2:
    x = copy %4.some!;
    s = call app::make();
    goto bb3;

bb3:
    %9 = copy *x == 1i32;
    switch copy %9 { 1 => bb4, _ => bb5 };

bb4:
    n = copy n + 1i32;
    drop s;
    end s;
    end x;
    goto bb1;

bb5:
    %10 = copy *x == 2i32;
    switch copy %10 { 1 => bb6, _ => bb7 };

bb6:
    n = copy n + 1i32;
    drop s;
    end s;
    end x;
    goto bb9;

bb7:
    n = copy n + 1i32;
    goto bb8;

bb8:
    drop s;
    end s;
    end x;
    goto bb1;

bb9:
    end %3;
    %0 = copy n;
    end n;
    end xs;
    return;
}
"#,
    );
}

// rule: 10.2.6, 10.2.9
#[test]
fn temporaries_end_with_the_statement() {
    lowers(
        "
        fn f(): i32 {
            r := &make();
            s := .{ &make(), 1 };
            len(&make());
            len(r)
        }
        ",
        r#"fn app::f(): i32 {
    let r: &String;
    let %2: String;
    let s: struct { &String, i32 };
    let %4: &String;
    let %5: String;
    let %6: String;
    let %7: &String;
    let %8: i32;

bb0:
    %2 = call app::make();
    r = &%2;
    %5 = call app::make();
    %4 = &%5;
    s = .{ copy %4, 1i32 };
    %6 = call app::make();
    %7 = &%6;
    %8 = call app::len(copy %7);
    drop %6;
    end %6;
    %0 = call app::len(copy r);
    end s;
    drop %5;
    end %5;
    end r;
    drop %2;
    end %2;
    return;
}
"#,
    );
}

// rule: 10.2.6, 9.1.4, 9.11.10
#[test]
fn temporaries_of_a_condition_end_once_it_is_decided() {
    lowers(
        "
        fn f(o: ?i32) {
            if len(&make()) > 1 and len(&make()) > 2, s! := o { two(s, 0); } else { two(0, 0); }
        }
        ",
        r#"fn app::f(o: ?i32): void {
    let %2: bool;
    let %3: i32;
    let %4: String;
    let %5: &String;
    let %6: bool;
    let %7: i32;
    let %8: String;
    let %9: &String;
    let %10: u8;
    let s: i32;
    let %12: void;

bb0:
    %4 = call app::make();
    %5 = &%4;
    %3 = call app::len(copy %5);
    %2 = copy %3 > 1i32;
    switch copy %2 { 1 => bb2, _ => bb1 };

bb1:
    drop %4;
    end %4;
    goto bb7;

bb2:
    %8 = call app::make();
    %9 = &%8;
    %7 = call app::len(copy %9);
    %6 = copy %7 > 2i32;
    switch copy %6 { 1 => bb3, _ => bb4 };

bb3:
    drop %8;
    end %8;
    drop %4;
    end %4;
    goto bb5;

bb4:
    drop %8;
    end %8;
    drop %4;
    end %4;
    goto bb7;

bb5:
    %10 = tag o;
    switch copy %10 { 1 => bb6, _ => bb7 };

bb6:
    s = copy o.some!;
    %12 = call app::two(copy s, 0i32);
    %0 = void;
    end s;
    goto bb8;

bb7:
    %12 = call app::two(0i32, 0i32);
    %0 = void;
    goto bb8;

bb8:
    end o;
    return;
}
"#,
    );
}

// rule: 9.1.1
#[test]
fn operands_keep_the_values_they_had() {
    lowers(
        "
        fn f(p: struct { a: String, b: String }): struct { a: String, b: String } {
            mut n := 1;
            two(n, { n = 2; 3 });
            .{ b: p.a, a: p.b }
        }
        ",
        r#"fn app::f(p: struct { a: String, b: String }): struct { a: String, b: String } {
    let mut n: i32;
    let %3: i32;
    let %4: i32;
    let %5: void;
    let %6: String;
    let %7: String;

bb0:
    n = 1i32;
    %3 = copy n;
    n = 2i32;
    %4 = 3i32;
    %5 = call app::two(copy %3, copy %4);
    %6 = move p.a;
    %7 = move p.b;
    %0 = .{ move %7, move %6 };
    drop %7;
    end %7;
    drop %6;
    end %6;
    end n;
    drop p;
    end p;
    return;
}
"#,
    );
}

// rule: 9.1.5, 10.11.8, 9.7.5
#[test]
fn a_call_borrows_last() {
    lowers(
        "
        fn grow(v: &mut List(usize)): usize { 0 }
        fn f(v: &mut List(usize)) {
            v.push(v.count());
            v.push(v[0]);
            n := v[grow(v)];
        }
        ",
        r#"fn app::f(v: &mut List(usize)): void {
    let %2: usize;
    let %3: &List(usize);
    let %4: &mut List(usize);
    let %5: void;
    let %6: &[usize];
    let %7: &List(usize);
    let %8: usize;
    let %9: &mut List(usize);
    let n: usize;
    let %11: usize;
    let %12: &mut List(usize);
    let %13: &[usize];
    let %14: &List(usize);

bb0:
    %3 = &*v;
    %2 = call <impl List(T)>::count(usize)(copy %3);
    %4 = &mut *v;
    %5 = call <impl List(T)>::push(usize)(move %4, copy %2);
    %7 = &*v;
    %6 = call <List(usize) as Deref>::deref(copy %7);
    bounds (*%6)[0];
    %8 = copy (*%6)[0];
    %9 = &mut *v;
    %5 = call <impl List(T)>::push(usize)(move %9, copy %8);
    %12 = &mut *v;
    %11 = call app::grow(move %12);
    %14 = &*v;
    %13 = call <List(usize) as Deref>::deref(copy %14);
    bounds (*%13)[%11];
    n = copy (*%13)[%11];
    %0 = void;
    end n;
    end v;
    return;
}
"#,
    );
}

// rule: 9.1.2, 9.1.3, 10.4.5
#[test]
fn an_assignment_finds_its_place_last() {
    lowers(
        "
        fn f(v: &mut List(i32), s: &mut String, i: usize) {
            v[i] = v[i + 1] + 1;
            v[i] += v[0];
            *s = make();
        }
        ",
        r#"fn app::f(v: &mut List(i32), s: &mut String, i: usize): void {
    let %4: usize;
    let %5: i32;
    let %6: usize;
    let %7: &[i32];
    let %8: &List(i32);
    let %9: &mut [i32];
    let %10: &mut List(i32);
    let %11: usize;
    let %12: &[i32];
    let %13: &List(i32);
    let %14: i32;
    let %15: &mut [i32];
    let %16: &mut List(i32);
    let %17: String;

bb0:
    %4 = copy i;
    %6 = copy i + 1usize;
    %8 = &*v;
    %7 = call <List(i32) as Deref>::deref(copy %8);
    bounds (*%7)[%6];
    %5 = copy (*%7)[%6] + 1i32;
    %10 = &mut *v;
    %9 = call <List(i32) as DerefMut>::deref_mut(move %10);
    bounds (*%9)[%4];
    (*%9)[%4] = copy %5;
    %11 = copy i;
    %13 = &*v;
    %12 = call <List(i32) as Deref>::deref(copy %13);
    bounds (*%12)[0];
    %14 = copy (*%12)[0];
    %16 = &mut *v;
    %15 = call <List(i32) as DerefMut>::deref_mut(move %16);
    bounds (*%15)[%11];
    (*%15)[%11] = copy (*%15)[%11] + copy %14;
    %17 = call app::make();
    drop *s;
    *s = move %17;
    drop %17;
    end %17;
    %0 = void;
    end i;
    end s;
    end v;
    return;
}
"#,
    );
}

// rule: 10.12.3
#[test]
fn a_call_borrows_the_fields_that_are_listed() {
    lowers(
        "
        struct World { items: List(i32), score: i32 }
        fn add(w: &mut World::{items}, x: i32) { w.items.push(x); }
        fn f(w: &mut World) { add(w, w.score); }
        ",
        r#"fn app::f(w: &mut World): void {
    let %2: i32;
    let %3: &mut World;
    let %4: void;

bb0:
    %2 = copy (*w).score;
    %3 = &mut *w only { (*w).items };
    %4 = call app::add(move %3, copy %2);
    %0 = void;
    end w;
    return;
}
"#,
    );
}

// rule: 9.11.2, 9.12.18, 10.11.12
#[test]
fn a_match_goes_straight_to_the_arm() {
    lowers(
        "
        fn f(o: ?String, n: i32): i32 {
            match o {
                s! if len(&s) > n => 1,
                .none => 2,
                s! => len(&s),
            }
        }
        ",
        r#"fn app::f(o: ?String, n: i32): i32 {
    let %3: &?String;
    let %4: u8;
    let %5: u8;
    let %6: bool;
    let %7: i32;
    let %8: &String;
    let s%9: String;
    let %10: u8;
    let %11: u8;
    let s%12: String;
    let %13: &String;

bb0:
    %3 = &o;
    %4 = tag o;
    switch copy %4 { 1 => bb1, _ => bb4 };

bb1:
    %8 = &o.some!;
    %7 = call app::len(copy %8);
    %6 = copy %7 > copy n;
    switch copy %6 { 1 => bb2, _ => bb3 };

bb2:
    use %3;
    s%9 = move o.some!;
    %0 = 1i32;
    drop s%9;
    end s%9;
    goto bb8;

bb3:
    %10 = tag o;
    switch copy %10 { 0 => bb4, _ => bb5 };

bb4:
    use %3;
    %0 = 2i32;
    goto bb8;

bb5:
    %11 = tag o;
    switch copy %11 { 1 => bb6, _ => bb7 };

bb6:
    use %3;
    s%12 = move o.some!;
    %13 = &s%12;
    %0 = call app::len(copy %13);
    drop s%12;
    end s%12;
    goto bb8;

bb7:
    unreachable;

bb8:
    end n;
    drop o;
    end o;
    return;
}
"#,
    );
}

// rule: 9.12.3, 9.12.4, 9.12.10
#[test]
fn numbers_ranges_and_alternatives() {
    lowers(
        "
        fn f(x: u8): i32 {
            match x { 0..=9 => 1, 10 | 20 => 2, 11 => 3, _ => 4 }
        }
        ",
        r#"fn app::f(x: u8): i32 {
    let %2: bool;

bb0:
    switch copy x { 10 => bb4, 20 => bb4, 11 => bb6, _ => bb1 };

bb1:
    %2 = copy x <= 9u8;
    switch copy %2 { 1 => bb2, _ => bb3 };

bb2:
    %0 = 1i32;
    goto bb8;

bb3:
    switch copy x { 10 => bb4, 20 => bb4, _ => bb5 };

bb4:
    %0 = 2i32;
    goto bb8;

bb5:
    switch copy x { 11 => bb6, _ => bb7 };

bb6:
    %0 = 3i32;
    goto bb8;

bb7:
    %0 = 4i32;
    goto bb8;

bb8:
    end x;
    return;
}
"#,
    );
}

// rule: 9.12.10
#[test]
fn alternatives_that_bind() {
    lowers(
        "
        fn f(p: struct { ?i32, i32 }): i32 {
            match p { .{ x!, 0 } | .{ .none, x } if x > 1 => x, _ => 0 }
        }
        ",
        r#"fn app::f(p: struct { ?i32, i32 }): i32 {
    let %2: &struct { ?i32, i32 };
    let %3: usize;
    let %4: &i32;
    let %5: u8;
    let %6: u8;
    let %7: bool;
    let x: i32;

bb0:
    %2 = &p;
    %5 = tag p.0;
    switch copy %5 { 1 => bb1, _ => bb3 };

bb1:
    switch copy p.1 { 0 => bb2, _ => bb3 };

bb2:
    %3 = 0usize;
    %4 = &p.0.some!;
    goto bb5;

bb3:
    %6 = tag p.0;
    switch copy %6 { 0 => bb4, _ => bb10 };

bb4:
    %3 = 1usize;
    %4 = &p.1;
    goto bb5;

bb5:
    %7 = copy *%4 > 1i32;
    switch copy %7 { 1 => bb6, _ => bb10 };

bb6:
    use %2;
    switch copy %3 { 0 => bb7, _ => bb8 };

bb7:
    x = copy p.0.some!;
    goto bb9;

bb8:
    x = copy p.1;
    goto bb9;

bb9:
    %0 = copy x;
    end x;
    goto bb11;

bb10:
    use %2;
    %0 = 0i32;
    goto bb11;

bb11:
    end p;
    return;
}
"#,
    );
}

// rule: 9.12.12, 9.12.18
#[test]
fn a_guard_sees_a_mutable_binding() {
    lowers(
        "
        fn f(p: &mut struct { i32, i32 }) {
            match p { .{ x, 0 } | .{ 0, x } if *x > 1 => { *x = 2; } _ => {} }
        }
        ",
        r#"fn app::f(p: &mut struct { i32, i32 }): void {
    let %2: &&mut struct { i32, i32 };
    let %3: usize;
    let %4: &i32;
    let %5: bool;
    let x: &mut i32;

bb0:
    %2 = &p;
    switch copy (*p).1 { 0 => bb1, _ => bb2 };

bb1:
    %3 = 0usize;
    %4 = &(*p).0;
    goto bb4;

bb2:
    switch copy (*p).0 { 0 => bb3, _ => bb9 };

bb3:
    %3 = 1usize;
    %4 = &(*p).1;
    goto bb4;

bb4:
    %5 = copy *%4 > 1i32;
    switch copy %5 { 1 => bb5, _ => bb9 };

bb5:
    use %2;
    switch copy %3 { 0 => bb6, _ => bb7 };

bb6:
    x = &mut (*p).0;
    goto bb8;

bb7:
    x = &mut (*p).1;
    goto bb8;

bb8:
    *x = 2i32;
    %0 = void;
    end x;
    goto bb10;

bb9:
    use %2;
    %0 = void;
    goto bb10;

bb10:
    end p;
    return;
}
"#,
    );
}

// rule: 9.12.13, 9.12.14, 9.12.15
#[test]
fn slice_patterns() {
    lowers(
        "
        fn f(xs: &[i32]): i32 {
            match xs { [] => 0, [a] => *a, [a, ..m, b] => *a + *b + m[0] }
        }
        ",
        r#"fn app::f(xs: &[i32]): i32 {
    let %2: usize;
    let %3: usize;
    let a%4: &i32;
    let %5: usize;
    let %6: bool;
    let a%7: &i32;
    let m: &[i32];
    let b: &i32;
    let %10: i32;

bb0:
    %2 = len *xs;
    switch copy %2 { 0 => bb1, _ => bb2 };

bb1:
    %0 = 0i32;
    goto bb7;

bb2:
    %3 = len *xs;
    switch copy %3 { 1 => bb3, _ => bb4 };

bb3:
    a%4 = &(*xs)[0];
    %0 = copy *a%4;
    end a%4;
    goto bb7;

bb4:
    %5 = len *xs;
    %6 = copy %5 >= 2usize;
    switch copy %6 { 1 => bb5, _ => bb6 };

bb5:
    a%7 = &(*xs)[0];
    m = &(*xs)[1..-1];
    b = &(*xs)[-1];
    %10 = copy *a%7 + copy *b;
    bounds (*m)[0];
    %0 = copy %10 + copy (*m)[0];
    end b;
    end m;
    end a%7;
    goto bb7;

bb6:
    unreachable;

bb7:
    end xs;
    return;
}
"#,
    );
}

// rule: 9.13.3, 10.4.11
#[test]
fn catch_uses_up_its_operand() {
    lowers(
        "
        fn f(r: String!String): String {
            r catch |e| { keep(e); make() }
        }
        ",
        r#"fn app::f(r: String!String): String {
    let %2: String!String;
    let %3: u8;
    let e: String;
    let %5: void;

bb0:
    %2 = move r;
    %3 = tag %2;
    switch copy %3 { 0 => bb1, _ => bb2 };

bb1:
    %0 = move %2.ok!;
    drop %2;
    end %2;
    goto bb3;

bb2:
    e = move %2.err!;
    %5 = call app::keep(move e);
    %0 = call app::make();
    drop e;
    end e;
    drop %2;
    end %2;
    goto bb3;

bb3:
    drop r;
    end r;
    return;
}
"#,
    );
}

// rule: 9.10.3, 9.10.4, 9.10.6, 9.10.7
#[test]
fn chains_borrow_or_move_the_optional() {
    lowers(
        "
        struct P { name: String, hp: i32 }
        impl P { fn hurt(p: &mut P, n: i32): i32 { p.hp -= n; p.hp } fn end(p: P): i32 { 0 } }
        fn f(mut o: ?P, n: ?i32) {
            o?.hurt(n catch 1);
            o?.end();
        }
        ",
        r#"fn app::f(mut o: ?P, n: ?i32): void {
    let %3: u8;
    let %4: &?P;
    let %5: i32;
    let %6: i32;
    let %7: u8;
    let %8: &mut P;
    let %9: ?P;
    let %10: u8;
    let %11: i32;

bb0:
    %3 = tag o;
    switch copy %3 { 1 => bb1, _ => bb5 };

bb1:
    %4 = &o;
    %7 = tag n;
    switch copy %7 { 1 => bb2, _ => bb3 };

bb2:
    %6 = copy n.some!;
    goto bb4;

bb3:
    %6 = 1i32;
    goto bb4;

bb4:
    use %4;
    %8 = &mut o.some!;
    %5 = call <impl P>::hurt(move %8, copy %6);
    goto bb5;

bb5:
    %9 = move o;
    %10 = tag %9;
    switch copy %10 { 1 => bb7, _ => bb6 };

bb6:
    drop %9;
    end %9;
    goto bb8;

bb7:
    %11 = call <impl P>::end(move %9.some!);
    drop %9;
    end %9;
    goto bb8;

bb8:
    %0 = void;
    end n;
    drop o;
    end o;
    return;
}
"#,
    );
}

// rule: 9.7.3, 10.17.4, 9.10.1
#[test]
fn payloads_as_optionals() {
    lowers(
        "
        union Shape { circle: f32, name: String }
        fn f(s: Shape, t: &mut Shape): f32 {
            n := s.name;
            c := &mut t.circle;
            t.circle catch 0.0
        }
        ",
        r#"fn app::f(s: Shape, t: &mut Shape): f32 {
    let n: ?String;
    let %4: Shape;
    let %5: u32;
    let c: ?&mut f32;
    let %7: u32;
    let %8: &mut f32;
    let %9: ?f32;
    let %10: u32;
    let %11: u8;

bb0:
    %4 = move s;
    %5 = tag %4;
    switch copy %5 { 1 => bb1, _ => bb2 };

bb1:
    n = .{ some: move %4.name! };
    drop %4;
    end %4;
    goto bb3;

bb2:
    n = .{ none: void };
    drop %4;
    end %4;
    goto bb3;

bb3:
    %7 = tag *t;
    switch copy %7 { 0 => bb4, _ => bb5 };

bb4:
    %8 = &mut (*t).circle!;
    c = .{ some: move %8 };
    goto bb6;

bb5:
    c = .{ none: void };
    goto bb6;

bb6:
    %10 = tag *t;
    switch copy %10 { 0 => bb7, _ => bb8 };

bb7:
    %9 = .{ some: copy (*t).circle! };
    goto bb9;

bb8:
    %9 = .{ none: void };
    goto bb9;

bb9:
    %11 = tag %9;
    switch copy %11 { 1 => bb10, _ => bb11 };

bb10:
    %0 = copy %9.some!;
    goto bb12;

bb11:
    %0 = 0.0f32;
    goto bb12;

bb12:
    end %9;
    end c;
    drop n;
    end n;
    end t;
    drop s;
    end s;
    return;
}
"#,
    );
}

// rule: 10.14.1, 10.14.2, 10.14.8
#[test]
fn closures_hold_what_they_capture() {
    lowers(
        "
        struct World { items: List(i32), score: i32 }
        fn f(w: &mut World, s: String): i32 {
            mut add := |x: i32| { w.score += x; w.items.push(x); };
            add(1);
            g := move || len(&s);
            g()
        }
        ",
        r#"fn app::f(w: &mut World, s: String): i32 {
    let mut add: <closure>;
    let %4: &mut i32;
    let %5: &mut List(i32);
    let %6: &mut <closure>;
    let %7: void;
    let g: <closure>;
    let %9: String;
    let %10: &<closure>;

bb0:
    %4 = &mut (*w).score;
    %5 = &mut (*w).items;
    add = .{ move %4, move %5 };
    %6 = &mut add;
    %7 = call {value &mut <closure>}(move %6, 1i32);
    %9 = move s;
    g = .{ move %9 };
    drop %9;
    end %9;
    %10 = &g;
    %0 = call {value &<closure>}(copy %10);
    drop g;
    end g;
    end add;
    drop s;
    end s;
    end w;
    return;
}

closure in app::f(%1: &mut <closure>, x: i32): void {
    let %3: &mut List(i32);
    let %4: void;

bb0:
    *(*%1).0 = copy *(*%1).0 + copy x;
    %3 = &mut *(*%1).1;
    %4 = call <impl List(T)>::push(i32)(move %3, copy x);
    %0 = void;
    end x;
    end %1;
    return;
}

closure in app::f(%1: &<closure>): i32 {
    let %2: &String;

bb0:
    %2 = &(*%1).0;
    %0 = call app::len(copy %2);
    end %1;
    return;
}
"#,
    );
}

// rule: 9.8.1, 9.6.3, 10.14.9
#[test]
fn function_values() {
    lowers(
        "
        fn apply(g: fn(i32): i32, x: i32): i32 { g(g(x)) }
        fn f(): i32 { apply(|x| x + 1, 2) }
        ",
        r#"fn app::f(): i32 {

bb0:
    %0 = call app::apply(<closure> as fn(i32): i32, 2i32);
    return;
}

closure in app::f(%1: &<closure>, x: i32): i32 {

bb0:
    %0 = copy x + 1i32;
    end x;
    end %1;
    return;
}
"#,
    );
}

// rule: 10.2.7, 10.18.4, 10.18.5, 7.5.2
#[test]
fn constants_in_static_data() {
    lowers(
        "
        const TABLE: [i32; 3] = [1, 2, 3];
        fn f(i: usize): i32 {
            a: &'static [i32] = &[4, 5];
            TABLE[i] + a[0] + comptime (1 + 2)
        }
        ",
        r#"fn app::f(i: usize): i32 {
    let a: &[i32];
    let %3: &[i32; 2];
    let %4: i32;
    let %5: usize;
    let %6: &[i32; 3];

bb0:
    %3 = &computed 0;
    a = copy %3 as &[i32] by slice;
    %5 = copy i;
    %6 = &app::TABLE;
    bounds (*%6)[%5];
    bounds (*a)[0];
    %4 = copy (*%6)[%5] + copy (*a)[0];
    %0 = copy %4 + computed 1;
    end a;
    end i;
    return;
}

computed 0 in app::f(): [i32; 2] {

bb0:
    %0 = [4i32, 5i32];
    return;
}

computed 1 in app::f(): i32 {

bb0:
    %0 = 1i32 + 2i32;
    return;
}
"#,
    );
}

// rule: 8.6.2
#[test]
fn a_cast_of_an_object() {
    lowers(
        "
        trait Draw is type(Reflect) { fn draw(d: &Self); }
        struct Sq { a: i32 }
        impl Draw for Sq { fn draw(d: &Self) {} }
        fn f(d: &any(Draw, 'static)): ?&Sq { d.draw(); d.cast(Sq) }
        ",
        r#"fn app::f(d: &any(Draw)): ?&Sq {
    let %2: void;
    let %3: u64;
    let %4: bool;
    let %5: &Sq;

bb0:
    %2 = call <any(Draw) as Draw>::draw(copy d);
    %3 = type *d;
    %4 = copy %3 == typeid(Sq);
    switch copy %4 { 1 => bb1, _ => bb2 };

bb1:
    %5 = copy d as &Sq by pointer;
    %0 = .{ some: copy %5 };
    goto bb3;

bb2:
    %0 = .{ none: void };
    goto bb3;

bb3:
    end d;
    return;
}
"#,
    );
}

// rule: 9.6.9
#[test]
fn an_anonymous_union_widens() {
    lowers(
        "
        fn f(e: union { io: i32, text: String }): union { text: String, io: i32, other } { e }
        ",
        r#"fn app::f(e: union { io: i32, text: String }): union { text: String, io: i32, other } {
    let %2: union { io: i32, text: String };
    let %3: u32;

bb0:
    %2 = move e;
    %3 = tag %2;
    switch copy %3 { 0 => bb1, _ => bb2 };

bb1:
    %0 = .{ io: copy %2.io! };
    drop %2;
    end %2;
    goto bb3;

bb2:
    %0 = .{ text: move %2.text! };
    drop %2;
    end %2;
    goto bb3;

bb3:
    drop e;
    end e;
    return;
}
"#,
    );
}

// rule: 9.9.6
#[test]
fn the_rest_of_a_struct() {
    lowers(
        "
        struct P { name: String, hp: i32, id: i32 }
        fn f(p: P): P { P { name: make(), hp: p.hp, ...p } }
        ",
        r#"fn app::f(p: P): P {
    let %2: String;
    let %3: i32;

bb0:
    %2 = call app::make();
    %3 = copy p.hp;
    %0 = move p;
    drop %0.name;
    %0.name = move %2;
    %0.hp = copy %3;
    drop %2;
    end %2;
    drop p;
    end p;
    return;
}
"#,
    );
}

// rule: 10.2.8, 13.1.1
#[test]
fn a_value_that_nothing_uses_is_computed() {
    lowers(
        "
        fn f(a: i32, s: String, t: String) {
            a + 1;
            a;
            s;
            .{ t, 1 };
        }
        ",
        r#"fn app::f(a: i32, s: String, t: String): void {
    let %4: i32;
    let %5: String;
    let %6: struct { String, i32 };

bb0:
    %4 = copy a + 1i32;
    use a;
    %5 = move s;
    drop %5;
    end %5;
    %6 = .{ move t, 1i32 };
    drop %6;
    end %6;
    %0 = void;
    drop t;
    end t;
    drop s;
    end s;
    end a;
    return;
}
"#,
    );
}

// rule: 6.5.3, 9.4.1
#[test]
fn comparisons_by_parts() {
    lowers(
        "
        fn f(a: &[i32], b: &[i32], s: String): bool { *a == *b }
        ",
        r#"fn app::f(a: &[i32], b: &[i32], s: String): bool {
    let %4: bool;

bb0:
    %4 = call {compare == [i32]}(copy a, copy b);
    %0 = copy %4;
    drop s;
    end s;
    end b;
    end a;
    return;
}
"#,
    );
}

// rule: 9.7.7
#[test]
fn a_counted_range_adds_once() {
    lowers(
        "
        struct Day { n: i32 }
        impl Copy for Day {}
        impl Add(Day) for Day { const Output: type = Day; fn add(a: Day, b: Day): Day { .{ n: a.n + b.n } } }
        fn f(d: Day): i32 { r := d..+Day { n: 2 }; s := 1..+=2; r.end.n + s.end }
        ",
        r#"fn app::f(d: Day): i32 {
    let r: Range(Day);
    let %3: Day;
    let %4: Day;
    let %5: Day;
    let s: RangeInclusive(i32);
    let %7: i32;

bb0:
    %3 = copy d;
    %4 = .{ 2i32 };
    %5 = call <Day as Add(Day)>::add(copy %3, copy %4);
    r = .{ copy %3, copy %5 };
    %7 = 1i32 + 2i32;
    s = .{ 1i32, copy %7 };
    %0 = copy r.end.n + copy s.end;
    end s;
    end r;
    end d;
    return;
}
"#,
    );
}

// rule: 9.11.4, 10.7.18
#[test]
fn loops_give_the_value_of_a_break() {
    lowers(
        "
        fn f(n: i32): String {
            loop {
                s := make();
                if n > 0 { break s; }
            }
        }
        ",
        r#"fn app::f(n: i32): String {
    let s: String;
    let %3: bool;

bb0:
    goto bb1;

bb1:
    s = call app::make();
    %3 = copy n > 0i32;
    switch copy %3 { 1 => bb2, _ => bb3 };

bb2:
    %0 = move s;
    drop s;
    end s;
    goto bb4;

bb3:
    drop s;
    end s;
    goto bb1;

bb4:
    end n;
    return;
}
"#,
    );
}

// rule: 9.2.6
#[test]
fn a_declaration_with_an_else() {
    lowers(
        "
        fn f(o: ?String): i32 {
            s! := o else { return 0; };
            .{ t, n } := .{ make(), 1 };
            keep(t);
            n
        }
        ",
        r#"fn app::f(o: ?String): i32 {
    let %2: u8;
    let s: String;
    let %4: struct { String, i32 };
    let %5: String;
    let t: String;
    let n: i32;
    let %8: void;

bb0:
    %2 = tag o;
    switch copy %2 { 1 => bb2, _ => bb1 };

bb1:
    %0 = 0i32;
    drop o;
    end o;
    return;

bb2:
    use o;
    s = move o.some!;
    %5 = call app::make();
    %4 = .{ move %5, 1i32 };
    t = move %4.0;
    n = copy %4.1;
    drop %4;
    end %4;
    drop %5;
    end %5;
    %8 = call app::keep(move t);
    %0 = copy n;
    end n;
    drop t;
    end t;
    drop s;
    end s;
    drop o;
    end o;
    return;
}
"#,
    );
}

// rule: 9.8.5, 9.1.1
#[test]
fn a_tuple_is_spread_once() {
    lowers(
        "
        fn pair(): struct { i32, i32 } { .{ 1, 2 } }
        fn f() { two(...pair()); }
        ",
        r#"fn app::f(): void {
    let %1: struct { i32, i32 };
    let %2: void;

bb0:
    %1 = call app::pair();
    %2 = call app::two(copy %1.0, copy %1.1);
    end %1;
    %0 = void;
    return;
}
"#,
    );
}

// rule: 10.3.9, 10.4.6
#[test]
fn a_generic_body_is_lowered_once() {
    lowers(
        "
        fn f<T: type(Add(T, Output = T)), N: usize>(mut a: T, xs: [T; N]): usize {
            a += a_copy(&a);
            N
        }
        fn a_copy<T>(x: &T): T { @trap() }
        ",
        r#"fn app::f(mut a: T, xs: [T; N]): usize {
    let %3: T;
    let %4: &T;
    let %5: T;

bb0:
    %4 = &a;
    %3 = call app::a_copy(T)(copy %4);
    %5 = call <T as Add(T)>::add(move a, move %3);
    a = move %5;
    drop %3;
    end %3;
    %0 = N;
    drop xs;
    end xs;
    drop a;
    end a;
    return;
}
"#,
    );
}
