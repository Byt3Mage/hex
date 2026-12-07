//! Iterator adapters and consumers (spec 11.7), end to end: each program's
//! `main` runs on the VM and in the compile-time interpreter, which must
//! print the same text.

use super::format_tests::printed;

/// What a `main` whose body is `body` prints.
fn shown(body: &str) -> String {
    printed(&format!("pub fn main() {{ {body} }}"))
}

#[test]
fn adapters_give_their_items() {
    assert_eq!(
        shown(
            "let xs = [1, 2, 3, 4, 5, 6, 7, 8];
             for x in xs.into_iter().map(|x| x * 10).filter(|x| *x > 20).take(4) { @print(\"{x} \"); }"
        ),
        "30 40 50 60 "
    );
    assert_eq!(
        shown("for .{ i, x } in (5..8).into_iter().enumerate() { @print(\"{i}:{x} \"); }"),
        "0:5 1:6 2:7 "
    );
    // `zip` ends with the shorter side.
    assert_eq!(
        shown("for .{ a, b } in (0..3).into_iter().zip((10..20).into_iter().skip(2)) { @print(\"{a}{b} \"); }"),
        "012 113 214 "
    );
    assert_eq!(
        shown("for x in (0..10).into_iter().skip_while(|x| *x < 5).take_while(|x| *x < 8) { @print(\"{x}\"); }"),
        "567"
    );
    assert_eq!(
        shown(
            "for x in (0..10).into_iter().filter_map(|x| if x % 3 == 0 { x * x } else { null }) { @print(\"{x} \"); }"
        ),
        "0 9 36 81 "
    );
    // An adapter over borrowed items, and one over items that move.
    assert_eq!(
        shown(
            "let v = List::from([\"a\", \"bb\", \"ccc\"]);
             for n in v.iter().map(|s| s.len()) { @print(\"{n}\"); }
             let owned = List::from([String::from(\"x\"), String::from(\"yz\")]);
             for s in owned.into_iter().filter(|s| s.len() > 1) { @print(\" {s}\"); }"
        ),
        "123 yz"
    );
}

#[test]
fn consumers_run_the_iterator() {
    let xs = "let xs = [3, 1, 4, 1, 5, 9, 2, 6];";
    let cases = [
        ("xs.into_iter().count()", "8"),
        ("xs.into_iter().fold(0, |a, x| a + x)", "31"),
        ("xs.into_iter().reduce(|a, b| a * b)", "6480"),
        ("xs.into_iter().last()", "6"),
        ("xs.into_iter().nth(4)", "5"),
        ("xs.into_iter().nth(8)", "null"),
        ("xs.into_iter().any(|x| *x == 9)", "true"),
        ("xs.into_iter().all(|x| *x > 1)", "false"),
        ("xs.into_iter().find(|x| *x > 4)", "5"),
        ("xs.into_iter().position(|x| *x == 9)", "5"),
        ("xs.into_iter().min_by(|a, b| a.cmp(b))", "1"),
        ("xs.into_iter().max_by(|a, b| a.cmp(b))", "9"),
        ("(0..0).into_iter().max_by(|a, b| a.cmp(b))", "null"),
    ];
    for (expr, expected) in cases {
        assert_eq!(shown(&format!("{xs} @print(\"{{{expr}:?}}\");")), expected, "{expr}");
    }
    // `min_by` keeps the first of equal items and `max_by` the last.
    assert_eq!(
        shown(
            "let xs = [.{ 1, 0 }, .{ 0, 1 }, .{ 1, 2 }, .{ 0, 3 }];
             let first = xs.into_iter().min_by(|a, b| a.0.cmp(&b.0))!;
             let last = xs.into_iter().max_by(|a, b| a.0.cmp(&b.0))!;
             @print(\"{first.1} {last.1}\");"
        ),
        "1 2"
    );
    assert_eq!(
        shown("var n = 0; (1..4).into_iter().for_each(|x| { @print(\"{x}\"); }); @print(\"{n}\");"),
        "1230"
    );
}

#[test]
fn collect_builds_containers() {
    assert_eq!(
        shown("let v: List(int) = (1..5).into_iter().map(|x| x * x).collect(); @print(\"{v:?}\");"),
        "[1, 4, 9, 16]"
    );
    assert_eq!(
        shown("let s: String = \"h\u{e9}llo\".chars().filter(|c| *c != 'l').collect(); @print(\"{s} {s.len()}\");"),
        "h\u{e9}o 4"
    );
    // A later value of a key replaces an earlier one.
    assert_eq!(
        shown(
            "let pairs = [.{ 1, 10 }, .{ 2, 20 }, .{ 1, 30 }];
             let m: Map(int, int) = pairs.into_iter().collect();
             @print(\"{m.len()} {m[&1]} {m[&2]}\");"
        ),
        "2 30 20"
    );
}

#[test]
fn a_map_gives_its_keys_and_values() {
    assert_eq!(
        shown(
            "var m: Map(int, int) = Map::new();
             let _ = m.insert(1, 10);
             let _ = m.insert(2, 20);
             let keys = m.keys().fold(0, |a, k| a + *k);
             let values = m.values().fold(0, |a, v| a + *v);
             @print(\"{keys} {values}\");"
        ),
        "3 30"
    );
}
