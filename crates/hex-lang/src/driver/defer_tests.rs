//! `defer` (spec 9.11), end to end: each program's `main` runs on the VM
//! and in the compile-time interpreter, which must print the same text.

use super::format_tests::printed;

#[test]
fn defers_run_on_every_exit_last_first() {
    let src = "
        fn f(n: int): int {
            defer @print(\"f \");
            var i = 0;
            while i < n {
                defer @print(\"i{i} \");
                i += 1;
                if i == 2 { continue; }
                if i == 4 { break; }
                @print(\"b{i} \");
            }
            {
                defer @print(\"2 \");
                defer @print(\"1 \");
                @print(\"block \");
            }
            if n > 3 { return i * 10; }
            i
        }
        pub fn main() {
            let a = f(2);
            @println(\"= {a}\");
            let b = f(9);
            @println(\"= {b}\");
        }";
    assert_eq!(
        printed(src),
        "b1 i1 i2 block 1 2 f = 2\nb1 i1 i2 b3 i3 i4 block 1 2 f = 40\n"
    );
}

#[test]
fn defers_run_when_try_leaves() {
    let src = "
        fn g(o: ?int): ?int {
            defer @print(\"g \");
            let x = try o;
            x + 1
        }
        pub fn main() { let c = g(null); let d = g(5); @print(\"{c:?} {d:?}\"); }";
    assert_eq!(printed(src), "g g null 6");
}

#[test]
fn defers_read_variables_at_the_exit() {
    // The block's value is taken before its defers run, and a `defer` not
    // reached yet does not run.
    let src = "
        pub fn main() {
            var v = 1;
            let r = { defer v = 100; v };
            var w = 0;
            {
                defer @print(\"w={w} \");
                w = 7;
                if w > 0 { @print(\"r={r} v={v} \"); }
            }
            loop {
                break;
                defer @print(\"never\");
            }
        }";
    assert_eq!(printed(src), "r=1 v=100 w=7 ");
}
