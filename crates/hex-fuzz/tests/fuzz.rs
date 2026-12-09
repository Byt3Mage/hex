//! Short runs of the fuzzer, as part of the tests: the same cases every
//! time, so a bug it finds stays found until it is fixed. Longer runs, with
//! other seeds, are `cargo run --profile fuzz -p hex-fuzz -- [--deep]
//! <cases> <seed>`.

use std::process::Command;

#[test]
fn a_short_run_finds_nothing() {
    let output = Command::new(env!("CARGO_BIN_EXE_hex-fuzz"))
        .args(["200", "1"])
        .output()
        .expect("the fuzzer runs");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
}

#[test]
fn a_short_deep_run_finds_nothing() {
    let output = Command::new(env!("CARGO_BIN_EXE_hex-fuzz"))
        .args(["--deep", "60", "1"])
        .output()
        .expect("the fuzzer runs");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
}
