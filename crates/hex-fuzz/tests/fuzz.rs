//! A short run of the fuzzer, as part of the tests: the same cases every
//! time, so a bug it finds stays found until it is fixed. Longer runs, with
//! other seeds, are `cargo run --release -p hex-fuzz -- <cases> <seed>`.

use std::process::Command;

#[test]
fn a_short_run_finds_nothing() {
    let output = Command::new(env!("CARGO_BIN_EXE_hex-fuzz"))
        .args(["200", "1"])
        .output()
        .expect("the fuzzer runs");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
}
