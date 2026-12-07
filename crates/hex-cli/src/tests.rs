//! Tests of `hex` on programs written to a fresh directory.

use std::{
    cell::RefCell,
    path::{Path, PathBuf},
    rc::Rc,
};

use hex_runtime::Output;

use crate::run::{Failure, at_compile_time, program};

/// Output that is dropped.
fn nowhere() -> Output {
    Box::new(|_| {})
}

/// Output kept in the buffer given back, to read once the program stops.
fn captured() -> (Output, Rc<RefCell<Vec<u8>>>) {
    let buffer = Rc::new(RefCell::new(Vec::new()));
    let sink = buffer.clone();
    (
        Box::new(move |bytes| sink.borrow_mut().extend_from_slice(bytes)),
        buffer,
    )
}

/// A fresh directory holding `files`, each a path and its text.
fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("hex-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().expect("files are in the directory")).expect("temp is writable");
        std::fs::write(&path, text).expect("temp is writable");
    }
    dir
}

/// The message `hex` stops with for `path`.
fn failure(path: &Path) -> String {
    match program(path, nowhere()) {
        Ok(result) => panic!("{} ran, giving {result:?}", path.display()),
        Err(failure) => failure.to_string(),
    }
}

#[test]
fn a_package_with_modules_and_a_dependency_runs() {
    let dir = project(
        "deps",
        &[
            (
                "game.hxl",
                "pub fn main(): int { physics::step(1) + math::twice(20) + package::physics::collide::hit() }",
            ),
            ("game/physics.hxl", "pub fn step(x: int): int { x + 1 }"),
            ("game/physics/collide.hxl", "pub fn hit(): int { super::step(0) * 100 }"),
            ("game.toml", "dependencies = [\"math/math.hxl\"]"),
            ("math/math.hxl", "pub fn twice(x: int): int { x * 2 }"),
        ],
    );
    assert_eq!(program(&dir.join("game.hxl"), nowhere()).ok().flatten(), Some(142));
    assert_eq!(program(&dir.join("game.toml"), nowhere()).ok().flatten(), Some(142));
}

#[test]
fn a_single_file_runs_alone() {
    let dir = project(
        "single",
        &[("script.hxl", "pub fn main() {}"), ("other.hxl", "this is not code")],
    );
    assert_eq!(program(&dir.join("script.hxl"), nowhere()).ok(), Some(None));
}

#[test]
fn what_cannot_run_is_reported() {
    let dir = project(
        "failures",
        &[
            ("circle.hxl", "pub fn main() {}"),
            ("circle.toml", "dependencies = [\"back/back.hxl\"]"),
            ("back/back.hxl", ""),
            ("back/back.toml", "dependencies = [\"../circle.hxl\"]"),
            ("odd.hxl", "pub fn main() {}"),
            ("odd.toml", "deps = []"),
            ("private.hxl", "fn main(): int { 1 }"),
            ("fn.hxl", ""),
            (
                "bounds.hxl",
                "pub fn main(): int { let a = [1, 2, 3]; let i = 5; a[i] }",
            ),
        ],
    );
    assert!(failure(&dir.join("circle.hxl")).starts_with("`circle` depends on"));
    assert!(failure(&dir.join("odd.hxl")).ends_with("unknown key `deps`"));
    assert_eq!(
        failure(&dir.join("private.hxl")),
        "`private` has no `pub fn main()` returning `void` or `int`"
    );
    assert!(failure(&dir.join("fn.hxl")).contains("cannot be a package"));
    assert!(matches!(
        program(&dir.join("absent.hxl"), nowhere()),
        Err(Failure::NoRoot { .. })
    ));
    assert_eq!(
        failure(&dir.join("bounds.hxl")),
        "the program stopped: an index or range was out of bounds"
    );
}

/// The number after `// Prints ` in `text`, the result an example says
/// its `main` gives.
fn promised(text: &str) -> Option<i64> {
    let rest = text.lines().find_map(|line| line.strip_prefix("// Prints "))?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

/// Every example runs, on the VM and at compile time, with the same result
/// and the same output, except that an example calling a library's
/// syscall, which does not run at compile time, runs on the VM only.
/// The VM and the compile-time interpreter share only the front of the
/// compiler, so each checks the other's half. An example that says what it
/// prints, in a `// Prints N` line, must print that too.
#[test]
fn examples_run_alike_both_ways() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut checked = 0;
    for entry in std::fs::read_dir(&dir).expect("the examples folder is in the repository") {
        let path = entry.expect("the examples folder is readable").path();
        if path.extension().and_then(|e| e.to_str()) != Some("hxl") {
            continue;
        }
        let run = |result: Result<Option<i64>, Failure>, how: &str| match result {
            Ok(result) => result,
            Err(failure) => panic!("{} {how}: {failure}", path.display()),
        };
        let (vm_output, vm_text) = captured();
        let (comptime_output, comptime_text) = captured();
        let on_vm = run(program(&path, vm_output), "on the VM");
        let at_compile_time = match at_compile_time(&path, comptime_output) {
            Err(Failure::Comptime(message)) if message.contains("is not available at compile time") => {
                if let Some(expected) = promised(&std::fs::read_to_string(&path).expect("examples are text")) {
                    assert_eq!(on_vm, Some(expected), "{}", path.display());
                }
                checked += 1;
                continue;
            }
            result => run(result, "at compile time"),
        };
        assert_eq!(
            on_vm,
            at_compile_time,
            "{}: the VM and compile time disagree",
            path.display()
        );
        assert_eq!(
            String::from_utf8_lossy(&vm_text.borrow()),
            String::from_utf8_lossy(&comptime_text.borrow()),
            "{}: the VM and compile time print differently",
            path.display()
        );
        let text = std::fs::read_to_string(&path).expect("examples are text");
        if let Some(expected) = promised(&text) {
            assert_eq!(on_vm, Some(expected), "{}", path.display());
        }
        checked += 1;
    }
    assert!(checked > 0, "no examples were found");
}

#[test]
fn programs_use_hex_libraries() {
    let dir = project(
        "libraries",
        &[
            (
                "sleeps.hxl",
                "use time::sleep;\npub fn main(): int { sleep(1); time::sleep(-5); 7 }",
            ),
            (
                "declares.hxl",
                "#[syscall] fn teleport(x: int);\npub fn main() { teleport(1); }",
            ),
            ("time.hxl", "pub fn main() {}"),
        ],
    );
    assert_eq!(program(&dir.join("sleeps.hxl"), nowhere()).ok(), Some(Some(7)));
    // Only a library's package declares its syscalls.
    assert!(failure(&dir.join("declares.hxl")).contains("declared only in `core` and in libraries' packages"));
    // A program's package cannot take a library's name.
    assert!(matches!(
        program(&dir.join("time.hxl"), nowhere()),
        Err(Failure::SameName { name, .. }) if name == "time"
    ));
    // Syscalls do not run at compile time.
    assert!(matches!(
        at_compile_time(&dir.join("sleeps.hxl"), nowhere()),
        Err(Failure::Comptime(message)) if message.contains("the syscall `time::sleep` is not available at compile time")
    ));
}
