//! Tests of `hex` on programs written to a fresh directory.

use std::path::{Path, PathBuf};

use hex_link::LibraryFile;

use crate::{
    cache::Cache,
    run::{Failure, at_compile_time, library, program},
};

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
    match program(path, &mut (), Cache::Off) {
        Ok(result) => panic!("{} ran, giving {result:?}", path.display()),
        Err(failure) => failure.to_string(),
    }
}

// rule: 4.1.1, 4.1.8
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
    assert_eq!(
        program(&dir.join("game.hxl"), &mut (), Cache::Off).ok().flatten(),
        Some(142)
    );
    assert_eq!(
        program(&dir.join("game.toml"), &mut (), Cache::Off).ok().flatten(),
        Some(142)
    );
}

// rule: 12.6.8
#[test]
fn a_single_file_runs_alone() {
    let dir = project(
        "single",
        &[("script.hxl", "pub fn main() {}"), ("other.hxl", "this is not code")],
    );
    assert_eq!(program(&dir.join("script.hxl"), &mut (), Cache::Off).ok(), Some(None));
}

// rule: 4.1.9, 12.6.8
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
            ("twins.hxl", "pub fn main() {}"),
            ("twins.toml", "dependencies = [\"a/same.hxl\", \"b/same.hxl\"]"),
            ("a/same.hxl", ""),
            ("b/same.hxl", ""),
            ("fn.hxl", ""),
            (
                "bounds.hxl",
                "pub fn main(): int { let a = [1, 2, 3]; let i = 5; a[i] }",
            ),
        ],
    );
    assert!(failure(&dir.join("circle.hxl")).starts_with("`circle` depends on"));
    assert!(failure(&dir.join("odd.hxl")).ends_with("unknown key `deps`"));
    // Two packages of one program cannot share a name.
    assert!(matches!(
        program(&dir.join("twins.hxl"), &mut (), Cache::Off),
        Err(Failure::SameName { name, .. }) if name == "same"
    ));
    assert_eq!(
        failure(&dir.join("private.hxl")),
        "`private` has no `pub fn main()` returning `void` or `int`"
    );
    assert!(failure(&dir.join("fn.hxl")).contains("cannot be a package"));
    assert!(matches!(
        program(&dir.join("absent.hxl"), &mut (), Cache::Off),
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

// rule: 12.6.6, 12.7.1, 12.8.1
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
        let mut vm_text = Vec::new();
        let mut comptime_text = Vec::new();
        let on_vm = run(program(&path, &mut vm_text, Cache::Off), "on the VM");
        let at_compile_time = match at_compile_time(&path, &mut comptime_text, Cache::Off) {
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
            String::from_utf8_lossy(&vm_text),
            String::from_utf8_lossy(&comptime_text),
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

// rule: 4.1.8, 12.3.4, 12.6.7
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
    assert_eq!(
        program(&dir.join("sleeps.hxl"), &mut (), Cache::Off).ok(),
        Some(Some(7))
    );
    // Only a library's package declares its syscalls.
    assert!(failure(&dir.join("declares.hxl")).contains("declared only in `core` and in libraries' packages"));
    // A program's package cannot take a library's name.
    assert!(matches!(
        program(&dir.join("time.hxl"), &mut (), Cache::Off),
        Err(Failure::SameName { name, .. }) if name == "time"
    ));
    // Syscalls do not run at compile time.
    assert!(matches!(
        at_compile_time(&dir.join("sleeps.hxl"), &mut (), Cache::Off),
        Err(Failure::Comptime(message)) if message.contains("the syscall `time::sleep` is not available at compile time")
    ));
}

/// A library `physics`, depending on `math`, with a function of each kind
/// other packages use: a plain export, a generic one, and a constant
/// computed at compile time.
const PHYSICS: &str = "pub fn step(x: int): int { math::twice(x) + 1 }
    pub fn first<T: type(Copy)>(a: T, b: T): T { a }
    pub const G: int = math::twice(5);";

const MATH: &str = "pub fn twice(x: int): int { x * 2 }";

const GAME: &str = "pub fn main(): int { physics::step(3) + physics::first(100, 0) + physics::G }";

/// Builds `physics.hxlib` in its own project, with `math` as `math`, and
/// gives the file's bytes.
fn physics_library(name: &str, math: &str) -> Vec<u8> {
    let dir = project(
        name,
        &[
            ("physics.hxl", PHYSICS),
            ("physics.toml", "dependencies = [\"math/math.hxl\"]"),
            ("math/math.hxl", math),
        ],
    );
    let written = library(&dir.join("physics.hxl"), Cache::Off).expect("`physics` compiles");
    assert_eq!(written, dir.join("physics.hxlib"));
    std::fs::read(written).expect("the library file is written")
}

// rule: 4.1.8, 12.2.5, 12.2.6
#[test]
fn a_library_file_is_a_dependency() {
    let bytes = physics_library("lib-build", MATH);
    let file = LibraryFile::decode(&bytes).expect("the file reads back");
    assert_eq!(
        (file.name.as_str(), file.dependencies.as_slice()),
        ("physics", &["math".to_string()][..])
    );
    let dir = project(
        "lib-use",
        &[
            ("game.hxl", GAME),
            (
                "game.toml",
                "dependencies = [\"vendor/physics.hxlib\", \"math/math.hxl\"]",
            ),
            ("math/math.hxl", MATH),
        ],
    );
    std::fs::create_dir_all(dir.join("vendor")).expect("temp is writable");
    std::fs::write(dir.join("vendor/physics.hxlib"), &bytes).expect("temp is writable");
    // 7 from `step`, 100 from `first`, instantiated from the file's source,
    // and 10 from `G`, computed from it.
    assert_eq!(
        program(&dir.join("game.hxl"), &mut (), Cache::Off).ok().flatten(),
        Some(117)
    );
    // A library file's dependencies must be packages of the program.
    std::fs::write(dir.join("game.toml"), "dependencies = [\"vendor/physics.hxlib\"]").expect("temp is writable");
    assert!(failure(&dir.join("game.hxl")).contains("it depends on `math`, which is not a package of the program"));
    // Bytes that are no library file are reported as such.
    std::fs::write(dir.join("vendor/physics.hxlib"), b"not a library").expect("temp is writable");
    assert!(failure(&dir.join("game.hxl")).contains("the bytes are not an encoded library file"));
}

// rule: 12.2.7
#[test]
fn a_stale_library_file_is_compiled_from_its_sources() {
    // Built against a `math` that triples, then used with one that doubles.
    let bytes = physics_library("stale-build", "pub fn twice(x: int): int { x * 3 }");
    let dir = project(
        "stale-use",
        &[
            ("game.hxl", GAME),
            ("game.toml", "dependencies = [\"physics.hxlib\", \"math/math.hxl\"]"),
            ("math/math.hxl", MATH),
        ],
    );
    std::fs::write(dir.join("physics.hxlib"), &bytes).expect("temp is writable");
    // Its unit, which calls a tripling `math`, does not fit, so `physics`
    // is compiled again and the program sees the `math` it has.
    assert_eq!(
        program(&dir.join("game.hxl"), &mut (), Cache::Off).ok().flatten(),
        Some(117)
    );
}

// rule: 12.2.8
#[test]
fn the_build_cache_keeps_units_that_still_fit() {
    let dir = project(
        "cache",
        &[
            ("game.hxl", "pub fn main(): int { util::value() }"),
            ("game.toml", "dependencies = [\"util/util.hxl\"]"),
            ("util/util.hxl", "pub fn value(): int { 1 }"),
        ],
    );
    let game = dir.join("game.hxl");
    assert_eq!(program(&game, &mut (), Cache::Beside).ok().flatten(), Some(1));
    let kept = dir.join(".hex/util.hxlib");
    let file = LibraryFile::decode(&std::fs::read(&kept).expect("`util` is kept")).expect("the file reads back");
    assert!(dir.join(".hex/game.hxlib").exists(), "every package compiled is kept");

    // A unit kept for `util` is used as long as it fits: one compiled from
    // other sources, under the header of the kept one, answers for `util`.
    let other = project("cache-other", &[("util.hxl", "pub fn value(): int { 2 }")]);
    let other = LibraryFile::decode(
        &std::fs::read(library(&other.join("util.hxl"), Cache::Off).expect("it compiles")).expect("it is written"),
    )
    .expect("the file reads back");
    let planted = LibraryFile { unit: other.unit, ..file.clone() };
    std::fs::write(&kept, planted.encode().expect("the file encodes")).expect("temp is writable");
    assert_eq!(program(&game, &mut (), Cache::Beside).ok().flatten(), Some(2));

    // Once `util` changes, its kept unit no longer fits and it is compiled.
    std::fs::write(dir.join("util/util.hxl"), "pub fn value(): int { 3 }").expect("temp is writable");
    assert_eq!(program(&game, &mut (), Cache::Beside).ok().flatten(), Some(3));
    // Without the cache, every package is compiled.
    std::fs::remove_dir_all(dir.join(".hex")).expect("the cache can be deleted");
    assert_eq!(program(&game, &mut (), Cache::Off).ok().flatten(), Some(3));
    assert!(!dir.join(".hex").exists(), "nothing is kept without the cache");
}
