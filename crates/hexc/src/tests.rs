use std::{
    fs,
    path::{Path, PathBuf},
    process::Command as Process,
    sync::atomic::{AtomicU32, Ordering},
};

use hex_compiler::{
    config::Settings,
    target::{Arch, Os, Target},
};

use crate::{
    Failure,
    args::{Command, Package, parse},
    build, discover, expand, load, manifest,
    manifest::Manifest,
    new, report,
};

/// A directory of its own, which goes when the test ends
struct Dir(PathBuf);

impl Dir {
    fn new() -> Dir {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let number = COUNT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("hexc_{}_{number}", std::process::id()));
        fs::create_dir_all(&path).expect("a directory can be made");
        Dir(path)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().expect("it is in one")).expect("a directory can be made");
        fs::write(&path, text).expect("a file can be written");
        path
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parsed(line: &str) -> Result<Command, String> {
    let words: Vec<String> = line.split_whitespace().map(str::to_string).collect();
    parse(&words)
}

/// The program with this root file, built for any processor
fn build_for_any(root: &Path, release: bool) -> Result<PathBuf, Failure> {
    build::program(root, load::program(root, Target::HOST, &Settings::new())?, release)
}

#[test]
fn command_lines() {
    let path = |path: &str| Some(PathBuf::from(path));
    let package = |path| Package { path, ..Package::default() };
    let run = |path, release, args: &[&str]| {
        let args = args.iter().map(|arg| arg.to_string()).collect();
        Ok(Command::Run { package: package(path), release, args })
    };
    assert_eq!(parsed(""), Ok(Command::Help));
    assert_eq!(parsed("run"), run(None, false, &[]));
    assert_eq!(parsed("a.hxl"), run(path("a.hxl"), false, &[]));
    assert_eq!(
        parsed("run --release a -- b --release"),
        run(path("a"), true, &["b", "--release"])
    );
    assert_eq!(
        parsed("build a.toml --release"),
        Ok(Command::Build { package: package(path("a.toml")), release: true })
    );
    assert_eq!(parsed("check"), Ok(Command::Check(package(None))));
    let native = Package {
        path: path("a"),
        cpu: Some("native".to_string()),
        ..Package::default()
    };
    assert_eq!(
        parsed("build --cpu native a --release"),
        Ok(Command::Build { package: native, release: true })
    );
    let settings = [("a::N", "2"), ("a::T", "b=c")].map(|(name, text)| (name.to_string(), text.to_string()));
    assert_eq!(
        parsed("check --set a::N=1 --set a::T=b=c --set a::N=2"),
        Ok(Command::Check(Package {
            settings: settings.into(),
            ..Package::default()
        }))
    );
    assert_eq!(parsed("shaders a"), Ok(Command::Shaders(package(path("a")))));
    let expand = |path, only: Option<&str>| {
        let only = only.map(str::to_string);
        Ok(Command::Expand { package: package(path), only })
    };
    assert_eq!(parsed("expand"), expand(None, None));
    assert_eq!(parsed("expand --only game::At a"), expand(path("a"), Some("game::At")));
    for (line, wrong) in [
        ("foo", "there is no command `foo`"),
        ("new", "`new` needs the path of the new package"),
        ("run a b", "`b` is one argument too many"),
        ("run --fast", "there is no `--fast`"),
        ("check --release", "`check` has no `--release`"),
        ("check --only a", "`check` has no `--only`"),
        (
            "run --set",
            "`--set` needs a constant and its value, as `game::NUM_THREADS=8`",
        ),
        (
            "run --set a",
            "`a` is no constant and its value, as `game::NUM_THREADS=8` is",
        ),
        (
            "run --set =1",
            "`=1` is no constant and its value, as `game::NUM_THREADS=8` is",
        ),
        ("new a --cpu native", "`new` has no `--cpu`"),
        (
            "check --target",
            "`--target` needs the name of a target, as `x86_64-linux`",
        ),
        ("run a --cpu", "`--cpu` needs the name of a processor, as `native`"),
        ("run --release a --release", "`--release` is there twice"),
        ("build -- a", "only `run` has arguments for the program"),
    ] {
        assert_eq!(parsed(line), Err(wrong.to_string()), "{line}");
    }
}

// rule: 4.1.8, 10.22.13
#[test]
fn manifests() {
    let dir = Dir::new();
    let root = dir.write("game.hxl", "");
    assert!(manifest::of(&root).expect("none is needed").dependencies.is_empty());
    dir.write(
        "game.toml",
        "dependencies = [\"std\", \"../math/math.hxl\"]\ntarget = \"arm-none\"\ncpu = \"cortex-m7\"\n\
         [link]\nz = { windows = \"zlib\", linux = \"z1\" }\ny = {}",
    );
    let found = manifest::of(&root).expect("a right one");
    let math = dir.0.join("../math/math.hxl");
    assert_eq!(found.dependencies, [manifest::libraries().join("std.hxl"), math]);
    assert_eq!(found.links.len(), 2);
    assert_eq!(found.links[&(Os::Windows, "z".to_string())], "zlib");
    assert_eq!(
        (found.target.as_deref(), found.cpu.as_deref()),
        (Some("arm-none"), Some("cortex-m7"))
    );
    for (text, wrong) in [
        ("dependencies = 1", "`dependencies` is a list"),
        (
            "dependencies = [1]",
            "a dependency is a text: the path of a root file, or the name of a library",
        ),
        ("name = \"a\"", "there is no key `name`"),
        (
            "set.a.N = [1]",
            "the value of `a::N` is a number, a text, `true`, or `false`",
        ),
        ("target = 1", "`target` is a name"),
        (
            "link.z = \"a\"",
            "`link.z` gives a name for each operating system, as `windows = \"vulkan-1\"`",
        ),
        ("link.z.win = \"a\"", "`link.z`: there is no operating system `win`"),
    ] {
        dir.write("game.toml", text);
        let Err(Failure::Manifest { reason, .. }) = manifest::of(&root) else { panic!("{text}") };
        assert_eq!(reason, wrong);
    }
    dir.write("game.toml", "dependencies = [\"sound\"]");
    let Err(Failure::Manifest { reason, .. }) = manifest::of(&root) else {
        panic!("there is no such library")
    };
    assert!(reason.starts_with("there is no library `sound` in `"), "{reason}");
}

/// A library that two packages use by its name and by its path is one package.
// rule: 4.1.8
#[test]
fn a_library_is_a_package_like_any_other() {
    let dir = Dir::new();
    let std = manifest::libraries().join("std.hxl");
    let root = dir.write(
        "game.hxl",
        "use loud::shout;\nuse std::print;\npub fn main() { print(\"a\"); shout(); }\n",
    );
    dir.write("game.toml", "dependencies = [\"std\", \"loud.hxl\"]");
    dir.write("loud.hxl", "use std::print;\npub fn shout() { print(\"b\"); }\n");
    dir.write("loud.toml", &format!("dependencies = ['{}']", std.display()));
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("it can be read");
    // `game`, `loud`, `std`, and `base`, which `std` uses
    assert_eq!(loaded.all.len(), 4);
    assert_eq!(report::checked(&mut loaded).expect("it has no errors"), "");
}

// rule: 4.1.1, 4.1.8, 4.1.9, 14.5.4
#[test]
fn a_program_of_two_packages() {
    let dir = Dir::new();
    let root = dir.write("game/game.hxl", "use math::twice;\npub fn main(): i32 { twice(21) }\n");
    dir.write("game/game.toml", "dependencies = [\"std\", \"../math/math.hxl\"]");
    dir.write("math/math.hxl", "pub fn twice(x: i32): i32 { x * 2 }\n");
    let sub = dir.0.join("game/art");
    fs::create_dir_all(&sub).expect("a directory can be made");
    let found = discover::root(Some(&sub)).expect("it is above");
    assert_eq!(found.file_name(), root.file_name());
    match build_for_any(&root, false) {
        Ok(built) => {
            let status = Process::new(&built).status().expect("what is built can run");
            assert_eq!(status.code(), Some(42));
            // Nothing changed, so it is the same file.
            let time = |path: &Path| {
                fs::metadata(path)
                    .and_then(|data| data.modified())
                    .expect("it is there")
            };
            let before = time(&built);
            assert_eq!(time(&build_for_any(&root, false).expect("it was built before")), before);
        }
        Err(Failure::NoCompiler) => {}
        Err(failure) => panic!("{failure}"),
    }
    dir.write("math/math.toml", "dependencies = [\"../game/game.hxl\"]");
    let Err(Failure::File { reason, .. }) = load::program(&root, Target::HOST, &Settings::new()).map(|_| ()) else {
        panic!("a cycle")
    };
    assert_eq!(reason, "the dependency would make a cycle");
}

// rule: 4.1.8
#[test]
fn a_library_is_checked_and_not_run() {
    let dir = Dir::new();
    let root = dir.write("math/math.hxl", "pub fn twice(x: i32): i32 { x * 2 }\n");
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("a package");
    assert_eq!(report::checked(&mut loaded).expect("it has no errors"), "");
    assert!(matches!(build_for_any(&root, false), Err(Failure::Library(_))));
}

#[test]
fn errors_show_the_source() {
    let dir = Dir::new();
    let root = dir.write("a.hxl", "fn f() {\n\tx: i32 = true;\n}\n");
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("a package");
    let Err(Failure::Program(shown)) = report::checked(&mut loaded) else { panic!("it has an error") };
    let wanted = format!(
        "error: expected `i32`, and this is `bool`\n --> {}:2:11\n  |\n2 | \tx: i32 = true;\n  | \t         ^^^^\n\n1 error",
        root.display()
    );
    assert_eq!(shown, wanted);
}

#[test]
fn a_package_is_expanded() {
    let dir = Dir::new();
    let root = dir.write(
        "game.hxl",
        "fn twice(x: Tokens): Tokens { quote { $x * 2 } }\npub fn main(): i32 { art::size() }\n",
    );
    dir.write(
        "art.hxl",
        "pub fn size(): i32 { @super::twice(1 + 2) }\npub fn none() {}\n",
    );
    dir.write(
        "game/art.hxl",
        "pub fn size(): i32 { @super::twice(1 + 2) }\npub fn none() {}\n",
    );
    dir.write("game.toml", "");
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("it can be read");
    let size = "pub fn size(): i32 { (1 + 2) * 2 }\n";
    let whole = expand(&mut loaded, None).expect("it has no errors");
    // The path of the file is above it, and those without a call are left out.
    let (path, text) = whole.split_once('\n').expect("it has lines");
    assert!(path.starts_with("// ") && path.ends_with("art.hxl"), "{path}");
    assert_eq!(text, format!("{size}pub fn none() {{}}\n"));
    assert_eq!(
        expand(&mut loaded, Some("art::size".to_string())).ok().as_deref(),
        Some(size)
    );
    let missing = expand(&mut loaded, Some("art::other".to_string()));
    assert!(matches!(missing, Err(Failure::NoDeclaration(name)) if name == "art::other"));
}

// rule: 14.9.1
#[test]
fn shaders_are_written_to_files() {
    let dir = Dir::new();
    let text = "use gpu::{compute, Compute, SliceMut, ThreadId};
        struct Args { out: SliceMut(u32) }
        fn fill(mut a: Args, id: ThreadId) { if id.x < a.out.len() { a.out[id] = id.x; } }
        const FILL: [Compute(Args); 2] = [compute(fill, [8]), compute(fill, [64])];
        pub fn main() { _ := &FILL; }";
    let root = dir.write("game/game.hxl", text);
    dir.write("game/game.toml", "dependencies = [\"gpu\"]");
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("a package");
    assert_eq!(report::checked(&mut loaded).expect("it has no errors"), "");
    let written = build::shaders(&root, &loaded).expect("they can be written");
    let names: Vec<_> = written.iter().filter_map(|path| path.file_name()?.to_str()).collect();
    assert_eq!(names, ["game.FILL.spv", "game.FILL.2.spv"]);
    for path in written {
        let bytes = fs::read(path).expect("it is there");
        assert_eq!(bytes[..4], [3, 2, 0x23, 7]);
    }
}

#[test]
fn a_new_package_builds() {
    let dir = Dir::new();
    let root = new::package(&dir.0.join("game")).expect("a new directory");
    let mut loaded = load::program(&root, Target::HOST, &Settings::new()).expect("a package");
    assert_eq!(report::checked(&mut loaded).expect("it has no errors"), "");
    assert!(loaded.db.program(loaded.package).is_ok());
    assert!(matches!(new::package(&dir.0.join("game")), Err(Failure::Exists(_))));
    assert!(matches!(new::package(&dir.0.join("fn")), Err(Failure::BadName(_))));
}

/// What C calls on its own is compiled once, for builds of both kinds.
// rule: 14.3.2
#[test]
fn routines_are_compiled_once() {
    let dir = Dir::new();
    let root = dir.write("a.hxl", "pub fn main(): i32 { 0 }\n");
    dir.write("a.toml", "dependencies = [\"std\"]\n");
    let object = dir.0.join(".hex/routines.o");
    let when = || {
        std::fs::metadata(&object)
            .and_then(|data| data.modified())
            .expect("it is there")
    };
    match build_for_any(&root, false) {
        Err(Failure::NoCompiler) => return,
        built => _ = built.expect("it can be built"),
    }
    let first = when();
    build_for_any(&root, true).expect("it can be built");
    assert_eq!(when(), first);

    // For other processors they are not the same.
    let native = Target::HOST.for_processor("native").expect("there is one");
    let loaded = load::program(&root, native, &Settings::new()).expect("it can be read");
    build::program(&root, loaded, true).expect("it can be built");
    let is_same = native == Target::HOST;
    assert_eq!(when() == first, is_same);
}

// rule: 14.1.12
#[test]
fn what_a_program_is_for() {
    let for_what = |command: [Option<&str>; 2], manifest: [Option<&str>; 2]| {
        let [target, cpu] = command.map(|name| name.map(str::to_string));
        let package = Package { target, cpu, ..Package::default() };
        let [target, cpu] = manifest.map(|name| name.map(str::to_string));
        super::target(&package, Manifest { target, cpu, ..Manifest::default() })
    };
    let arm = Target::new(Arch::Aarch64, Os::Freestanding);
    let later = arm.for_processor("armv8.1-a").expect("it is one");
    let own = [Some("aarch64-none"), Some("armv8.1-a")];
    assert_eq!(for_what([None; 2], [None; 2]).ok(), Some(Target::HOST));
    assert_eq!(for_what([None; 2], own).ok(), Some(later));
    assert_eq!(for_what([None, Some("armv8-a")], own).ok(), Some(arm));
    // The processor in the manifest is one of the target there.
    let riscv = Target::new(Arch::Riscv64, Os::Linux);
    assert_eq!(for_what([Some("riscv64-linux"), None], own).ok(), Some(riscv));
    assert!(matches!(
        for_what([Some("riscv"), None], own),
        Err(Failure::NoTarget { .. })
    ));
    assert!(matches!(
        for_what([Some("riscv64-linux"), Some("a")], own),
        Err(Failure::NoProcessor { .. })
    ));
}

/// Each target has a directory of its own, and what is there is for its instruction set.
// rule: 14.1.12, 14.5.5
#[test]
fn programs_for_other_machines() {
    // It may name a compiler for this machine alone.
    if std::env::var_os("CC").is_some() {
        return;
    }
    let dir = Dir::new();
    let root = dir.write("a.hxl", "pub fn main(): i32 { 0 }\n");
    dir.write("a.toml", "dependencies = [\"std\"]\n");
    let alone = dir.write(
        "b.hxl",
        "#[naked, unsafe(export_name(\"_start\"))] pub extern \"C\" fn start(): never { unsafe { asm aarch64 { again: b again; } } }\n",
    );
    for (root, name, machine) in [
        (&root, "riscv64-linux", 243),
        (&root, "aarch64-linux", 183),
        (&alone, "aarch64-none", 183),
    ] {
        let target = Target::named(name).expect("it is one");
        if target.is_host() {
            continue;
        }
        let loaded = load::program(root, target, &Settings::new()).expect("it can be read");
        let built = match build::program(root, loaded, true) {
            // Some builds of clang are for few targets, and lld is not always there.
            Err(Failure::NoClang(_)) => return,
            Err(Failure::Refused { output, .. })
                if ["unable to create target", "invalid linker"]
                    .iter()
                    .any(|said| output.contains(said)) =>
            {
                return;
            }
            built => built.expect("it can be built"),
        };
        assert!(built.starts_with(dir.0.join(".hex").join(name)), "{}", built.display());
        let whole = fs::read(&built).expect("it is there");
        assert_eq!((&whole[..4], whole[18]), (b"\x7fELF".as_slice(), machine));
    }
}

// rule: 14.1.9, 14.1.11
#[test]
fn constants_are_set() {
    let dir = Dir::new();
    dir.write("math.hxl", "#[config] pub const PLACES: i32 = 1;\n");
    dir.write("math.toml", "[set.math]\nPLACES = 100\n");
    let root = dir.write(
        "a.hxl",
        "#[config] const N: i32 = 1;\npub fn main(): i32 { (N * 10) + math::PLACES }\n",
    );
    let status = |manifest: &str, settings: &[(&str, &str)]| {
        dir.write("a.toml", &format!("dependencies = [\"std\", \"math.hxl\"]\n{manifest}"));
        let settings: Settings = settings
            .iter()
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect();
        let built = match load::program(&root, Target::HOST, &settings) {
            Ok(loaded) => build::program(&root, loaded, false),
            Err(Failure::Program(said)) => return Err(said),
            Err(failure) => panic!("{failure}"),
        };
        match built {
            Err(Failure::NoCompiler) => Ok(None),
            built => {
                let ran = Process::new(built.expect("it can be built")).status();
                Ok(Some(ran.expect("it can run").code().expect("it ends")))
            }
        }
    };
    let Ok(Some(first)) = status("", &[]) else { return };
    // What the manifest of `math` sets is for when it is the program.
    assert_eq!(first, 11);
    let manifest = "[set]\na.N = 2\nmath.PLACES = 3\n";
    assert_eq!(status(manifest, &[]), Ok(Some(23)));
    assert_eq!(status(manifest, &[("a::N", "4")]), Ok(Some(43)));
    assert_eq!(
        status(manifest, &[("a::M", "4"), ("math::PLACES", "x")]),
        Err("error: there is no constant `a::M`\n\
             error: `x` is not a value of `i32`, the type of `math::PLACES`"
            .to_string())
    );
}

// rule: 14.8.1
#[test]
#[cfg(target_arch = "x86_64")]
fn the_assembler_is_heard_at_the_source() {
    let dir = Dir::new();
    let text = "pub fn main(): i32 {\n    unsafe {\n        asm x86_64 {\n            nop;\n\n            bogus eax, 1;\n        }\n    }\n    0\n}\n";
    let root = dir.write("a.hxl", text);
    dir.write("a.toml", "dependencies = [\"std\"]\n");
    let said = match build_for_any(&root, false) {
        Err(Failure::NoCompiler) => return,
        Err(failure) => failure.to_string(),
        Ok(_) => panic!("there is no such instruction"),
    };
    assert!(said.starts_with("error: the assembler says: "), "{said}");
    let shown = format!(
        " --> {}:6\n  |\n6 |             bogus eax, 1;\n  |             ^^^^^^^^^^^^^\n",
        root.display()
    );
    assert!(said.contains(&shown) && said.ends_with("\n1 error"), "{said}");
}
