//! Embedding end to end: a library's package calling its Rust syscalls and
//! natives with Rust types that are Hexlang types, Rust calling Hexlang
//! functions with Rust values, and a program's package naming a library's.

use hex_runtime::{
    Config, Error, HexFn, Runtime, finalizer_fn,
    library::{Builder, Context, Libraries, Library, Memory, Owned, Reply, Resource, ResourceRef},
    native_fn, syscall_fn,
    types::{HexList, HexString, HexType, Ref, RefMut, Slice, Str},
};
use hex_vm::Trap;

use super::{self as driver, Package, compile, render, test_support::database};

const GAME: &str = "pub struct Vec2 { pub x: f32, pub y: f32 }
    pub struct Big { pub a: [int; 10] }
    pub struct Player { pub pos: Vec2, pub hp: int, pub name: String }

    #[syscall] fn spawn(at: Vec2): int;
    #[syscall] fn log(msg: &str);
    #[syscall] fn named(n: int): String;
    #[syscall] fn grow(b: Big): Big;
    #[syscall] fn hurt(p: &mut Player, by: int);
    #[syscall] fn numbers(n: int): List(int);
    #[syscall] fn kept(n: int): String;
    #[native] fn held(n: int): String;
    #[native] fn length(v: Vec2): f32;
    #[syscall] fn total(xs: &[int], v: &List(int)): int;

    pub fn step(p: Vec2, dt: f32): Vec2 {
        log(\"step\");
        let id = spawn(p);
        Vec2 { x: p.x + dt, y: p.y + (id as f32) }
    }
    pub fn names(n: int): int { var total = 0; for i in 0..n { let s = named(i); total += s.len(); } total }
    pub fn bigs(k: int): int { let b = grow(Big { a: [k; 10] }); b.a[9] }
    pub fn fight(): int {
        var p = Player { pos: Vec2 { x: 0.0, y: 0.0 }, hp: 10, name: String::from(\"hero\") };
        hurt(&mut p, 3);
        if p.name.as_str() == \"hero!\" { p.hp } else { 0 - 1 }
    }
    pub fn sum(n: int): int { let v = numbers(n); var t = 0; for x in &v { t += *x; } t }
    pub fn keeps(n: int): bool { let s = kept(n); s.as_str() == \"keep me\" }
    pub fn holds(n: int): bool { let s = held(n); s.as_str() == \"keep me\" }
    pub fn len(v: Vec2): f32 { length(v) }
    pub fn wide(b: Big): Big { Big { a: [b.a[0] + 1; 10] } }
    pub fn totals(): int { let a = [1, 2, 3]; var v: List(int) = List::new(); v.push(10); v.push(20); total(&a, &v) }
    pub fn spawned_by_value(): int { let f = spawn; f(Vec2 { x: 0.0, y: 0.0 }) + f(Vec2 { x: 1.0, y: 1.0 }) }";

#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[hex(name = "game::Vec2")]
struct Vec2 {
    x: f32,
    y: f32,
}

#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[hex(name = "game::Big")]
struct Big {
    a: [i64; 10],
}

#[derive(Clone, Copy, HexType)]
#[hex(name = "game::Player")]
struct Player {
    pos: Vec2,
    hp: i64,
    name: HexString,
}

#[derive(Default)]
struct World {
    spawned: Vec<Vec2>,
    log: Vec<String>,
}

fn spawn(cx: &mut Context<World>, at: Vec2) -> Result<i64, Trap> {
    cx.state.spawned.push(at);
    Ok(cx.state.spawned.len() as i64)
}

fn log(cx: &mut Context<World>, msg: Str) -> Result<(), Trap> {
    let text = cx.str(msg)?.to_string();
    cx.state.log.push(text);
    Ok(())
}

fn named(cx: &mut Context<World>, n: i64) -> Result<HexString, Trap> {
    cx.new_string(&format!("enemy {n} {}", "x".repeat(200)), ())
}

fn grow(_: &mut Context<World>, b: Big) -> Result<Big, Trap> {
    Ok(Big { a: b.a.map(|v| v * 2) })
}

fn hurt(cx: &mut Context<World>, p: RefMut<Player>, by: i64) -> Result<(), Trap> {
    let mut player = cx.read(p)?;
    player.hp -= by;
    let name = format!("{}!", cx.text(player.name)?);
    player.name = cx.new_string(&name, p)?;
    cx.write(p, player)
}

fn numbers(cx: &mut Context<World>, n: i64) -> Result<HexList<i64>, Trap> {
    let items: Vec<i64> = (1..=n).collect();
    cx.new_list(&items, ())
}

/// Allocates a string, then enough garbage to fill the heap several times
/// over, keeping only the first string.
fn kept(cx: &mut Context<World>, n: i64) -> Result<HexString, Trap> {
    let first = cx.new_string("keep me", ())?;
    for _ in 0..n {
        cx.new_string(&"y".repeat(1000), first)?;
    }
    Ok(first)
}

/// The sum of `xs`, read in order, and the last element of `v`, read by
/// index.
fn total(cx: &mut Context<World>, xs: Slice<i64>, v: Ref<HexList<i64>>) -> Result<i64, Trap> {
    let mut sum = 0;
    for x in cx.iter(xs)? {
        sum += x?;
    }
    let v = cx.read(v)?;
    Ok(sum + cx.get(v, v.len() - 1)?)
}

/// `kept` as a native, which collects the same way.
fn held(mem: &mut Memory, n: i64) -> Result<HexString, Trap> {
    let first = mem.new_string("keep me", ())?;
    for _ in 0..n {
        mem.new_string(&"y".repeat(1000), first)?;
    }
    Ok(first)
}

fn length(_: &mut Memory, v: Vec2) -> Result<f32, Trap> {
    Ok(((v.x * v.x) + (v.y * v.y)).sqrt())
}

/// The library `game`: the package `GAME`, and the syscalls and natives it
/// declares, on a `World`.
struct Game;

/// `GAME` as the library's files.
const GAME_FILES: &[(&str, &str)] = &[("game.hxl", GAME)];

impl Library<World> for Game {
    fn install(b: &mut Builder<World>) {
        b.package("game", GAME_FILES)
            .syscall("game::spawn", syscall_fn!(spawn))
            .syscall("game::log", syscall_fn!(log))
            .syscall("game::named", syscall_fn!(named))
            .syscall("game::grow", syscall_fn!(grow))
            .syscall("game::hurt", syscall_fn!(hurt))
            .syscall("game::numbers", syscall_fn!(numbers))
            .syscall("game::kept", syscall_fn!(kept))
            .syscall("game::total", syscall_fn!(total))
            .native("game::held", native_fn!(held))
            .native("game::length", native_fn!(length));
    }
}

/// Compiles the packages `files` with the packages of `libraries` added,
/// or panics with the diagnostics.
fn compiled<S>(files: &[(&str, &str)], libraries: &Libraries<S>) -> Package {
    let mut db = database(files);
    for package in libraries.packages() {
        db.add_library(package.name, package.files)
            .expect("library package names are free");
    }
    match compile(&mut db) {
        Ok(program) => program,
        Err(diagnostics) => {
            let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
            panic!("{messages:#?}")
        }
    }
}

/// Compiles the library `game`, links it with `Game`, and runs `body` on a
/// runtime with 1 MiB of memory.
fn with_runtime(body: impl FnOnce(&mut Runtime<World>)) {
    let libraries = Builder::new()
        .with::<Game>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &libraries);
    let program = package.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &package.shapes, &libraries).expect("the runtime starts");
    body(&mut runtime);
}

#[test]
fn hexlang_calls_rust_and_rust_calls_hexlang() {
    with_runtime(|rt| {
        let mut world = World::default();
        let step: HexFn<(Vec2, f32), Vec2> = rt.function("game", "step").expect("`step` takes a Vec2 and an f32");
        let p = rt
            .call(&mut world, step, (Vec2 { x: 1.0, y: 2.0 }, 0.5))
            .expect("`step` runs");
        assert_eq!(p, Vec2 { x: 1.5, y: 3.0 });
        assert_eq!(world.spawned, vec![Vec2 { x: 1.0, y: 2.0 }]);
        assert_eq!(world.log, vec!["step".to_string()]);

        let len: HexFn<Vec2, f32> = rt.function("game", "len").expect("`len` takes a Vec2");
        assert_eq!(
            rt.call(&mut world, len, Vec2 { x: 3.0, y: 4.0 }).expect("`len` runs"),
            5.0
        );

        // A syscall as a function value makes the same syscall.
        let by_value: HexFn<(), i64> = rt.function("game", "spawned_by_value").expect("`spawned_by_value`");
        assert_eq!(
            rt.call(&mut world, by_value, ()).expect("`spawned_by_value` runs"),
            2 + 3
        );
    });
}

#[test]
fn values_wider_than_registers_pass_in_memory() {
    with_runtime(|rt| {
        let mut world = World::default();
        let bigs: HexFn<i64, i64> = rt.function("game", "bigs").expect("`bigs`");
        assert_eq!(rt.call(&mut world, bigs, 21).expect("`bigs` runs"), 42);

        let wide: HexFn<Big, Big> = rt.function("game", "wide").expect("`wide`");
        let b = rt.call(&mut world, wide, Big { a: [7; 10] }).expect("`wide` runs");
        assert_eq!(b, Big { a: [8; 10] });
    });
}

#[test]
fn syscalls_read_write_and_allocate() {
    with_runtime(|rt| {
        let mut world = World::default();
        let fight: HexFn<(), i64> = rt.function("game", "fight").expect("`fight`");
        assert_eq!(rt.call(&mut world, fight, ()).expect("`fight` runs"), 7);

        let sum: HexFn<i64, i64> = rt.function("game", "sum").expect("`sum`");
        assert_eq!(rt.call(&mut world, sum, 100).expect("`sum` runs"), 5050);

        let totals: HexFn<(), i64> = rt.function("game", "totals").expect("`totals`");
        assert_eq!(rt.call(&mut world, totals, ()).expect("`totals` runs"), 26);

        // 5000 strings of over 200 bytes are far more than 1 MiB holds.
        let names: HexFn<i64, i64> = rt.function("game", "names").expect("`names`");
        let expected: i64 = (0..5000).map(|n| format!("enemy {n} ").len() as i64 + 200).sum();
        assert_eq!(rt.call(&mut world, names, 5000).expect("`names` runs"), expected);
    });
}

#[test]
fn allocation_keeps_what_it_is_told_to() {
    with_runtime(|rt| {
        let mut world = World::default();
        // 3000 garbage strings of 1000 bytes fill the 1 MiB heap several
        // times inside one syscall, and then one native call, so each
        // collects there.
        let keeps: HexFn<i64, bool> = rt.function("game", "keeps").expect("`keeps`");
        assert!(rt.call(&mut world, keeps, 3000).expect("`keeps` runs"));
        let holds: HexFn<i64, bool> = rt.function("game", "holds").expect("`holds`");
        assert!(rt.call(&mut world, holds, 3000).expect("`holds` runs"));
    });
}

#[test]
fn types_are_checked_at_both_ends() {
    with_runtime(|rt| {
        let wrong = rt.function::<i64, i64>("game", "step");
        assert!(matches!(wrong, Err(Error::Signature { .. })));
        let missing = rt.function::<(), ()>("game", "nothing");
        assert!(matches!(missing, Err(Error::NoFunction { .. })));
    });

    // `game::spawn` is declared in Hexlang as taking a `Vec2`, and supplied
    // here taking an int; `game::length` is declared returning an `f32`, and
    // supplied returning an int. Every other function matches.
    fn bad_spawn(_: &mut Context<World>, _: i64) -> Result<i64, Trap> {
        Ok(0)
    }
    fn bad_length(_: &mut Memory, _: Vec2) -> Result<i64, Trap> {
        Ok(0)
    }
    /// `Game`, with `game::spawn` or `game::length` swapped for a bad one.
    fn install<const SPAWN: bool>(b: &mut Builder<World>) {
        let mut p = b.package("game", GAME_FILES);
        match SPAWN {
            true => p.syscall("game::spawn", syscall_fn!(bad_spawn)),
            false => p.syscall("game::spawn", syscall_fn!(spawn)),
        };
        p.syscall("game::log", syscall_fn!(log))
            .syscall("game::named", syscall_fn!(named))
            .syscall("game::grow", syscall_fn!(grow))
            .syscall("game::hurt", syscall_fn!(hurt))
            .syscall("game::numbers", syscall_fn!(numbers))
            .syscall("game::kept", syscall_fn!(kept))
            .syscall("game::total", syscall_fn!(total))
            .native("game::held", native_fn!(held));
        match SPAWN {
            true => p.native("game::length", native_fn!(length)),
            false => p.native("game::length", native_fn!(bad_length)),
        };
    }
    struct BadSpawn;
    impl Library<World> for BadSpawn {
        fn install(b: &mut Builder<World>) {
            install::<true>(b);
        }
    }
    struct BadLength;
    impl Library<World> for BadLength {
        fn install(b: &mut Builder<World>) {
            install::<false>(b);
        }
    }
    let good = Builder::new()
        .with::<Game>()
        .build()
        .expect("the paths are the library's");
    let bad_syscall = Builder::new()
        .with::<BadSpawn>()
        .build()
        .expect("the paths are the library's");
    let bad_native = Builder::new()
        .with::<BadLength>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &good);
    let program = package.program();
    let mismatched = |result: Result<_, driver::Error>| match result {
        Err(driver::Error::Mismatched { kind, path }) => Some((kind, path)),
        _ => None,
    };
    assert_eq!(
        mismatched(program.link(&bad_syscall)),
        Some(("syscall", "game::spawn".to_string()))
    );
    assert_eq!(
        mismatched(program.link(&bad_native)),
        Some(("native", "game::length".to_string()))
    );
    // Without the library, its natives and syscalls are not found.
    assert!(matches!(
        program.link(&Libraries::<World>::default()),
        Err(driver::Error::NotProvided { .. })
    ));
}

/// The package of the library `Counter`: syscalls on a count, and a
/// function of its own over them.
const COUNTER_FILES: &[(&str, &str)] = &[(
    "counter.hxl",
    "#[syscall] pub fn add(n: int): int;
    #[syscall] pub fn wait(): int;
    pub fn twice(n: int): int { add(n); add(n) }",
)];

/// A library with a package: `counter.add` adds to the count in the
/// embedder's state and gives the new count, and `counter.wait` suspends
/// the run with the count, giving the value the run resumes with.
struct Counter;

impl Library<i64> for Counter {
    fn install(b: &mut Builder<i64>) {
        b.package("counter", COUNTER_FILES)
            .syscall("counter::add", syscall_fn!(add_to))
            .syscall("counter::wait", syscall_fn!(wait));
    }
}

fn add_to(cx: &mut Context<i64>, n: i64) -> Result<i64, Trap> {
    *cx.state += n;
    Ok(*cx.state)
}

fn wait(cx: &mut Context<i64>) -> Result<Reply<i64>, Trap> {
    Ok(Reply::Suspend(*cx.state as u64))
}

#[test]
fn a_librarys_package_is_named_by_every_package() {
    let libraries = Builder::new()
        .with::<Counter>()
        .build()
        .expect("the paths are the library's");
    let app = "use counter::{add, twice, wait};
        pub fn run(): int { let a = twice(5); let b = wait(); a + b + add(1) }";
    let package = compiled(&[("app", app)], &libraries);
    let program = package.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &package.shapes, &libraries).expect("the runtime starts");
    let run: HexFn<(), i64> = runtime.function("app", "run").expect("`run`");

    // `twice(5)` leaves the count at 10, then `wait` suspends with it, and
    // the run goes on with 100 for it: 10 + 100 + 11.
    let mut count = 0;
    assert!(matches!(runtime.call(&mut count, run, ()), Err(Error::Suspended(10))));
    runtime.resume(&mut count, 100i64).expect("the run resumes");
    assert_eq!(runtime.result(run).expect("the run finished"), 121);
    assert_eq!(count, 11);
}

const FILES: &str = "#[resource] pub struct Handle {}

    #[syscall] fn open(id: int, cost: int): &mut Handle;
    #[native] fn id(h: &Handle): ?int;
    #[syscall] fn close(h: &mut Handle): bool;

    /// Opens `n` handles and closes the even ones, twice, through two
    /// references, then drops every one, with enough garbage between them
    /// to collect several times.
    pub fn churn(n: int): int {
        var junk = 0;
        for i in 0..n {
            let h = open(i, 1);
            if (i % 2) == 0 {
                let alias = h;
                defer close(h);
                close(alias);
            }
            let s = String::from(\"..................................................................\");
            junk += s.len();
        }
        junk
    }

    /// Opens `n` handles of `cost` each, with ids from `first` on, and drops
    /// them, with no garbage.
    pub fn quiet(first: int, n: int, cost: int): int {
        var opened = 0;
        for i in 0..n {
            let h = open(first + i, cost);
            opened += 1;
        }
        opened
    }

    /// A handle's id while it is open, then through another reference once
    /// it is closed: `-7 * 10 + -1`.
    pub fn ids(): int {
        let h = open(0 - 7, 1);
        let before = id(h) or (0 - 1);
        let alias = h;
        close(alias);
        let after = id(h) or (0 - 1);
        (before * 10) + after
    }

    /// Whether a handle shows as a struct with no fields.
    pub fn shown(): bool {
        let h = open(0 - 9, 1);
        let s = @format(\"{h:?}\");
        s.as_str() == \"Handle {}\"
    }

    /// Garbage, to collect more.
    pub fn garbage(n: int): int {
        var junk = 0;
        for i in 0..n {
            let s = String::from(\"..................................................................\");
            junk += s.len();
        }
        junk
    }";

/// The payload of `files::Handle`: the host's id for it.
#[derive(Clone, Copy, HexType)]
#[hex(name = "files::Handle")]
struct Fd {
    id: i64,
}

impl Resource for Fd {}

/// The host's side: which handles are open, every release in order, and
/// how many releases were finalizations.
#[derive(Default)]
struct Files {
    open: std::collections::HashSet<i64>,
    released: Vec<i64>,
    finalized: usize,
}

impl Files {
    /// Releases the handle `fd` owns, which must be open.
    fn release(&mut self, fd: Owned<Fd>) {
        let id = fd.into_inner().id;
        assert!(self.open.remove(&id), "handle {id} is released twice");
        self.released.push(id);
    }
}

fn open(cx: &mut Context<Files>, id: i64, cost: i64) -> Result<ResourceRef<Fd>, Trap> {
    cx.state.open.insert(id);
    cx.alloc_resource(Fd { id }, cost as u64, ())
}

fn id(mem: &mut Memory, h: ResourceRef<Fd>) -> Result<Option<i64>, Trap> {
    Ok(mem.resource(h)?.map(|fd| fd.id))
}

fn close(cx: &mut Context<Files>, h: ResourceRef<Fd>) -> Result<bool, Trap> {
    match cx.take_resource(h)? {
        Some(fd) => {
            cx.state.release(fd);
            Ok(true)
        }
        None => Ok(false),
    }
}

fn finalize(state: &mut Files, fd: Owned<Fd>) {
    state.finalized += 1;
    state.release(fd);
}

/// The library `files`, on `Files`.
struct FileLib;

const FILE_FILES: &[(&str, &str)] = &[("files.hxl", FILES)];

impl Library<Files> for FileLib {
    fn install(b: &mut Builder<Files>) {
        b.package("files", FILE_FILES)
            .resource(finalizer_fn!(finalize))
            .syscall("files::open", syscall_fn!(open))
            .native("files::id", native_fn!(id))
            .syscall("files::close", syscall_fn!(close));
    }
}

#[test]
fn resources_are_released_once() {
    let libraries = Builder::new()
        .with::<FileLib>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &libraries);
    let program = package.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &package.shapes, &libraries).expect("the runtime starts");
    let mut files = Files::default();

    // A closed handle reads as closed through every reference.
    let ids: HexFn<(), i64> = runtime.function("files", "ids").expect("`ids`");
    runtime.call(&mut files, ids, ()).expect("`ids` runs");
    assert_eq!(runtime.result(ids).expect("`ids` finished"), -71);
    let shown: HexFn<(), bool> = runtime.function("files", "shown").expect("`shown`");
    runtime.call(&mut files, shown, ()).expect("`shown` runs");
    assert!(runtime.result(shown).expect("`shown` finished"));

    let churn: HexFn<i64, i64> = runtime.function("files", "churn").expect("`churn`");
    let n = 20_000;
    runtime.call(&mut files, churn, n).expect("`churn` runs");
    let garbage: HexFn<i64, i64> = runtime.function("files", "garbage").expect("`garbage`");
    for _ in 0..5 {
        runtime.call(&mut files, garbage, 50_000).expect("`garbage` runs");
    }
    // Every even handle was released by `close`, once, though closed twice.
    for id in (0..n).step_by(2) {
        assert!(!files.open.contains(&id), "handle {id} was closed");
    }
    // Most odd ones were released by their finalizers; a conservative root
    // may keep a few alive.
    let finalized_odd = (1..n).step_by(2).filter(|id| !files.open.contains(id)).count();
    assert!(
        finalized_odd > (((n as usize) / 2) - 100),
        "only {finalized_odd} odd handles were finalized"
    );
    // Only the odd ones and the one `shown` dropped were left to finalize.
    let shown_finalized = usize::from(!files.open.contains(&-9));
    assert_eq!(files.finalized, finalized_odd + shown_finalized);

    // Shutting down finalizes the rest.
    runtime.shutdown(&mut files).expect("the runtime shuts down");
    assert!(
        files.open.is_empty(),
        "{} handles were never released",
        files.open.len()
    );
    assert_eq!(files.released.len(), (n as usize) + 2);
}

#[test]
fn resource_cost_paces_collection() {
    let libraries = Builder::new()
        .with::<FileLib>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &libraries);
    let program = package.program();
    let set = program.link(&libraries).expect("the program links");
    // A heap large enough that the handles' cells never fill it, and short
    // slices, so requested cycles start often.
    let config = Config {
        memory_size: 8 << 20,
        slice: 1_000,
        ..Config::default()
    };
    let mut runtime = Runtime::new(set.view(), config, &package.shapes, &libraries).expect("the runtime starts");
    let mut files = Files::default();
    let quiet: HexFn<(i64, i64, i64), i64> = runtime.function("files", "quiet").expect("`quiet`");

    // Cheap handles leave the heap far below its threshold: none is found
    // dead.
    runtime.call(&mut files, quiet, (0, 5_000, 1)).expect("`quiet` runs");
    assert_eq!(files.finalized, 0);
    // Costly ones ask for cycles that find most of them dead, and the cheap
    // ones with them.
    runtime
        .call(&mut files, quiet, (5_000, 5_000, 1 << 16))
        .expect("`quiet` runs");
    let costly = (5_000..10_000).filter(|id| !files.open.contains(id)).count();
    assert!(costly > 3_500, "only {costly} costly handles were finalized");
}

#[test]
fn resources_link_to_their_libraries() {
    struct Unregistered;
    impl Library<Files> for Unregistered {
        fn install(b: &mut Builder<Files>) {
            b.package("files", FILE_FILES)
                .syscall("files::open", syscall_fn!(open))
                .native("files::id", native_fn!(id))
                .syscall("files::close", syscall_fn!(close));
        }
    }
    let libraries = Builder::new()
        .with::<Unregistered>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &libraries);
    let error = package
        .program()
        .link(&libraries)
        .map(|_| ())
        .expect_err("`Handle` has no finalizer");
    assert_eq!(
        error.to_string(),
        "`files::Handle` is declared `#[resource]`, but no installed library provides it"
    );

    struct Undeclared;
    const PLAIN: &[(&str, &str)] = &[("files.hxl", "pub struct Handle {}")];
    impl Library<Files> for Undeclared {
        fn install(b: &mut Builder<Files>) {
            b.package("files", PLAIN).resource(finalizer_fn!(finalize));
        }
    }
    let libraries = Builder::new()
        .with::<Undeclared>()
        .build()
        .expect("the paths are the library's");
    let package = compiled(&[], &libraries);
    let error = package
        .program()
        .link(&libraries)
        .map(|_| ())
        .expect_err("`Handle` is not a resource");
    assert_eq!(
        error.to_string(),
        "a library makes `files::Handle` a resource, but no package declares it `#[resource]`"
    );
}
