//! Embedding end to end: a library's package calling its Rust syscalls and
//! natives with Rust types that are Hexlang types, Rust calling Hexlang
//! functions with Rust values, and a program's package naming a library's.

use hex_link::{Image, LinkError};
use hex_runtime::{
    Config, Error, HexFn, Run, Runtime, State, finalizer_fn, hex_try,
    library::{Binder, Builder, Context, Libraries, Library, Memory, Outcome, Owned, Resource, ResourceRef, Source},
    native_fn, syscall_fn,
    types::{HexList, HexString, HexType, Ref, RefMut, Slice, Str},
};
use hex_vm::Trap;

use super::super::{compile, render, test_support::database};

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
    #[native] fn eight(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int): int;
    #[syscall] fn fail(code: int): int;
    #[native] fn stray(): int;
    #[native] fn huge(): String;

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
    pub fn eights(): int { eight(1, 2, 3, 4, 5, 6, 7, 8) }
    pub fn fails(code: int): int { fail(code) }
    pub fn strays(): int { stray() }
    pub fn huges(): int { huge().len() }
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

impl State for World {
    type Suspend = !;
}

fn spawn(cx: &mut Context<World>, at: Vec2) -> Outcome<i64> {
    cx.state.spawned.push(at);
    Outcome::Continue(cx.state.spawned.len() as i64)
}

fn log(cx: &mut Context<World>, msg: Str) -> Outcome<()> {
    let text = hex_try!(cx.str(msg)).to_string();
    cx.state.log.push(text);
    Outcome::Continue(())
}

fn named(cx: &mut Context<World>, n: i64) -> Outcome<HexString> {
    cx.new_string(&format!("enemy {n} {}", "x".repeat(200)), ()).into()
}

fn grow(_: &mut Context<World>, b: Big) -> Outcome<Big> {
    Outcome::Continue(Big { a: b.a.map(|v| v * 2) })
}

fn hurt(cx: &mut Context<World>, p: RefMut<Player>, by: i64) -> Outcome<()> {
    let mut player = hex_try!(cx.read(p));
    player.hp -= by;
    let name = format!("{}!", hex_try!(cx.text(player.name)));
    player.name = hex_try!(cx.new_string(&name, p));
    cx.write(p, player).into()
}

fn numbers(cx: &mut Context<World>, n: i64) -> Outcome<HexList<i64>> {
    let items: Vec<i64> = (1..=n).collect();
    cx.new_list(&items, ()).into()
}

/// Allocates a string, then enough garbage to fill the heap several times
/// over, keeping only the first string.
fn kept(cx: &mut Context<World>, n: i64) -> Outcome<HexString> {
    let first = hex_try!(cx.new_string("keep me", ()));
    for _ in 0..n {
        hex_try!(cx.new_string(&"y".repeat(1000), first));
    }
    Outcome::Continue(first)
}

/// The sum of `xs`, read in order, and the last element of `v`, read by
/// index.
fn total(cx: &mut Context<World>, xs: Slice<i64>, v: Ref<HexList<i64>>) -> Outcome<i64> {
    let mut sum = 0;
    for x in hex_try!(cx.iter(xs)) {
        sum += hex_try!(x);
    }
    let v = hex_try!(cx.read(v));
    Outcome::Continue(sum + hex_try!(cx.get(v, v.len() - 1)))
}

/// `kept` as a native, which collects the same way.
fn held(mem: &mut Memory, n: i64) -> Outcome<HexString> {
    let first = hex_try!(mem.new_string("keep me", ()));
    for _ in 0..n {
        hex_try!(mem.new_string(&"y".repeat(1000), first));
    }
    Outcome::Continue(first)
}

fn length(_: &mut Memory, v: Vec2) -> Outcome<f32> {
    Outcome::Continue(((v.x * v.x) + (v.y * v.y)).sqrt())
}

/// The eight arguments, as the digits of one number.
#[allow(clippy::too_many_arguments)]
fn eight(_: &mut Memory, a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> Outcome<i64> {
    Outcome::Continue([a, b, c, d, e, f, g, h].iter().fold(0, |n, digit| (n * 10) + digit))
}

/// Ends the run with the language trap `code`.
fn fail(_: &mut Context<World>, code: i64) -> Outcome<i64> {
    Outcome::Trap(Trap::UncaughtThrow(code as u64))
}

/// A type that no function of the library takes or gives, so the library
/// does not describe it to the collector.
#[derive(Clone, Copy, HexType)]
#[hex(name = "game::Stray")]
struct Stray {
    x: i64,
}

/// Allocates a `Stray`, which the runtime cannot describe.
fn stray(mem: &mut Memory) -> Outcome<i64> {
    hex_try!(mem.alloc(Stray { x: 1 }, ()));
    Outcome::Continue(0)
}

/// A string larger than the whole 1 MiB heap.
fn huge(mem: &mut Memory) -> Outcome<HexString> {
    mem.new_string(&"z".repeat(2 << 20), ()).into()
}

/// The library `game`: the package `GAME`, and the syscalls and natives it
/// declares, on a `World`.
struct Game;

/// `GAME` as the library's files.
const GAME_FILES: &[(&str, &str)] = &[("game.hxl", GAME)];

impl Library<World> for Game {
    const PACKAGE: Source = Source { name: "game", files: GAME_FILES };

    fn bind(b: &mut Binder<World>) {
        b.syscall("game::spawn", syscall_fn!(spawn))
            .syscall("game::log", syscall_fn!(log))
            .syscall("game::named", syscall_fn!(named))
            .syscall("game::grow", syscall_fn!(grow))
            .syscall("game::hurt", syscall_fn!(hurt))
            .syscall("game::numbers", syscall_fn!(numbers))
            .syscall("game::kept", syscall_fn!(kept))
            .syscall("game::total", syscall_fn!(total))
            .native("game::held", native_fn!(held))
            .native("game::length", native_fn!(length))
            .native("game::eight", native_fn!(eight))
            .syscall("game::fail", syscall_fn!(fail))
            .native("game::stray", native_fn!(stray))
            .native("game::huge", native_fn!(huge));
    }
}

/// Compiles the packages `files` with the packages of `libraries` added,
/// or panics with the diagnostics.
fn compiled<S: State>(files: &[(&str, &str)], libraries: &Libraries<S>) -> Image {
    let mut db = database(files);
    for package in libraries.packages() {
        db.add_library(package.name, package.files)
            .expect("library package names are free");
    }
    match compile(&mut db) {
        Ok(units) => Image::new(units).expect("the units are well formed"),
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
    let image = compiled(&[], &libraries);
    let program = image.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, image.shapes(), &libraries).expect("the runtime starts");
    body(&mut runtime);
}

// rule: 12.0.1, 12.2.4, 12.3.1, 12.3.2, 12.6.5
#[test]
fn hexlang_calls_rust_and_rust_calls_hexlang() {
    with_runtime(|rt| {
        let mut world = World::default();
        let step: HexFn<(Vec2, f32), Vec2> = rt.function("game", "step").expect("`step` takes a Vec2 and an f32");
        let p = rt
            .call(&mut world, step, (Vec2 { x: 1.0, y: 2.0 }, 0.5))
            .expect("`step` runs")
            .value();
        assert_eq!(p, Vec2 { x: 1.5, y: 3.0 });
        assert_eq!(world.spawned, vec![Vec2 { x: 1.0, y: 2.0 }]);
        assert_eq!(world.log, vec!["step".to_string()]);

        let len: HexFn<Vec2, f32> = rt.function("game", "len").expect("`len` takes a Vec2");
        assert_eq!(
            rt.call(&mut world, len, Vec2 { x: 3.0, y: 4.0 })
                .expect("`len` runs")
                .value(),
            5.0
        );

        // A syscall as a function value makes the same syscall.
        let by_value: HexFn<(), i64> = rt.function("game", "spawned_by_value").expect("`spawned_by_value`");
        assert_eq!(
            rt.call(&mut world, by_value, ())
                .expect("`spawned_by_value` runs")
                .value(),
            2 + 3
        );
    });
}

// rule: 12.3.5
#[test]
fn natives_take_eight_arguments_and_may_end_the_run() {
    with_runtime(|rt| {
        let mut world = World::default();
        let eights: HexFn<(), i64> = rt.function("game", "eights").expect("`eights`");
        assert_eq!(
            rt.call(&mut world, eights, ()).expect("`eights` runs").value(),
            12345678
        );
        // A trap a handler returns ends the run with it, a language code
        // included.
        let fails: HexFn<i64, i64> = rt.function("game", "fails").expect("`fails`");
        assert!(matches!(
            rt.call(&mut world, fails, 3),
            Err(Error::Trapped(Trap::UncaughtThrow(3)))
        ));
    });
}

// rule: 12.1.14, 12.1.15, 12.8.4
#[test]
fn natives_that_cannot_allocate_trap() {
    with_runtime(|rt| {
        let mut world = World::default();
        // A type no library describes is host trap 3.
        let strays: HexFn<(), i64> = rt.function("game", "strays").expect("`strays`");
        assert!(matches!(
            rt.call(&mut world, strays, ()),
            Err(Error::Trapped(Trap::Host(3)))
        ));
        // A heap still full after collecting is code 5, as in compiled
        // code.
        let huges: HexFn<(), i64> = rt.function("game", "huges").expect("`huges`");
        assert!(matches!(
            rt.call(&mut world, huges, ()),
            Err(Error::Trapped(Trap::UncaughtThrow(5)))
        ));
    });
}

#[test]
fn values_wider_than_registers_pass_in_memory() {
    with_runtime(|rt| {
        let mut world = World::default();
        let bigs: HexFn<i64, i64> = rt.function("game", "bigs").expect("`bigs`");
        assert_eq!(rt.call(&mut world, bigs, 21).expect("`bigs` runs").value(), 42);

        let wide: HexFn<Big, Big> = rt.function("game", "wide").expect("`wide`");
        let b = rt
            .call(&mut world, wide, Big { a: [7; 10] })
            .expect("`wide` runs")
            .value();
        assert_eq!(b, Big { a: [8; 10] });
    });
}

// rule: 12.6.3
#[test]
fn syscalls_read_write_and_allocate() {
    with_runtime(|rt| {
        let mut world = World::default();
        let fight: HexFn<(), i64> = rt.function("game", "fight").expect("`fight`");
        assert_eq!(rt.call(&mut world, fight, ()).expect("`fight` runs").value(), 7);

        let sum: HexFn<i64, i64> = rt.function("game", "sum").expect("`sum`");
        assert_eq!(rt.call(&mut world, sum, 100).expect("`sum` runs").value(), 5050);

        let totals: HexFn<(), i64> = rt.function("game", "totals").expect("`totals`");
        assert_eq!(rt.call(&mut world, totals, ()).expect("`totals` runs").value(), 26);

        // 5000 strings of over 200 bytes are far more than 1 MiB holds.
        let names: HexFn<i64, i64> = rt.function("game", "names").expect("`names`");
        let expected: i64 = (0..5000).map(|n| format!("enemy {n} ").len() as i64 + 200).sum();
        assert_eq!(
            rt.call(&mut world, names, 5000).expect("`names` runs").value(),
            expected
        );
    });
}

// rule: 12.6.4
#[test]
fn allocation_keeps_what_it_is_told_to() {
    with_runtime(|rt| {
        let mut world = World::default();
        // 3000 garbage strings of 1000 bytes fill the 1 MiB heap several
        // times inside one syscall, and then one native call, so each
        // collects there.
        let keeps: HexFn<i64, bool> = rt.function("game", "keeps").expect("`keeps`");
        assert!(rt.call(&mut world, keeps, 3000).expect("`keeps` runs").value());
        let holds: HexFn<i64, bool> = rt.function("game", "holds").expect("`holds`");
        assert!(rt.call(&mut world, holds, 3000).expect("`holds` runs").value());
    });
}

// rule: 12.4.1, 12.6.5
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
    fn bad_spawn(_: &mut Context<World>, _: i64) -> Outcome<i64> {
        Outcome::Continue(0)
    }
    fn bad_length(_: &mut Memory, _: Vec2) -> Outcome<i64> {
        Outcome::Continue(0)
    }
    /// `Game`'s bindings, with `game::spawn` or `game::length` swapped for a
    /// bad one.
    fn bind<const SPAWN: bool>(p: &mut Binder<World>) {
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
        p.native("game::eight", native_fn!(eight))
            .syscall("game::fail", syscall_fn!(fail))
            .native("game::stray", native_fn!(stray))
            .native("game::huge", native_fn!(huge));
    }
    struct BadSpawn;
    impl Library<World> for BadSpawn {
        const PACKAGE: Source = Game::PACKAGE;

        fn bind(b: &mut Binder<World>) {
            bind::<true>(b);
        }
    }
    struct BadLength;
    impl Library<World> for BadLength {
        const PACKAGE: Source = Game::PACKAGE;

        fn bind(b: &mut Binder<World>) {
            bind::<false>(b);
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
    let image = compiled(&[], &good);
    let program = image.program();
    let mismatched = |result: Result<_, LinkError>| match result {
        Err(LinkError::Mismatched { kind, path }) => Some((kind, path)),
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
        program.link(&Libraries::<World>::runtime().expect("the runtime's own functions install")),
        Err(LinkError::NotProvided { .. })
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

/// The counter library's state: the count.
struct Count(i64);

impl State for Count {
    type Suspend = u64;
}

impl Library<Count> for Counter {
    const PACKAGE: Source = Source { name: "counter", files: COUNTER_FILES };

    fn bind(b: &mut Binder<Count>) {
        b.syscall("counter::add", syscall_fn!(add_to))
            .syscall("counter::wait", syscall_fn!(wait));
    }
}

fn add_to(cx: &mut Context<Count>, n: i64) -> Outcome<i64, u64> {
    cx.state.0 += n;
    Outcome::Continue(cx.state.0)
}

fn wait(cx: &mut Context<Count>) -> Outcome<i64, u64> {
    Outcome::Suspend(cx.state.0 as u64)
}

// rule: 12.3.9
#[test]
fn a_librarys_package_is_named_by_every_package() {
    let libraries = Builder::new()
        .with::<Counter>()
        .build()
        .expect("the paths are the library's");
    let app = "use counter::{add, twice, wait};
        pub fn run(): int { let a = twice(5); let b = wait(); a + b + add(1) }
        pub fn other(): int { 0 }";
    let image = compiled(&[("app", app)], &libraries);
    let program = image.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, image.shapes(), &libraries).expect("the runtime starts");
    let run: HexFn<(), i64> = runtime.function("app", "run").expect("`run`");

    // `twice(5)` leaves the count at 10, then `wait` suspends with it, and
    // the run goes on with 100 for it: 10 + 100 + 11.
    let mut count = Count(0);
    assert!(matches!(runtime.call(&mut count, run, ()), Ok(Run::Suspended(10))));
    // Only the suspended call resumes, and only with its syscall's type.
    let other: HexFn<(), i64> = runtime.function("app", "other").expect("`other`");
    assert!(matches!(
        runtime.resume(&mut count, other, 100i64),
        Err(Error::NotSuspended)
    ));
    assert!(matches!(runtime.resume(&mut count, run, true), Err(Error::ResumeType)));
    let finished = runtime.resume(&mut count, run, 100i64).expect("the run resumes");
    assert!(matches!(finished, Run::Finished(121)));
    assert_eq!(count.0, 11);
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

impl State for Files {
    type Suspend = !;
}

impl Files {
    /// Releases the handle `fd` owns, which must be open.
    fn release(&mut self, fd: Owned<Fd>) {
        let id = fd.into_inner().id;
        assert!(self.open.remove(&id), "handle {id} is released twice");
        self.released.push(id);
    }
}

fn open(cx: &mut Context<Files>, id: i64, cost: i64) -> Outcome<ResourceRef<Fd>> {
    cx.state.open.insert(id);
    cx.alloc_resource(Fd { id }, cost as u64, ()).into()
}

fn id(mem: &mut Memory, h: ResourceRef<Fd>) -> Outcome<Option<i64>> {
    Outcome::Continue(hex_try!(mem.resource(h)).map(|fd| fd.id))
}

fn close(cx: &mut Context<Files>, h: ResourceRef<Fd>) -> Outcome<bool> {
    match hex_try!(cx.take_resource(h)) {
        Some(fd) => {
            cx.state.release(fd);
            Outcome::Continue(true)
        }
        None => Outcome::Continue(false),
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
    const PACKAGE: Source = Source { name: "files", files: FILE_FILES };

    fn bind(b: &mut Binder<Files>) {
        b.resource(finalizer_fn!(finalize))
            .syscall("files::open", syscall_fn!(open))
            .native("files::id", native_fn!(id))
            .syscall("files::close", syscall_fn!(close));
    }
}

// The library `files` keeps what a library must (spec 12.3.20, 12.3.21,
// 12.3.24, and 12.3.25): it releases a handle only from an `Owned`, no
// function gives Hexlang a payload, and its finalizer has nothing to report
// and nothing to flush. The library `gpu` keeps the rest.
// rule: 12.3.6, 12.3.12, 12.3.13, 12.3.14, 12.3.15, 12.3.17, 12.3.19, 12.3.20, 12.3.21, 12.3.24, 12.3.25
#[test]
fn resources_are_released_once() {
    let libraries = Builder::new()
        .with::<FileLib>()
        .build()
        .expect("the paths are the library's");
    let image = compiled(&[], &libraries);
    let program = image.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, image.shapes(), &libraries).expect("the runtime starts");
    let mut files = Files::default();

    // A closed handle reads as closed through every reference.
    let ids: HexFn<(), i64> = runtime.function("files", "ids").expect("`ids`");
    assert_eq!(runtime.call(&mut files, ids, ()).expect("`ids` runs").value(), -71);
    let shown: HexFn<(), bool> = runtime.function("files", "shown").expect("`shown`");
    assert!(runtime.call(&mut files, shown, ()).expect("`shown` runs").value());

    let churn: HexFn<i64, i64> = runtime.function("files", "churn").expect("`churn`");
    let n = 20_000;
    runtime.call(&mut files, churn, n).expect("`churn` runs").value();
    let garbage: HexFn<i64, i64> = runtime.function("files", "garbage").expect("`garbage`");
    for _ in 0..5 {
        runtime
            .call(&mut files, garbage, 50_000)
            .expect("`garbage` runs")
            .value();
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

// rule: 12.3.16
#[test]
fn resource_cost_paces_collection() {
    let libraries = Builder::new()
        .with::<FileLib>()
        .build()
        .expect("the paths are the library's");
    let image = compiled(&[], &libraries);
    let program = image.program();
    let set = program.link(&libraries).expect("the program links");
    // A heap large enough that the handles' cells never fill it, and short
    // slices, so requested cycles start often.
    let config = Config {
        memory_size: 8 << 20,
        slice: 1_000,
        ..Config::default()
    };
    let mut runtime = Runtime::new(set.view(), config, image.shapes(), &libraries).expect("the runtime starts");
    let mut files = Files::default();
    let quiet: HexFn<(i64, i64, i64), i64> = runtime.function("files", "quiet").expect("`quiet`");

    // Cheap handles leave the heap far below its threshold: none is found
    // dead.
    runtime
        .call(&mut files, quiet, (0, 5_000, 1))
        .expect("`quiet` runs")
        .value();
    assert_eq!(files.finalized, 0);
    // Costly ones ask for cycles that find most of them dead, and the cheap
    // ones with them.
    runtime
        .call(&mut files, quiet, (5_000, 5_000, 1 << 16))
        .expect("`quiet` runs")
        .value();
    let costly = (5_000..10_000).filter(|id| !files.open.contains(id)).count();
    assert!(costly > 3_500, "only {costly} costly handles were finalized");
}

// rule: 12.3.18
#[test]
fn resources_link_to_their_libraries() {
    struct Unregistered;
    impl Library<Files> for Unregistered {
        const PACKAGE: Source = Source { name: "files", files: FILE_FILES };

        fn bind(b: &mut Binder<Files>) {
            b.syscall("files::open", syscall_fn!(open))
                .native("files::id", native_fn!(id))
                .syscall("files::close", syscall_fn!(close));
        }
    }
    let libraries = Builder::new()
        .with::<Unregistered>()
        .build()
        .expect("the paths are the library's");
    let image = compiled(&[], &libraries);
    let error = image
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
        const PACKAGE: Source = Source { name: "files", files: PLAIN };

        fn bind(b: &mut Binder<Files>) {
            b.resource(finalizer_fn!(finalize));
        }
    }
    let libraries = Builder::new()
        .with::<Undeclared>()
        .build()
        .expect("the paths are the library's");
    let image = compiled(&[], &libraries);
    let error = image
        .program()
        .link(&libraries)
        .map(|_| ())
        .expect_err("`Handle` is not a resource");
    assert_eq!(
        error.to_string(),
        "a library makes `files::Handle` a resource, but no package declares it `#[resource]`"
    );
}

/// The package of the library `gpu`: devices, textures that depend on a
/// device, and uploads the host runs for a texture.
const GPU: &str = "#[resource] pub struct Device {}
    #[resource] pub struct Texture {}

    #[syscall] fn device(id: int): &mut Device;
    #[syscall] fn texture(d: &Device, id: int): &mut Texture;
    #[syscall] fn upload(t: &Texture): int;

    /// Opens `n` devices with `k` textures each, starts an upload on every
    /// texture, and drops them all, with garbage between to collect.
    pub fn scene(n: int, k: int): int {
        var started = 0;
        for i in 0..n {
            let d = device(i);
            for j in 0..k {
                let t = texture(d, (i * 100) + j);
                started += upload(t);
                let s = String::from(\"..................................................................\");
                started += s.len() - s.len();
            }
        }
        started
    }

    /// Opens `n` devices with `k` textures each, keeps the textures, drops
    /// the devices, and makes enough garbage to collect several times, so
    /// devices are found dead while their textures live.
    pub fn outlive(n: int, k: int): int {
        var kept: List(&mut Texture) = List::new();
        for i in 0..n {
            let d = device(i + 1000);
            for j in 0..k {
                kept.push(texture(d, ((i + 1000) * 100) + j));
            }
        }
        var junk = 0;
        for i in 0..40000 {
            let s = String::from(\"..................................................................\");
            junk += s.len();
        }
        junk + kept.len()
    }";

/// The payload of `gpu::Device`: the host's id for it.
#[derive(Clone, Copy, HexType)]
#[hex(name = "gpu::Device")]
struct DeviceId {
    id: i64,
}

impl Resource for DeviceId {}

/// The payload of `gpu::Texture`: the host's id for it and for its device.
#[derive(Clone, Copy, HexType)]
#[hex(name = "gpu::Texture")]
struct TextureId {
    id: i64,
    device: i64,
}

impl Resource for TextureId {}

/// The host's side: each open device with how many of its textures the
/// host still holds, the devices finalized while textures held them and
/// how many ever were, the open textures, the uploads in flight, and what
/// was released, in order.
#[derive(Default)]
struct Gpu {
    devices: std::collections::HashMap<i64, usize>,
    closing: std::collections::HashSet<i64>,
    finalized_first: usize,
    textures: std::collections::HashSet<i64>,
    pending: std::collections::HashSet<i64>,
    cancelled: usize,
    released: Vec<i64>,
}

impl State for Gpu {
    type Suspend = !;
}

impl Gpu {
    /// Releases the device `id`, which must hold no texture.
    fn release_device(&mut self, id: i64) {
        assert_eq!(
            self.devices.remove(&id),
            Some(0),
            "device {id} is released with textures"
        );
        self.released.push(id);
    }
}

fn device(cx: &mut Context<Gpu>, id: i64) -> Outcome<ResourceRef<DeviceId>> {
    cx.state.devices.insert(id, 0);
    cx.alloc_resource(DeviceId { id }, 1, ()).into()
}

fn texture(cx: &mut Context<Gpu>, d: ResourceRef<DeviceId>, id: i64) -> Outcome<ResourceRef<TextureId>> {
    let device = hex_try!(cx.resource(d)).expect("the device is open").id;
    *cx.state.devices.get_mut(&device).expect("the device is on the host") += 1;
    cx.state.textures.insert(id);
    cx.alloc_resource(TextureId { id, device }, 1, ()).into()
}

fn upload(cx: &mut Context<Gpu>, t: ResourceRef<TextureId>) -> Outcome<i64> {
    let texture = hex_try!(cx.resource(t)).expect("the texture is open").id;
    cx.state.pending.insert(texture);
    Outcome::Continue(1)
}

/// A texture's finalizer: it cancels the texture's upload, if one is in
/// flight, before releasing it, then releases its device when the device
/// was finalized first and this was its last texture.
fn drop_texture(state: &mut Gpu, t: Owned<TextureId>) {
    let t = t.into_inner();
    if state.pending.remove(&t.id) {
        state.cancelled += 1;
    }
    assert!(state.textures.remove(&t.id), "texture {} is released twice", t.id);
    let left = state
        .devices
        .get_mut(&t.device)
        .expect("a texture's device outlives it on the host");
    *left -= 1;
    if (*left == 0) && state.closing.remove(&t.device) {
        state.release_device(t.device);
    }
}

/// A device's finalizer: the device is released now when no texture holds
/// it, and by its last texture's finalizer otherwise.
fn drop_device(state: &mut Gpu, d: Owned<DeviceId>) {
    let id = d.into_inner().id;
    match state.devices.get(&id) {
        Some(0) => state.release_device(id),
        _ => {
            state.finalized_first += 1;
            state.closing.insert(id);
        }
    }
}

/// The library `gpu`, on `Gpu`.
struct GpuLib;

const GPU_FILES: &[(&str, &str)] = &[("gpu.hxl", GPU)];

impl Library<Gpu> for GpuLib {
    const PACKAGE: Source = Source { name: "gpu", files: GPU_FILES };

    fn bind(b: &mut Binder<Gpu>) {
        b.resource(finalizer_fn!(drop_device))
            .resource(finalizer_fn!(drop_texture))
            .syscall("gpu::device", syscall_fn!(device))
            .syscall("gpu::texture", syscall_fn!(texture))
            .syscall("gpu::upload", syscall_fn!(upload));
    }
}

// rule: 12.3.22, 12.3.23
#[test]
fn finalizers_cancel_pending_work_and_keep_host_dependencies() {
    let libraries = Builder::new()
        .with::<GpuLib>()
        .build()
        .expect("the paths are the library's");
    let image = compiled(&[], &libraries);
    let program = image.program();
    let set = program.link(&libraries).expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, image.shapes(), &libraries).expect("the runtime starts");
    let mut gpu = Gpu::default();
    let scene: HexFn<(i64, i64), i64> = runtime.function("gpu", "scene").expect("`scene`");
    let (devices, each) = (40, 25);
    let started = runtime
        .call(&mut gpu, scene, (devices, each))
        .expect("`scene` runs")
        .value();
    assert_eq!(started, devices * each);
    // Devices found dead while their textures live are released by their
    // last texture's finalizer.
    let outlive: HexFn<(i64, i64), i64> = runtime.function("gpu", "outlive").expect("`outlive`");
    runtime
        .call(&mut gpu, outlive, (devices, each))
        .expect("`outlive` runs")
        .value();
    assert!(gpu.finalized_first > 0, "no device was found dead before its textures");
    // Collecting during the run finalizes devices and textures in either
    // order; shutting down finalizes the rest.
    runtime.shutdown(&mut gpu).expect("the runtime shuts down");
    // Every upload still in flight was cancelled by its texture's
    // finalizer, and no texture or device is left on the host.
    assert!(
        gpu.pending.is_empty(),
        "{} uploads were left running",
        gpu.pending.len()
    );
    assert_eq!(gpu.cancelled, (devices * each) as usize);
    assert!(gpu.textures.is_empty() && gpu.devices.is_empty() && gpu.closing.is_empty());
    // Every device was released once, and only after its textures.
    let mut released = gpu.released.clone();
    released.sort_unstable();
    let expected: Vec<i64> = (0..devices).chain(1000..(1000 + devices)).collect();
    assert_eq!(released, expected);
}
