//! Embedding end to end: a Hexlang program calling Rust host and native
//! functions with Rust types that are Hexlang types, and Rust calling
//! Hexlang functions with Rust values.

use hex_runtime::{
    Config, Error, HexFn, Runtime,
    host::{Context, HostModule, Memory},
    host_fn, native_fn,
    types::{HexString, HexType, HexVec, Ref, RefMut, Slice, Str},
};
use hex_vm::Trap;

use super::{self as driver, test_support::package};

const GAME: &str = "pub struct Vec2 { pub x: f32, pub y: f32 }
    pub struct Big { pub a: [int; 10] }
    pub struct Player { pub pos: Vec2, pub hp: int, pub name: string }

    #[host] fn spawn(at: Vec2): int;
    #[host] fn log(msg: &str);
    #[host] fn named(n: int): string;
    #[host] fn grow(b: Big): Big;
    #[host] fn hurt(p: &mut Player, by: int);
    #[host] fn numbers(n: int): vec(int);
    #[host] fn kept(n: int): string;
    #[host] fn held(n: int): string;
    #[host] fn length(v: Vec2): f32;
    #[host] fn total(xs: &[int], v: &vec(int)): int;

    pub fn step(p: Vec2, dt: f32): Vec2 {
        log(\"step\");
        let id = spawn(p);
        Vec2 { x: p.x + dt, y: p.y + (id as f32) }
    }
    pub fn names(n: int): int { var total = 0; for i in 0..n { let s = named(i); total += s.len(); } total }
    pub fn bigs(k: int): int { let b = grow(Big { a: [k; 10] }); b.a[9] }
    pub fn fight(): int {
        var p = Player { pos: Vec2 { x: 0.0, y: 0.0 }, hp: 10, name: string::from(\"hero\") };
        hurt(&mut p, 3);
        if p.name.as_str() == \"hero!\" { p.hp } else { 0 - 1 }
    }
    pub fn sum(n: int): int { let v = numbers(n); var t = 0; for x in &v { t += *x; } t }
    pub fn keeps(n: int): bool { let s = kept(n); s.as_str() == \"keep me\" }
    pub fn holds(n: int): bool { let s = held(n); s.as_str() == \"keep me\" }
    pub fn len(v: Vec2): f32 { length(v) }
    pub fn wide(b: Big): Big { Big { a: [b.a[0] + 1; 10] } }
    pub fn totals(): int { let a = [1, 2, 3]; var v: vec(int) = vec::new(); v.push(10); v.push(20); total(&a, &v) }";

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

fn numbers(cx: &mut Context<World>, n: i64) -> Result<HexVec<i64>, Trap> {
    let items: Vec<i64> = (1..=n).collect();
    cx.new_vec(&items, ())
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
fn total(cx: &mut Context<World>, xs: Slice<i64>, v: Ref<HexVec<i64>>) -> Result<i64, Trap> {
    let mut sum = 0;
    for x in cx.iter(xs)? {
        sum += x?;
    }
    let v = cx.read(v)?;
    Ok(sum + cx.get(v, v.len() - 1)?)
}

/// `kept` as a native function, which collects the same way.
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

fn host() -> HostModule<World> {
    let mut host = HostModule::new();
    host.add("spawn", host_fn!(spawn));
    host.add("log", host_fn!(log));
    host.add("named", host_fn!(named));
    host.add("grow", host_fn!(grow));
    host.add("hurt", host_fn!(hurt));
    host.add("numbers", host_fn!(numbers));
    host.add("kept", host_fn!(kept));
    host.add("total", host_fn!(total));
    host.native("held", native_fn!(held));
    host.native("length", native_fn!(length));
    host
}

/// Compiles `GAME`, links it with `host`, and runs `body` on a runtime with
/// 1 MiB of memory.
fn with_runtime(host: &HostModule<World>, body: impl FnOnce(&mut Runtime<World>)) {
    let package = package(&[("game", GAME)]);
    let program = package.program();
    let set = program
        .link(&[host.module().expect("the host module verifies")])
        .expect("the program links");
    let config = Config { memory_size: 1 << 20, ..Config::default() };
    let mut runtime = Runtime::new(set.view(), config, &package.shapes, host).expect("the runtime starts");
    body(&mut runtime);
}

#[test]
fn hexlang_calls_rust_and_rust_calls_hexlang() {
    with_runtime(&host(), |rt| {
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
    });
}

#[test]
fn values_wider_than_registers_pass_in_memory() {
    with_runtime(&host(), |rt| {
        let mut world = World::default();
        let bigs: HexFn<i64, i64> = rt.function("game", "bigs").expect("`bigs`");
        assert_eq!(rt.call(&mut world, bigs, 21).expect("`bigs` runs"), 42);

        let wide: HexFn<Big, Big> = rt.function("game", "wide").expect("`wide`");
        let b = rt.call(&mut world, wide, Big { a: [7; 10] }).expect("`wide` runs");
        assert_eq!(b, Big { a: [8; 10] });
    });
}

#[test]
fn host_functions_read_write_and_allocate() {
    with_runtime(&host(), |rt| {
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
    with_runtime(&host(), |rt| {
        let mut world = World::default();
        // 3000 garbage strings of 1000 bytes fill the 1 MiB heap several
        // times inside one host call, and then one native call, so each
        // collects there.
        let keeps: HexFn<i64, bool> = rt.function("game", "keeps").expect("`keeps`");
        assert!(rt.call(&mut world, keeps, 3000).expect("`keeps` runs"));
        let holds: HexFn<i64, bool> = rt.function("game", "holds").expect("`holds`");
        assert!(rt.call(&mut world, holds, 3000).expect("`holds` runs"));
    });
}

#[test]
fn types_are_checked_at_both_ends() {
    with_runtime(&host(), |rt| {
        let wrong = rt.function::<i64, i64>("game", "step");
        assert!(matches!(wrong, Err(Error::Signature { .. })));
        let missing = rt.function::<(), ()>("game", "nothing");
        assert!(matches!(missing, Err(Error::NoFunction { .. })));
    });

    // `spawn` is declared in Hexlang as taking a `Vec2`, and supplied here
    // taking an int; every other function matches.
    fn bad_spawn(_: &mut Context<World>, _: i64) -> Result<i64, Trap> {
        Ok(0)
    }
    let mut host = HostModule::new();
    host.add("spawn", host_fn!(bad_spawn));
    host.add("log", host_fn!(log));
    host.add("named", host_fn!(named));
    host.add("grow", host_fn!(grow));
    host.add("hurt", host_fn!(hurt));
    host.add("numbers", host_fn!(numbers));
    host.add("kept", host_fn!(kept));
    host.add("total", host_fn!(total));
    host.native("held", native_fn!(held));
    host.native("length", native_fn!(length));
    let package = package(&[("game", GAME)]);
    let program = package.program();
    let linked = program.link(&[host.module().expect("the host module verifies")]);
    assert!(matches!(linked, Err(driver::Error::Link(_))));
}
