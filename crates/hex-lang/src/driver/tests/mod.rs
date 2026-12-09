//! Tests of the driver: programs of several packages, linking, and
//! rendered diagnostics.
//!
//! - `library`: embedding: libraries' syscalls, natives, and packages.
//! - `prebuilt`: library files, and packages linked from their units.

mod library;
mod prebuilt;

use hex_link::{Image, LinkError};
use hex_vm::word;

use super::{
    compile, render,
    test_support::{database, package_with, run},
};

const UTIL: &str = "pub struct V { pub x: int, pub y: int }
                    pub fn square(x: int): int { x * x }
                    pub fn dot(a: V, b: V): int { (a.x * b.x) + (a.y * b.y) }
                    pub fn first<T: type(Copy)>(a: T, b: T): T { a }";

const APP: &str = "pub fn main(k: int): int {
                       let v = util::V { x: k, y: 2 };
                       util::square(k) + util::dot(v, v) + util::first(k, 0)
                   }";

// rule: 12.2.2, 12.7.5
#[test]
fn packages_call_each_other() {
    let program = package_with(&[("util", UTIL), ("app", APP)], &[("app", "util")]);
    // `square` and `dot` are imported from `util`; the generic `first` is
    // compiled into `app` itself.
    let app = program
        .modules()
        .iter()
        .find(|m| m.name == "app")
        .expect("`app` is compiled");
    let mut imported: Vec<(&str, &str)> = app
        .imports
        .iter()
        .map(|i| (i.module.as_str(), i.name.as_str()))
        .collect();
    imported.retain(|(module, _)| *module == "util");
    imported.sort();
    assert_eq!(imported, vec![("util", "dot"), ("util", "square")]);
    let results = run(&program, "app", "main", &[3 as word], 1).expect("`main` runs");
    assert_eq!(results[0], 9 + (9 + 4) + 3);
}

#[test]
fn package_order_does_not_matter() {
    let program = package_with(&[("app", APP), ("util", UTIL)], &[("app", "util")]);
    let results = run(&program, "app", "main", &[3 as word], 1).expect("`main` runs");
    assert_eq!(results[0], 9 + (9 + 4) + 3);
}

// rule: 12.8.1
#[test]
fn deep_nesting_compiles() {
    // Each is a tree tens of thousands of nodes deep, which every pass
    // walks recursively (see `crate::stack`).
    const DEPTH: usize = 10_000;
    let cases = [
        (format!("0{}", " + 1".repeat(DEPTH)), DEPTH),
        (format!("{}7{}", "(".repeat(DEPTH), ")".repeat(DEPTH)), 7),
        (format!("{}7{}", "{ ".repeat(DEPTH), " }".repeat(DEPTH)), 7),
        (format!("{}{{ {DEPTH} }}", "if k == 0 { 0 } else ".repeat(DEPTH)), DEPTH),
        (format!("{}k{}", "-(".repeat(DEPTH), ")".repeat(DEPTH)), 1),
    ];
    for (body, expected) in cases {
        let src = format!("pub fn main(k: int): int {{ {body} }}");
        // Compiled for the VM, and run at compile time.
        package_with(&[("app", &src)], &[]);
        let mut db = database(&[("app", &src)]);
        let app = db.interner.intern("app");
        let package = db.package_by_name(app).expect("`app` is added");
        let finished = super::evaluate::at_compile_time(&mut db, package, "main", &[1], 10_000_000)
            .unwrap_or_else(|stopped| panic!("{}", stopped.message));
        assert_eq!(finished.value, Some(expected as i64), "{}", &src[..60]);
    }
}

#[test]
fn diagnostics_are_rendered_with_their_place() {
    let mut db = database(&[("app", "pub fn main(): int {\n    nope\n}")]);
    let Err(diagnostics) = compile(&mut db) else { panic!("`nope` is not defined") };
    let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
    assert_eq!(
        messages,
        vec!["app.hxl:2:5: cannot find `nope` in this scope".to_string()]
    );
}

#[test]
fn a_frame_past_4_gib_is_an_error() {
    // 2^16 by 2^16 words is 32 GiB. Found by the fuzzer.
    let src = "struct M(N: int) { cells: [[int; N]; N] }
               pub fn main(): int { let m = M(65536) { cells: [[0; 65536]; 65536] }; m.cells[0][0] }";
    let mut db = database(&[("app", src)]);
    let Err(diagnostics) = compile(&mut db) else { panic!("the frame does not fit") };
    let messages: Vec<String> = diagnostics.iter().map(|d| render(&db, d)).collect();
    assert_eq!(
        messages,
        [
            "app.hxl:2:23: `main` holds more than 4 GiB of values on the stack; keep large values on the heap, as in a `List`"
        ]
    );
}

// rule: 12.4.1
#[test]
fn a_missing_library_function_fails_to_link_by_its_path() {
    const IO: &[(&str, &str)] = &[("io.hxl", "#[syscall] pub fn log(x: int);\n#[native] pub fn now(): int;")];
    let libraries = hex_runtime::library::Libraries::<()>::runtime().expect("the runtime's own functions install");
    for (src, kind, path) in [
        ("pub fn main(): int { io::log(1); 0 }", "syscall", "io::log"),
        ("pub fn main(): int { io::now() }", "native", "io::now"),
    ] {
        let mut db = database(&[("app", src)]);
        db.add_library("io", IO).expect("`io` is free");
        let units = compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d));
        let image = Image::new(units).expect("the units are well formed");
        let program = image.program();
        match program.link(&libraries) {
            Err(LinkError::NotProvided { kind: found, path: missing }) => {
                assert_eq!((found, missing.as_str()), (kind, path))
            }
            other => panic!("{src}: {:?}", other.err()),
        }
    }
}

// rule: 12.2.1
#[test]
fn exports_are_named_by_the_shortest_path() {
    let mut fs = crate::source::MemoryFileSystem::new();
    fs.insert(
        "util.hxl",
        "pub use package::physics;\npub use package::physics::step as go;\npub fn top(): int { 1 }",
    );
    fs.insert(
        "util/physics.hxl",
        "pub fn step(x: int): int { x + 1 }\npub fn far(): int { 10 }\nfn hidden() {}",
    );
    fs.insert(
        "app.hxl",
        "pub fn main(): int { util::physics::step(1) + util::go(2) + util::top() + util::physics::far() }",
    );
    let mut db = crate::db::Db::new(Box::new(fs)).expect("core declares what the compiler names");
    let util = db.add_file("util", "util.hxl");
    let app = db.add_file("app", "app.hxl");
    db.add_dependency(app, util).expect("no cycle");
    let units =
        compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d.iter().map(|d| render(&db, d)).collect::<Vec<_>>()));
    let program = Image::new(units).expect("the units are well formed");
    let util_module = program
        .modules()
        .iter()
        .find(|m| m.name == "util")
        .expect("`util` is compiled");
    let mut exported: Vec<&str> = util_module.exports.iter().map(|e| e.name.as_str()).collect();
    exported.sort();
    // `step` is reached as `go` and as `physics::step`, and named by the
    // shorter; `hidden` is not reachable.
    assert_eq!(exported, ["go", "physics::far", "top"]);
    let results = run(&program, "app", "main", &[], 1).expect("`main` runs");
    assert_eq!(results[0], 2 + 3 + 1 + 10);
}

// rule: 12.2.3, 12.7.5
#[test]
fn natives_are_imports_from_native_and_syscalls_are_table_entries() {
    const IO: &[(&str, &str)] = &[("io.hxl", "#[syscall] pub fn log(x: int);\n#[native] pub fn now(): int;")];
    let mut db = database(&[("app", "pub fn main(): int { io::log(1); io::log(2); io::now() }")]);
    db.add_library("io", IO).expect("`io` is free");
    let units = compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d));
    let module = |name: &str| {
        units
            .iter()
            .map(|unit| &unit.module)
            .find(|m| m.name == name)
            .unwrap_or_else(|| panic!("`{name}` is compiled"))
    };
    let app = module("app");
    // The native is imported from the module `native` by its path; the
    // syscall is one entry of the table, however often it is called.
    let imported: Vec<(&str, &str)> = app
        .imports
        .iter()
        .map(|i| (i.module.as_str(), i.name.as_str()))
        .collect();
    assert_eq!(imported, [("native", "io::now")]);
    let syscalls: Vec<&str> = app.syscalls.iter().map(|s| s.name.as_str()).collect();
    assert!(syscalls.contains(&"io::log"), "{syscalls:?}");
    assert_eq!(syscalls.iter().filter(|&&name| name == "io::log").count(), 1);
    // Neither is code of the library's package's module.
    let io = module("io");
    assert!(io.functions.is_empty() && io.exports.is_empty(), "{io:?}");
}

// rule: 12.4.5
#[test]
fn units_number_their_own_shapes_and_linking_merges_them() {
    // Both packages allocate nodes, but `app` allocates a pair first, so the
    // node has another id in each unit's table.
    const NODES: &str = "pub struct Node { pub next: ?&Node, pub v: int }
                         pub fn push(v: int, next: ?&Node): &Node { @alloc(Node { next, v }) }
                         pub fn sum(head: ?&Node): int {
                             var total = 0;
                             var at = head;
                             loop { match at { n! => { total += n.v; at = n.next; }, null => break total } }
                         }";
    const APP: &str = "struct Pair { a: &int, b: &int, n: int }
                       pub fn main(): int {
                           let k = 1;
                           let pair = @alloc(Pair { a: &k, b: &k, n: 0 });
                           var head: ?&util::Node = null;
                           var junk: List(&mut util::Node) = List::new();
                           for i in 0..3000 {
                               head = util::push(i, head);
                               junk.push(@alloc(util::Node { next: head, v: 0 }));
                               if junk.len() > 50 { junk = List::new(); }
                           }
                           util::sum(head) + pair.n
                       }";
    let mut db = database(&[("util", NODES), ("app", APP)]);
    let lookup = |db: &mut crate::db::Db, name: &str| {
        let symbol = db.interner.intern(name);
        db.package_by_name(symbol).expect("the package is added")
    };
    let (app, util) = (lookup(&mut db, "app"), lookup(&mut db, "util"));
    db.add_dependency(app, util).expect("no cycle");
    let units =
        compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d.iter().map(|d| render(&db, d)).collect::<Vec<_>>()));
    // Each table starts at `Leaf` and gives the node an id of its own.
    let node_id = |unit: &hex_link::Unit| {
        assert_eq!(
            unit.shapes.first(),
            Some(&hex_link::Shape::Leaf),
            "{}",
            unit.module.name
        );
        assert!(!unit.shape_sites.is_empty(), "`{}` allocates", unit.module.name);
        let is_node = |shape: &&hex_link::Shape| matches!(shape, hex_link::Shape::Struct { size: 16, .. });
        unit.shapes.iter().position(|shape| is_node(&shape))
    };
    let ids: Vec<_> = units.iter().map(node_id).collect();
    assert!(ids.iter().all(Option::is_some) && (ids[0] != ids[1]), "{ids:?}");
    let image = Image::new(units).expect("the units are well formed");
    // The node's shape is kept once, however many units use it.
    let nodes = image
        .shapes()
        .iter()
        .filter(|shape| matches!(shape, hex_link::Shape::Struct { size: 16, .. }))
        .count();
    assert_eq!(nodes, 1, "{:?}", image.shapes());
    // Collections run while the list of nodes is built, so a node traced
    // with the wrong shape would lose the rest of the list.
    let results = run(&image, "app", "main", &[], 1).expect("`main` runs");
    assert_eq!(results[0], (0..3000).sum::<u64>());
}

#[test]
fn any_function_runs_at_compile_time_with_scalar_arguments() {
    use super::evaluate::at_compile_time;
    let mut fs = crate::source::MemoryFileSystem::new();
    fs.insert(
        "app.hxl",
        "enum(u8) Mode { Off = 1, On = 9 }
         struct P { a: u8, b: i64 }
         pub fn add(x: int, b: bool, c: char): int { if b { x + (c as int) } else { x } }
         pub fn neg(x: i8): i8 { -x }
         pub fn mode(on: bool): Mode { if on { Mode::On } else { Mode::Off } }
         pub fn pair(a: u8, b: i64): P { P { a, b } }
         pub fn half(x: f64): f64 { x / 2.0 }
         pub fn id<T>(x: T): T { x }
         pub fn sum(xs: [int; 2]): int { xs[0] + xs[1] }",
    );
    fs.insert("app/physics.hxl", "pub fn step(x: int): int { x + 1 }");
    let mut db = crate::db::Db::new(Box::new(fs)).expect("core declares what the compiler names");
    let app = db.add_file("app", "app.hxl");
    compile(&mut db).unwrap_or_else(|d| panic!("{:?}", d.iter().map(|d| render(&db, d)).collect::<Vec<_>>()));
    let value = |db: &mut crate::db::Db, path: &str, args: &[u64]| {
        at_compile_time(db, app, path, args, 10_000)
            .unwrap_or_else(|stopped| panic!("{path}: {}", stopped.message))
            .value
    };
    // Scalars of every kind go in, and an integer, signed or not, comes out.
    assert_eq!(value(&mut db, "add", &[40, 1, 2]), Some(42));
    assert_eq!(value(&mut db, "neg", &[5]), Some(-5));
    assert_eq!(value(&mut db, "mode", &[1]), Some(9));
    assert_eq!(value(&mut db, "physics::step", &[1]), Some(2));
    // Any other result is given as its bytes.
    let pair = at_compile_time(&mut db, app, "pair", &[7, u64::MAX], 10_000).expect("`pair` runs");
    assert_eq!((pair.value, pair.bytes.len()), (None, 16));
    assert_eq!((pair.bytes[0], &pair.bytes[8..]), (7, &[0xFF; 8][..]));
    let half = at_compile_time(&mut db, app, "half", &[3.0f64.to_bits()], 10_000).expect("`half` runs");
    assert_eq!(half.bytes, 1.5f64.to_bits().to_le_bytes());
    // What cannot be called this way is refused before it runs.
    let refused = |db: &mut crate::db::Db, path: &str, args: &[u64]| {
        at_compile_time(db, app, path, args, 10_000)
            .map(|_| ())
            .expect_err("refused")
            .message
    };
    assert_eq!(refused(&mut db, "id", &[1]), "`id` is generic");
    assert_eq!(
        refused(&mut db, "sum", &[1]),
        "`sum` takes a `[i64; 2]`, which is not a scalar"
    );
    assert_eq!(refused(&mut db, "add", &[1]), "`add` takes 3 arguments, not 1");
    assert_eq!(refused(&mut db, "physics::far", &[]), "no function `physics::far`");
}
