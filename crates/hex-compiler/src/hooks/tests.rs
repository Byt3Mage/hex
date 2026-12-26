//! A test names the rules it covers in a `// rule: <id>` comment, after the
//! language definition.

use crate::{
    bodies::tests::{Program, file},
    db::Db,
    resolve::PackageId,
};

/// What a library declares that a program can begin with.
const HOOKS: &str = "
    use core::trap::TrapInfo;
    #[unsafe(start)] fn begin<T: type(Copy)>(stack: *usize, main: fn(): T): never { main(); loop {} }
    #[trap_handler] fn trapped(info: &TrapInfo): never { loop {} }
    struct Heap {}
    #[global_allocator] static HEAP: Heap = Heap {};
    unsafe impl Allocator for Heap {
        fn alloc(a: &Self, layout: Layout): ?*mut u8 { .none }
        unsafe fn free(a: &Self, block: *mut u8, layout: Layout) {}
        unsafe fn resize(a: &Self, block: *mut u8, from: Layout, to: Layout): ?*mut u8 { .none }
    }
";

fn messages(found: Vec<crate::diagnostics::Diagnostic>) -> Vec<String> {
    found.iter().map(|error| error.kind.to_string()).collect()
}

/// What is wrong with the hooks that a package declares
fn declared(text: &str) -> Vec<String> {
    let mut p = file(text);
    let app = p.app;
    messages(p.db.diagnostics(app))
}

/// The program `text`, with each library and what it depends on
fn program(text: &str, libraries: &[(&'static str, &str, &[&str])], uses: &[&str]) -> Program {
    let mut p = file(text);
    let mut known: Vec<(&str, PackageId)> = vec![("app", p.app)];
    for &(name, text, _) in libraries {
        let id =
            p.db.add_given(name, &[(&format!("{name}.hxl"), text)])
                .expect("a new name");
        known.push((name, id));
    }
    let all = libraries
        .iter()
        .map(|&(name, _, uses)| (name, uses))
        .chain([("app", uses)]);
    for (name, uses) in all {
        for used in uses {
            let id = |name: &str| known.iter().find(|own| own.0 == name).expect("it is one of them").1;
            p.db.add_dependency(id(name), id(used)).expect("no cycle");
        }
    }
    for &(_, id) in &known {
        assert_eq!(messages(p.db.diagnostics(id)), [""; 0]);
    }
    p
}

fn errors(p: &mut Program) -> Vec<String> {
    let app = p.app;
    p.db.program(app).map_or_else(messages, |_| Vec::new())
}

// rule: 4.6.13, 4.6.16, 4.6.27, 10.20.4, 14.5.1, 14.5.3, 14.6.1
#[test]
fn what_a_hook_must_be() {
    assert_eq!(declared(HOOKS), [""; 0]);
    let allocator = |ty: &str, bound: &str| {
        format!("the global allocator is of the type `{ty}`, which does not implement `{bound}`")
    };
    assert_eq!(
        declared("#[global_allocator] static A: i32 = 1;"),
        [allocator("i32", "Allocator")]
    );
    let handler = "a trap handler is a `fn(info: &TrapInfo): never`, and this is a";
    let start = "a start function is a `fn(stack: *usize, main: fn(...): ...): never`, and this is a";
    for (text, error) in [
        ("#[trap_handler] fn f() {}", format!("{handler} `fn(): void`")),
        (
            "#[trap_handler] fn f(x: &i32): never { loop {} }",
            format!("{handler} `fn(&i32): never`"),
        ),
        (
            "#[trap_handler] fn f(x: &core::trap::TrapInfo) {}",
            format!("{handler} `fn(&TrapInfo): void`"),
        ),
        (
            "#[unsafe(start)] fn f(): never { loop {} }",
            format!("{start} `fn(): never`"),
        ),
        (
            "#[unsafe(start)] fn f(s: *usize, main: fn(): void) {}",
            format!("{start} `fn(*usize, fn(): void): void`"),
        ),
        (
            "#[unsafe(start)] fn f(s: *u8, main: fn(): void): never { loop {} }",
            format!("{start} `fn(*u8, fn(): void): never`"),
        ),
    ] {
        assert_eq!(declared(text), [error], "{text}");
    }
    let twice = "fn a(i: &core::trap::TrapInfo): never { loop {} }";
    let twice = format!(
        "#[trap_handler] {twice} #[trap_handler] {}",
        twice.replace("fn a", "fn b")
    );
    assert_eq!(declared(&twice), ["the package declares `trap_handler` twice"]);
}

// rule: 14.5.2, 14.5.4, 14.5.5
#[test]
fn what_a_program_begins_with() {
    let main = "pub fn main() {}";
    let mut p = program(main, &[("io", HOOKS, &[])], &["io"]);
    let app = p.app;
    let found = p.db.program(app).expect("a whole program");
    let start = found.start.expect("a start function");
    assert_eq!(
        p.db.show_member(start.function.def, start.function.args),
        "io::begin(void)"
    );
    let path = |db: &Db, def| db.path(def);
    assert_eq!(path(&p.db, found.allocator.expect("one")), "io::HEAP");
    assert_eq!(path(&p.db, found.trap_handler.expect("one")), "io::trapped");

    let none = "no package of the program has a start function to call `main`; `std` has one";
    assert_eq!(errors(&mut program(main, &[], &[])), [none]);
    // A library that nothing uses is no part of the program.
    assert_eq!(errors(&mut program(main, &[("io", HOOKS, &[])], &[])), [none]);
    assert_eq!(errors(&mut program("", &[], &[])), [""; 0]);
    let io: &[(&str, &str, &[&str])] = &[("io", HOOKS, &[])];
    assert_eq!(
        errors(&mut program("", io, &["io"])),
        ["the program has no `main`, which is a `pub fn` in its root file"]
    );
    assert_eq!(
        errors(&mut program("fn main() {}", io, &["io"])),
        ["`main` must be `pub`"]
    );
    assert_eq!(
        errors(&mut program("pub fn main(x: i32) {}", io, &["io"])),
        ["the start function `io::begin` calls a `fn(): T`, and `main` is a `fn(i32): void`"]
    );
    assert_eq!(
        errors(&mut program("pub fn main<T>(): T { loop {} }", io, &["io"])),
        ["the start function `io::begin` calls a `fn(): T`, and `main` is a `fn(): T`"]
    );
    assert_eq!(
        errors(&mut program("pub fn main(): String { String::new() }", io, &["io"])),
        ["`String` does not implement `Copy`, which the parameter `T` of `begin` asks for"]
    );
}

// rule: 14.5.2
#[test]
fn the_package_that_depends_on_the_others_wins() {
    let main = "pub fn main() {}";
    let engine = "use core::trap::TrapInfo; #[trap_handler] fn mine(info: &TrapInfo): never { loop {} }";
    let mut p = program(
        main,
        &[("io", HOOKS, &[]), ("engine", engine, &["io"])],
        &["io", "engine"],
    );
    let app = p.app;
    let found = p.db.program(app).expect("a whole program");
    assert_eq!(p.db.path(found.trap_handler.expect("one")), "engine::mine");
    assert_eq!(p.db.path(found.allocator.expect("one")), "io::HEAP");

    let apart = [("io", HOOKS, &[][..]), ("engine", engine, &[][..])];
    let mut p = program(main, &apart, &["io", "engine"]);
    assert_eq!(
        errors(&mut p),
        [
            "`io` and `engine` both declare `trap_handler`, and neither depends on the other; the program must \
             declare its own"
        ]
    );
    let own = format!("{main} {}", engine.replace("mine", "last"));
    assert_eq!(errors(&mut program(&own, &apart, &["io", "engine"])), [""; 0]);
}
