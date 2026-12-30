//! Tests of name resolution. A test names the rules it covers in a
//! `// rule: <id>` comment, after the language definition.

use std::rc::Rc;

use hex_syntax::ast::ExprKind;

use super::*;
use crate::{
    db::{Db, PackageError},
    diagnostics::DiagnosticKind,
    source::MemoryFileSystem,
};

/// Enough of `core` for the tests.
const CORE: &[(&str, &str)] = &[
    (
        "core.hxl",
        "pub use package::list::List;\npub use package::list::Iterator;\npub use package::list::Len as Sized;\n\
         pub use package::list;\npub use package::list::sizeof;\nuse package::list::hidden;\npub use List as Array;",
    ),
    (
        "core/list.hxl",
        "pub struct List(T: type) {}\npub trait Iterator {}\npub trait Len {}\npub fn only_by_path() {}\npub fn hidden() {}\n\
         #[intrinsic(sizeof)]\npub fn sizeof(comptime T: type): usize;",
    ),
];

struct Program {
    db: Db,
    app: PackageId,
}

/// A program with the package `app`, whose files are `files`, by path.
fn program(files: &[(&str, &str)]) -> Program {
    let mut fs = MemoryFileSystem::new();
    for (path, text) in files {
        fs.insert(*path, *text);
    }
    let mut db = Db::new(Box::new(fs), CORE, crate::target::Target::HOST);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    Program { db, app }
}

/// A program of one file.
fn file(text: &str) -> Program {
    program(&[("app.hxl", text)])
}

impl Program {
    /// Every error up to name resolution, as `file: message (source text)`.
    fn errors(&mut self) -> Vec<String> {
        self.errors_in(self.app)
    }

    fn errors_in(&mut self, package: PackageId) -> Vec<String> {
        let mut found = self.db.declaration_diagnostics(package);
        found.retain(|error| !matches!(error.kind, DiagnosticKind::Type(_) | DiagnosticKind::Body(_)));
        let show = |error: Diagnostic| {
            let source = self.db.sources.get(error.file);
            let path = source.path.display().to_string().replace('\\', "/");
            format!("{path}: {} ({})", error.kind, &source.text[error.span.range()])
        };
        found.into_iter().map(show).collect()
    }

    fn check(&mut self, errors: &[&str]) {
        assert_eq!(self.errors(), errors);
    }

    /// The path of a definition from its package. An impl is `<impl>`.
    fn path(&self, def: DefId) -> String {
        let data = self.db.def(def);
        let name = data.name.map_or("<impl>", |name| self.db.text(name.name));
        match data.parent {
            Some(parent) => format!("{}::{name}", self.path(parent)),
            None => name.to_string(),
        }
    }

    fn find(&mut self, path: &str) -> DefId {
        let items = self.db.package_items(self.app);
        let found = items.defs.iter().find(|&&def| self.path(def) == path);
        *found.unwrap_or_else(|| panic!("no definition `{path}`"))
    }

    fn resolution(&mut self, path: &str) -> Rc<Resolution> {
        let def = self.find(path);
        self.db.resolution(def)
    }

    fn describe(&self, out: &Resolution, res: Res) -> String {
        match res {
            Res::Def(def) => self.path(def),
            Res::Local(local) => self.local(out, local),
            Res::Generic { owner, index } => format!("{}#{index}", self.path(owner)),
            Res::SelfType(owner) => format!("Self of {}", self.path(owner)),
            Res::Builtin(builtin) => format!("{builtin:?}"),
        }
    }

    /// `name#id`. Ids count the bindings of the definition from 0.
    fn local(&self, out: &Resolution, local: LocalId) -> String {
        let name = out.locals[local.index()].name.name;
        format!("{}#{}", self.db.text(name), local.index())
    }

    /// Every name in the definition `path`, in source order, as
    /// `text -> meaning`.
    fn names(&mut self, path: &str) -> Vec<String> {
        let def = self.find(path);
        let out = self.db.resolution(def);
        let file = self.db.def(def).file;
        let parsed = self.db.file_ast(file);
        let text = &self.db.sources.get(file).text;
        let mut names: Vec<_> = out
            .names
            .iter()
            .map(|(expr, &res)| {
                let span = parsed.ast[expr].span;
                let line = format!("{} -> {}", &text[span.range()], self.describe(&out, res));
                (span.start, std::cmp::Reverse(span.end), line)
            })
            .collect();
        names.sort();
        names.into_iter().map(|(_, _, line)| line).collect()
    }

    /// Every origin name in the definition `path`, in source order.
    fn origins(&mut self, path: &str) -> Vec<String> {
        let def = self.find(path);
        let out = self.db.resolution(def);
        let file = self.db.def(def).file;
        let mut origins: Vec<_> = out.origins.iter().map(|(&at, &res)| (at, res)).collect();
        origins.sort_by_key(|&(at, _)| at);
        let show = |(at, res): (u32, OriginRes)| {
            let text = &self.db.sources.get(file).text[at as usize..];
            let end = text[1..]
                .find(|c: char| !c.is_alphanumeric())
                .map_or(text.len(), |end| end + 1);
            let meaning = match res {
                OriginRes::Static => "static".to_string(),
                OriginRes::Generic { owner, index } => format!("{}#{index}", self.path(owner)),
                OriginRes::Param(local) => self.local(&out, local),
                OriginRes::FnTypeParam { index, .. } => format!("fn type #{index}"),
            };
            format!("{} -> {meaning}", &text[..end])
        };
        origins.into_iter().map(show).collect()
    }
}

// -------------------------------------------------------------------------
// Modules and imports

// rule: 4.1.2, 4.1.3, 4.1.4, 4.2.1, 4.2.2
#[test]
fn modules_files_and_imports() {
    let mut p = program(&[
        (
            "app.hxl",
            "mod util { pub fn helper() {} }\nuse physics::step;\nuse util::{helper as h, helper};\n\
             use package::tools::deep::probe;\nfn main() { step(); h(); helper(); physics::step(); probe(); }",
        ),
        ("app/physics.hxl", "pub fn step() { collide::check(); }"),
        (
            "app/physics/collide.hxl",
            "pub fn check() { super::super::util::helper(); package::util::helper(); }",
        ),
        ("app/tools/deep.hxl", "pub fn probe() {}"),
        ("app/notes.txt", "not a module"),
        ("other.hxl", "not in the package"),
    ]);
    p.check(&[]);
    assert_eq!(
        p.names("app::main"),
        [
            "step -> app::physics::step",
            "h -> app::util::helper",
            "helper -> app::util::helper",
            "physics::step -> app::physics::step",
            "physics -> app::physics",
            "probe -> app::tools::deep::probe",
        ]
    );
    assert_eq!(
        p.names("app::physics::collide::check"),
        [
            "super::super::util::helper -> app::util::helper",
            "super::super::util -> app::util",
            "super::super -> app",
            "super -> app::physics",
            "package::util::helper -> app::util::helper",
            "package::util -> app::util",
            "package -> app",
        ]
    );
    assert_eq!(p.db.package_items(p.app).files.len(), 4);
}

// rule: 4.1.4, 4.1.5
#[test]
fn bad_modules() {
    let mut p = program(&[
        ("app.hxl", "mod a {}"),
        ("app/a.hxl", ""),
        ("app/fn.hxl", ""),
        ("app/two-words/x.hxl", ""),
    ]);
    p.check(&[
        "app/a.hxl: `a` is defined more than once in this scope ()",
        "app.hxl: `fn` cannot name a module: a module's name is an identifier that is not a keyword ()",
        "app.hxl: `two-words` cannot name a module: a module's name is an identifier that is not a keyword ()",
    ]);
    program(&[]).check(&["app.hxl: the root file of package `app` cannot be read from `app.hxl` ()"]);
}

// rule: 4.1.6, 4.3.8, 4.3.10, 4.3.11
#[test]
fn marks_and_items_out_of_place() {
    file(
        "pub(super) fn a() {}\nstruct S { pub(super) x: u8 }\nfn f() { use a::b; mod m {} pub fn g() {} }\n\
         pub trait T { pub fn t(); }\nimpl T for S { pub fn t() {} }\nimpl S { pub fn s() {} fn p() {} }",
    )
    .check(&[
        "app.hxl: `pub(super)` in the root module, which has no parent (a)",
        "app.hxl: `pub(super)` in the root module, which has no parent (pub(super) x: u8)",
        "app.hxl: `use` is only allowed at module level (use a::b;)",
        "app.hxl: `mod` is only allowed at module level (mod m {})",
        "app.hxl: an item in a block takes no `pub` (g)",
        "app.hxl: a trait's member takes no `pub` (t)",
        "app.hxl: a member of a trait's impl takes no `pub` (t)",
    ]);
}

// rule: 4.3.1, 4.3.2, 4.3.3, 4.3.5, 4.3.6
#[test]
fn visibility() {
    program(&[
        (
            "app.hxl",
            "mod util { fn hidden() {} mod child { fn f() { super::hidden(); } } }\nuse util::hidden;\n\
             fn main() { util::hidden(); a::near(); a::b::deep(); }",
        ),
        (
            "app/a.hxl",
            "fn secret() {}\npub(super) fn near() {}\npub(package) fn wide() {}\n\
             mod b { pub fn deep() {} fn g() { super::secret(); } }",
        ),
        (
            "app/c.hxl",
            "fn h() { package::a::wide(); package::a::near(); package::a::secret(); }",
        ),
    ])
    .check(&[
        "app.hxl: `hidden` is private (hidden)",
        "app.hxl: `hidden` is private (hidden)",
        "app.hxl: `b` is private (b)",
        "app/c.hxl: `secret` is private (secret)",
    ]);
}

// rule: 4.2.1, 4.3.7
#[test]
fn imports_wait_for_each_other() {
    let mut p = file(
        "use a::x;\nmod a { pub use super::b::y as x; }\nmod b { pub use super::c::y; }\nmod c { pub fn y() {} }\n\
         fn main() { x(); }",
    );
    p.check(&[]);
    assert_eq!(p.names("app::main"), ["x -> app::c::y"]);
    file("use x as y;\nuse y as x;").check(&[
        "app.hxl: cannot find `x` in this scope (x)",
        "app.hxl: cannot find `y` in this scope (y)",
    ]);
}

// rule: 4.2.1, 4.2.3
#[test]
fn import_errors() {
    file(
        "use nowhere::thing;\nuse m::missing;\nuse Color::red;\nuse super::x;\nuse package::m::package;\nuse package;\n\
         use package as root;\nmod m { use super; use super::super; use super as up; }\nunion Color { red }\n\
         fn f() { root::m::up::f(); }",
    )
    .check(&[
        "app.hxl: cannot find `nowhere` in this scope (nowhere)",
        "app.hxl: cannot find `missing` in module `m` (missing)",
        "app.hxl: `Color` is not a module, and `use` goes through modules only (Color)",
        "app.hxl: the root module has no parent for `super` to name (super)",
        "app.hxl: `package` only starts a path (package)",
        "app.hxl: a `use` of `package` alone needs a name: write `use package as name;` (package)",
        "app.hxl: a `use` of `super` alone needs a name: write `use super as name;` (super)",
        "app.hxl: the root module has no parent for `super` to name (super)",
        "app.hxl: `up` is private (up)",
    ]);
}

// rule: 4.4.1, 4.3.7
#[test]
fn duplicates() {
    file(
        "fn a() {}\nstruct a {}\nmod m { pub fn b() {} }\nuse m::b;\nfn b() {}\npub use package::m;\n\
         fn f() { fn g() {} static g: u8 = 1; }\nimpl a { fn n() {} const n: u8 = 1; }",
    )
    .check(&[
        "app.hxl: `a` is defined more than once in this scope (a)",
        "app.hxl: `g` is defined more than once in this scope (g)",
        "app.hxl: `n` is defined more than once in this scope (n)",
        "app.hxl: `b` is defined more than once in this scope (b)",
    ]);
}

// rule: 4.1.8, 4.1.9, 4.2.4, 4.3.4, 4.3.7, 4.4.2
#[test]
fn other_packages() {
    let mut p = program(&[
        (
            "engine.hxl",
            "pub mod math { pub struct Vec2 {} struct Hidden {} }\npub fn tick() {}\nfn internal() {}\n\
             pub use package::physics;\npub use package::audio::play;",
        ),
        ("engine/physics.hxl", "pub fn step() {}"),
        ("engine/audio.hxl", "pub fn play() {}"),
        ("engine/net.hxl", "pub fn send() {}"),
        (
            "app.hxl",
            "use engine::math::Vec2;\nuse engine::net::send;\nfn engine() {}\n\
             fn f(io: Vec2) { engine::physics::step(); engine::play(); engine::internal(); io::read(); io; }",
        ),
        (
            "app/a.hxl",
            "fn f() { engine::tick(); io::read(); engine::math::Hidden; fn io() {} }",
        ),
        ("lonely.hxl", "fn f() { engine::tick(); }"),
    ]);
    let engine = p.db.add_package("engine", "engine.hxl").expect("a new name");
    let lonely = p.db.add_package("lonely", "lonely.hxl").expect("a new name");
    let io =
        p.db.add_given("io", &[("io.hxl", "pub extern \"hex\" fn read(): u8;")])
            .expect("a new name");
    p.db.add_dependency(p.app, io).expect("no cycle");
    p.db.add_dependency(p.app, engine).expect("no cycle");
    assert_eq!(p.db.add_dependency(engine, p.app), Err(PackageError::Cycle));
    assert_eq!(
        p.db.add_package("io", "io.hxl"),
        Err(PackageError::Duplicate("io".to_string()))
    );
    assert_eq!(p.errors_in(engine), [""; 0]);
    assert_eq!(
        p.errors_in(lonely),
        ["lonely.hxl: cannot find `engine` in this scope (engine)"]
    );
    p.check(&[
        "app.hxl: `engine` is the name of a dependency, so no item or import of this package may have it (engine)",
        "app/a.hxl: `io` is the name of a dependency, so no item or import of this package may have it (io)",
        "app.hxl: `net` is private (net)",
        "app.hxl: `internal` is private (internal)",
        "app/a.hxl: `Hidden` is private (Hidden)",
    ]);
}

// rule: 4.4.2, 4.5.6, 11.5.1
#[test]
fn prelude_and_builtins() {
    let mut p = file(
        "fn f(a: List(u12), b: Array, c: Sized) { core::list::only_by_path(); sizeof(bool); }\n\
         mod m { struct List {} fn g(a: List, u8: any) { u8; } }",
    );
    p.check(&[]);
    assert_eq!(p.errors_in(Db::CORE), [""; 0]);
    assert_eq!(
        p.names("app::f"),
        [
            "List -> core::list::List",
            "u12 -> Int { signed: false, bits: 12 }",
            "Array -> core::list::List",
            "Sized -> core::list::Len",
            "core::list::only_by_path -> core::list::only_by_path",
            "core::list -> core::list",
            "core -> core",
            "sizeof -> core::list::sizeof",
            "bool -> Bool",
        ]
    );
    assert_eq!(p.names("app::m::g")[..2], ["List -> app::m::List", "any -> Any"]);
    file("fn f() { hidden; list; @sizeof(u8); only_by_path; @nope(); int; u65; u0; i08; core::hidden; }").check(&[
        "app.hxl: `sizeof` is a plain function, which is called without `@` (@sizeof)",
        "app.hxl: cannot find the macro `nope` (@nope)",
        "app.hxl: cannot find `hidden` in this scope (hidden)",
        "app.hxl: cannot find `list` in this scope (list)",
        "app.hxl: cannot find `only_by_path` in this scope (only_by_path)",
        "app.hxl: cannot find `int` in this scope (int)",
        "app.hxl: cannot find `u65` in this scope (u65)",
        "app.hxl: cannot find `u0` in this scope (u0)",
        "app.hxl: cannot find `i08` in this scope (i08)",
        "app.hxl: `hidden` is private (hidden)",
    ]);
}

// rule: 6.1.6
#[test]
fn constants_a_trait_fixes() {
    let mut p = file(
        "trait Conv(T: type) { const Out: type; }\nfn f(Out: u8, x: any(Conv(u8, Out = bool)), y: any(Conv(z = u8))) {}",
    );
    p.check(&[]);
    assert_eq!(
        p.names("app::f")[3..5],
        ["u8 -> Int { signed: false, bits: 8 }", "bool -> Bool"]
    );
}

// rule: 4.4.10
#[test]
fn traits_in_scope() {
    let mut p = file(
        "mod a { pub trait Far {} pub trait Used {} }\nuse a::Used as Other;\ntrait Near {}\n\
         fn f(Near: u8) { trait Inner {} fn g() {} }",
    );
    let g = p.find("app::f::g");
    let traits: Vec<String> = p.db.traits_in_scope(p.db.def(g).scope).map(|def| p.path(def)).collect();
    assert_eq!(
        traits,
        [
            "app::f::Inner",
            "app::Near",
            "app::a::Used",
            "core::list::Iterator",
            "core::list::Len"
        ]
    );
}

// -------------------------------------------------------------------------
// Paths

// rule: 4.2.2, 4.2.3, 4.4.3, 4.4.6, 5.6.6
#[test]
fn path_roots() {
    let mut p = file(
        "mod m { pub fn f() {} fn g() { super; super::m::f(); m::f(); } }\n\
         fn h() { package; super::m; m::super::f(); m::package; List::new; S::m::f; }\nstruct S {}",
    );
    p.check(&[
        "app.hxl: cannot find `m` in this scope (m)",
        "app.hxl: the root module has no parent for `super` to name (super)",
        "app.hxl: `super` only starts a path (super)",
        "app.hxl: `package` only starts a path (package)",
    ]);
    // What comes after a type depends on the type.
    assert_eq!(
        p.names("app::h"),
        [
            "package -> app",
            "m -> app::m",
            "m -> app::m",
            "List -> core::list::List",
            "S -> app::S"
        ]
    );
}

// -------------------------------------------------------------------------
// Inside a definition

// rule: 4.4.2, 4.4.4
#[test]
fn blocks_and_shadowing() {
    let mut p = file("fn g() {}\nfn f(x: u8) { g(); x; x := x; x; { fn g() { x; } g(); y := 1; } y; g := 1; g; }");
    p.check(&[
        "app.hxl: cannot find `y` in this scope (y)",
        "app.hxl: `x` is from the function around this item, and an item in a function sees only other items (x)",
    ]);
    assert_eq!(
        p.names("app::f")[1..],
        [
            "g -> app::g",
            "x -> x#0",
            "x -> x#0",
            "x -> x#1",
            "g -> app::f::g",
            "g -> g#3"
        ]
    );
}

// rule: 4.4.4
#[test]
fn what_an_item_in_a_function_does_not_see() {
    let mut p = file(
        "fn f<N: usize>(comptime k: usize, a: i32) {\n\
             z := 1; const A: usize = N + k; fn g() { a; fn h() { z; } }\n\
             struct S { x: [u8; N] }\n\
             nope;\n\
         }\n\
         fn other() { a; z; const B: usize = N; }\n\
         fn outside(x: Self) {}",
    );
    let around = |name: &str| {
        format!(
            "app.hxl: `{name}` is from the function around this item, and an item in a function sees only other items ({name})"
        )
    };
    let nowhere = |name: &str| format!("app.hxl: cannot find `{name}` in this scope ({name})");
    let found = [
        nowhere("nope"),
        around("N"),
        around("k"),
        around("a"),
        around("z"),
        around("N"),
        nowhere("a"),
        nowhere("z"),
        nowhere("N"),
        "app.hxl: `Self` is only available inside a type, trait, or impl (Self)".to_string(),
    ];
    p.check(&found.each_ref().map(String::as_str));
}

// rule: 4.4.4, 4.4.9
#[test]
fn parameters() {
    let mut p = file(
        "fn f<T: type(Iterator), N: usize>(comptime K: usize, a: [T; N], b: sizeof(a)): [T; K] { K; b; }\n\
         impl<T> List(T) { fn m<U>(x: T, y: U): Self { fn n() { T; Self; } } }\n\
         struct S(T: type, N: usize) { next: Self, data: [T; N] }\nunion E { a = Self::b }\n\
         trait Tr(R: type) { fn t(a: Self): R; }",
    );
    p.check(&[
        "app.hxl: `T` is from the function around this item, and an item in a function sees only other items (T)",
        "app.hxl: `Self` is from the function around this item, and an item in a function sees only other items (Self)",
    ]);
    assert_eq!(
        p.names("app::f")[1..],
        [
            "usize -> Usize",
            "usize -> Usize",
            "T -> app::f#0",
            "N -> app::f#1",
            "sizeof -> core::list::sizeof",
            "a -> a#0",
            "T -> app::f#0",
            "K -> app::f#2",
            "K -> app::f#2",
            "b -> b#1",
        ]
    );
    assert_eq!(
        p.names("app::<impl>::m"),
        [
            "T -> app::<impl>#0",
            "U -> app::<impl>::m#0",
            "Self -> Self of app::<impl>"
        ]
    );
    assert_eq!(
        p.names("app::S")[1..],
        ["Self -> Self of app::S", "T -> app::S#0", "N -> app::S#1"]
    );
    assert_eq!(p.names("app::E"), ["Self -> Self of app::E"]);
    assert_eq!(p.names("app::Tr::t"), ["Self -> Self of app::Tr", "R -> app::Tr#0"]);
}

// rule: 4.4.4, 4.4.9, 10.8.6
#[test]
fn parameter_errors() {
    file(
        "fn a<T, T>() {}\nfn b<T>(T: u8, x: u8, .{ x, y }: T) {}\nfn c(comptime .{ n }: u8) {}\n\
         fn d(a: sizeof(z), z: u8) {}\nfn e() { |x, x| x; |x| |x| x; }\nstruct S('static) {}\n\
         fn g(f: fn(a: u8, a: u8)) {}\nfn h(comptime N: usize, N: usize) {}",
    )
    .check(&[
        "app.hxl: `T` is bound more than once in the same pattern or parameter list (T)",
        "app.hxl: `x` is bound more than once in the same pattern or parameter list (x)",
        "app.hxl: `T` is bound more than once in the same pattern or parameter list (T)",
        "app.hxl: a comptime parameter must be a plain name (.{ n })",
        "app.hxl: cannot find `z` in this scope (z)",
        "app.hxl: `x` is bound more than once in the same pattern or parameter list (x)",
        "app.hxl: `'static` is the origin of static data, and cannot be declared ('static)",
        "app.hxl: `a` is bound more than once in the same pattern or parameter list (a)",
        "app.hxl: `N` is bound more than once in the same pattern or parameter list (N)",
    ]);
}

// rule: 4.4.5, 9.12.2, 9.12.10, 9.12.14
#[test]
fn patterns() {
    let mut p = file(
        "const LIMIT: u8 = 1;\nmod m { pub const TOP: u8 = 9; }\n\
         fn f(v: u8) {\n match v { LIMIT => 0, m::TOP => 1, LIMIT..=m::TOP => 2, mut LIMIT => LIMIT, }\n\
         match v { .{ a, b: [c, ..mut d] } | .{ c, a, d } => { a; c; d; } x! if x => x, }\n\
         mut .{ s, t } := v; }",
    );
    p.check(&[]);
    let names = p.names("app::f");
    assert_eq!(
        names
            .iter()
            .filter(|line| line.starts_with("LIMIT"))
            .collect::<Vec<_>>(),
        ["LIMIT -> app::LIMIT", "LIMIT -> LIMIT#1"]
    );
    assert!(names.contains(&"d -> d#4".to_string()), "{names:?}");
    let out = p.resolution("app::f");
    let mutable: Vec<bool> = out.locals.iter().map(|local| local.mutable).collect();
    assert_eq!(mutable, [false, true, false, false, true, false, true, true]);
    assert_eq!(
        out.pats.values().filter(|res| matches!(res, PatRes::Named(_))).count(),
        1
    );

    file("fn f(v: u8) { match v { .{ a, b } | .{ a } | .{ a, b, c } => a, .{ a, a } => a } }").check(&[
        "app.hxl: `b` is not bound in every alternative of this pattern (.{ a })",
        "app.hxl: `c` is not bound in every alternative of this pattern (c)",
        "app.hxl: `a` is bound more than once in the same pattern or parameter list (a)",
    ]);
}

// rule: 4.4.5
#[test]
fn a_local_hides_a_constant_from_patterns() {
    let mut p = file("const N: u8 = 1;\nfn f(v: u8) { mut N := v; match v { N => N } }");
    p.check(&[]);
    assert_eq!(
        p.names("app::f"),
        [
            "u8 -> Int { signed: false, bits: 8 }",
            "v -> v#0",
            "v -> v#0",
            "N -> N#2"
        ]
    );
}

// rule: 9.2.6, 9.11.1, 9.13.3, 10.7.13, 10.7.17
#[test]
fn where_bindings_reach() {
    file("fn f(v: u8) { if a := v, a, b := a { a; b; } else { b; } }")
        .check(&["app.hxl: cannot find `b` in this scope (b)"]);
    file(
        "fn f(v: u8) { if a := v { a; } else { a; } while b := v { b; } b;\n\
         c := v else { c; return; }; c; v catch |e| e; e; errdefer |r| { r; d; }; r; d := 1; for i in i { i; } }",
    )
    .check(&[
        "app.hxl: cannot find `a` in this scope (a)",
        "app.hxl: cannot find `b` in this scope (b)",
        "app.hxl: cannot find `c` in this scope (c)",
        "app.hxl: cannot find `e` in this scope (e)",
        "app.hxl: cannot find `d` in this scope (d)",
        "app.hxl: cannot find `r` in this scope (r)",
        "app.hxl: cannot find `i` in this scope (i)",
    ]);
}

// rule: 9.11.6, 9.11.9, 10.7.6
#[test]
fn jumps() {
    let mut p = file(
        "fn f(v: u8) { a: loop { b: while v { break; continue :a; } a: for x in v { break :a; } break :a 1; }\n\
         loop { comptime for x in v { break; } comptime if v { break; } } }",
    );
    p.check(&[]);
    let out = p.resolution("app::f");
    let def = p.find("app::f");
    let file_id = p.db.def(def).file;
    let parsed = p.db.file_ast(file_id);
    let mut jumps: Vec<(u32, &str)> = out
        .jumps
        .iter()
        .map(|(&jump, &target)| {
            let kind = match parsed.ast[target].kind {
                ExprKind::Loop { .. } => "loop",
                ExprKind::While { .. } => "while",
                _ => "for",
            };
            (parsed.ast[jump].span.start, kind)
        })
        .collect();
    jumps.sort();
    let targets: Vec<&str> = jumps.into_iter().map(|(_, kind)| kind).collect();
    assert_eq!(targets, ["while", "loop", "for", "loop", "for", "loop"]);

    file(
        "fn f(v: u8) { break; continue :a; a: loop { || { break; }; defer { break :a; } comptime { continue; };\n\
         [0; { break; }]; defer { loop { break; } } } while { break; } {} for x in { continue; } {} }",
    )
    .check(&[
        "app.hxl: `break` outside of a loop (break)",
        "app.hxl: there is no loop named `a` around this (a)",
        "app.hxl: `break` cannot leave a closure (break)",
        "app.hxl: `break` cannot leave a deferred statement (a)",
        "app.hxl: `continue` cannot leave a `comptime` expression (continue)",
        "app.hxl: `break` cannot leave a `comptime` expression (break)",
        "app.hxl: `break` outside of a loop (break)",
        "app.hxl: `continue` outside of a loop (continue)",
    ]);
}

// rule: 9.8.2, 9.9.2
#[test]
fn what_depends_on_types_is_left() {
    let mut p = file(
        "fn area(x: u8) {}\nconst c: u8 = 1;\nfn f(v: u8) { v.area(); v.c(); v?.area(); .{ idle, v }; .idle; .{ x: nope }; .{ nope() };\n\
         { area := v; v.area(); } }",
    );
    p.check(&[
        "app.hxl: cannot find `idle` in this scope (idle)",
        "app.hxl: cannot find `nope` in this scope (nope)",
        "app.hxl: cannot find `nope` in this scope (nope)",
    ]);
    let area = p.find("app::area");
    let found: Vec<DefId> = p.resolution("app::f").method_fns.values().copied().collect();
    assert_eq!(found, [area, area]);
}

// rule: 9.14.1
#[test]
fn locals_know_their_closure() {
    let mut p = file("fn f(a: u8) { |b| { c := a; |d| (b + c + d) }; e := a; }");
    p.check(&[]);
    let out = p.resolution("app::f");
    let closures: Vec<_> = out.locals.iter().map(|local| local.closure).collect();
    let [None, Some(outer), Some(also_outer), Some(inner), None] = closures[..] else {
        panic!("{closures:?}")
    };
    assert!((outer == also_outer) && (outer != inner));
}

// rule: 10.8.1, 10.8.2, 10.8.6, 10.9.1, 10.9.2, 10.9.4
#[test]
fn origins() {
    let mut p = file(
        "fn f<'o, T: type('o), 'p: 'b>(a: &'b T, b: &'o T, .{ c }: T): &'b.x T where 'o: 'static, 'a.y: 'o {\n\
         x: &'a T = a; |a: &T|: &'a T { a }; a := x; y: &'a T = a; }\n\
         struct Ref(T: type('o), 'o) { r: &'o T }\nimpl<'i> Ref(u8, 'i) { fn m(a: &'i u8) {} fn n(i: &u8): &'i u8 { i } }\n\
         fn g(x: &u8, f: fn(y: &u8): &'x u8, h: fn(x: &u8): &'x u8) {}",
    );
    p.check(&[]);
    assert_eq!(
        p.origins("app::f"),
        [
            "'o -> app::f#0",
            "'b -> b#1",
            "'b -> b#1",
            "'o -> app::f#0",
            "'b -> b#1",
            "'o -> app::f#0",
            "'static -> static",
            "'a -> a#0",
            "'o -> app::f#0",
            "'a -> a#0",
            "'a -> a#4",
            // A local of the same name is no parameter.
            "'a -> a#0",
        ]
    );
    assert_eq!(p.origins("app::Ref"), ["'o -> app::Ref#1", "'o -> app::Ref#1"]);
    assert_eq!(p.origins("app::<impl>"), ["'i -> app::<impl>#0"]);
    assert_eq!(p.origins("app::<impl>::m"), ["'i -> app::<impl>#0"]);
    assert_eq!(p.origins("app::<impl>::n"), ["'i -> i#0"]);
    assert_eq!(p.origins("app::g"), ["'x -> x#0", "'x -> fn type #0"]);
}

// rule: 10.8.1, 10.8.2
#[test]
fn origin_errors() {
    let not = |name: &str| {
        format!(
            "app.hxl: an origin names a parameter declared by a plain name at run time, and `{name}` is not one ('{name})"
        )
    };
    let none = |name: &str| {
        format!(
            "app.hxl: cannot find the origin `'{name}`: it is an origin parameter, or `'` and the name of a parameter ('{name})"
        )
    };
    let mut p = file(
        "static s: u8 = 1;\nfn a(.{ c }: u8, comptime N: usize): struct { &'c u8, &'N u8, &'s u8, &'nope u8 } {\n\
         y := 1; x: &'y u8 = y; fn g(): &'c u8 { } }\nfn b<'o>(o: &u8) {}",
    );
    let found = p.errors();
    assert_eq!(
        found,
        [
            not("c"),
            not("N"),
            not("s"),
            none("nope"),
            not("y"),
            none("c"),
            "app.hxl: the origin parameter `'o` and the parameter `o` would name one origin; rename either (o)"
                .to_string(),
        ]
    );
}

// rule: 14.8.3, 14.8.4, 14.8.6
#[test]
fn assembly() {
    let mut p = file(
        "fn init() {}\nfn f(v: u64) { asm x86_64 [rax: v, rbx: nope, rcx: _, rdx: mut v] { add rax, v; mov rcx, [rsi + 8]: u64; again: jmp again; call init; } nope; }",
    );
    p.check(&[
        "app.hxl: cannot find `nope` in this scope (nope)",
        "app.hxl: cannot find `nope` in this scope (nope)",
    ]);
    assert_eq!(
        p.names("app::f")[1..],
        [
            "v -> v#0",
            "v -> v#0",
            "v -> v#0",
            "u64 -> Int { signed: false, bits: 64 }",
            "init -> app::init"
        ]
    );
}

// rule: 4.6.28, 4.6.29
#[test]
fn functions_that_have_no_caller() {
    let mut p = file(
        "#[at_caller] fn a() {}\n#[at_caller] extern \"C\" fn b() {}\n#[at_caller, unsafe(export_name(\"x\"))] fn c() {}\n\
         #[at_caller, trap_handler] fn d() {}\n#[at_caller, unsafe(start)] fn e(stack: *usize, main: fn()): never { loop {} }\n\
         trait T { #[at_caller] fn f(); #[at_caller] fn g() {} }\nextern \"C\" { #[at_caller] fn h(); }\n\
         #[at_caller] struct I {}\n#[at_caller(3)] fn j() {}",
    );
    p.check(&[
        "app.hxl: `at_caller` cannot go on an `extern` function, which is called from outside of Hexlang (at_caller)",
        "app.hxl: `at_caller` cannot go on a function with an `export_name`, which is called from outside of Hexlang (at_caller)",
        "app.hxl: `at_caller` cannot go on a trap handler, which is called from outside of Hexlang (at_caller)",
        "app.hxl: `at_caller` cannot go on a start function, which is called from outside of Hexlang (at_caller)",
        "app.hxl: `at_caller` goes on a function with a body, as that of an impl (at_caller)",
        "app.hxl: `at_caller` goes on a function with a body, as that of an impl (at_caller)",
        "app.hxl: `at_caller` goes on a function (at_caller)",
        "app.hxl: `at_caller` is written alone (at_caller(3))",
        "app.hxl: a trap handler is a `fn(info: &TrapInfo): never`, and this is a `fn(): void` (d)",
    ]);
}

// rule: 4.6.22, 14.1.4, 14.1.8
#[test]
fn functions_for_no_processor() {
    let mut p = file(
        "#[target_feature(avx2, avx3)] fn a() {}\n#[target_feature(avx2), inline(always)] fn b() {}\n\
         #[target_feature(avx2), inline(never)] fn c() {}\n#[target_feature()] fn d() {}\n\
         trait T { #[target_feature(fma)] fn e(); #[target_feature(sse3)] unsafe fn f(); }\nstruct S {}\n\
         impl T for S { #[target_feature(bmi1)] fn e() {} #[target_feature(sse3)] unsafe fn f() {} }\n\
         impl S { #[target_feature(avx)] fn g() {} }\n#[target_feature(avx), trap_handler] fn h() {}",
    );
    let of_trait = "a safe method of a trait, as code that knows only the trait may call it on any processor";
    p.check(&[
        "app.hxl: there is no processor feature `avx3` (target_feature(avx2, avx3))",
        "app.hxl: `target_feature` cannot go on a function that is `inline(always)`, as a caller for any processor cannot hold its code (target_feature(avx2))",
        "app.hxl: `target_feature` is written with processor features, as in `target_feature(avx2)` (target_feature())",
        &format!("app.hxl: `target_feature` cannot go on {of_trait} (target_feature(fma))"),
        &format!("app.hxl: `target_feature` cannot go on {of_trait} (target_feature(bmi1))"),
        "app.hxl: a trap handler is a `fn(info: &TrapInfo): never`, and this is a `unsafe fn(): void` (h)",
    ]);
}

// rule: 4.6.1, 4.6.4, 4.6.5, 4.6.7, 4.6.14, 4.6.15, 4.6.18, 4.6.20, 4.6.21, 4.6.22, 4.6.25, 4.6.26
#[test]
fn attributes() {
    let mut p = file(
        "#[repr(C, align(N))]\nstruct A(N: usize) {}\n#[repr(align(M))]\nstruct B {}\n\
         #[inline(always), cold] fn a() {}\n#[inline(sometimes)] fn b() {}\n#[inline] fn c() {}\n#[nope] fn d() {}\n\
         #[link(\"z\")] extern \"C\" { fn e(); #[thread_local] static f: u8; }\n#[link(\"z\")] fn g() {}\n\
         #[unsafe(export_name(\"x\")), target_feature(avx2, fma)] fn h() {}\n#[export_name(\"x\")] fn i() {}\n#[unsafe(cold)] fn j() {}\n\
         #[must_use] union K { a }\n#[builtin] fn l() {}\n#[repr(C)] mod m {}\n#[repr(C)] fn n() {}",
    );
    p.check(&[
        "app.hxl: `inline` is written as `inline(always)` or `inline(never)` (inline(sometimes))",
        "app.hxl: `inline` is written as `inline(always)` or `inline(never)` (inline)",
        "app.hxl: there is no attribute `nope` (nope)",
        "app.hxl: `link` goes on an `extern` block (link(\"z\"))",
        "app.hxl: `export_name` makes a promise the compiler cannot check, so it is written `#[unsafe(export_name(...))]` (export_name(\"x\"))",
        "app.hxl: `cold` promises nothing, so it takes no `unsafe` (unsafe(cold))",
        "app.hxl: only `core` may use `builtin` (builtin)",
        "app.hxl: `repr` goes on a struct or a union (repr(C))",
        "app.hxl: `repr` goes on a struct or a union (repr(C))",
        "app.hxl: cannot find `M` in this scope (M)",
    ]);
    assert_eq!(p.names("app::A"), ["N -> app::A#0", "usize -> Usize"]);
}

// rule: 3.1.2, 10.22.1, 10.22.9
#[test]
fn foreign_blocks() {
    let mut p = file(
        "extern struct Window;\npub extern \"C\" { fn close(w: *mut Window); pub static count: u8; }\n\
         fn f(w: *mut Window) { close(w); count; }\nmod m { fn g() { super::count; super::close; } }\n\
         fn close() {}\nfn h();\ntrait T { fn a(); }",
    );
    let text: Vec<String> = p.errors();
    assert_eq!(
        text,
        [
            "app.hxl: `close` is defined more than once in this scope (close)",
            "app.hxl: a function has a body, unless it is in a trait or an `extern` block, or the compiler supplies it (h)",
        ]
    );
    assert_eq!(
        p.names("app::f"),
        [
            "Window -> app::Window",
            "close -> app::<impl>::close",
            "w -> w#0",
            "count -> app::<impl>::count"
        ]
    );
}

/// Nesting is limited only by memory (spec 1.2).
#[test]
fn deep_nesting() {
    let depth = 20_000;
    let nested = format!("{}x{}", "(1 + { ".repeat(depth), " })".repeat(depth));
    file(&format!("fn f(x: u8) {{ {nested}; }}")).check(&[]);
    let path = format!("super{}", "::super".repeat(depth));
    file(&format!("fn f() {{ {path}; }}"))
        .check(&["app.hxl: the root module has no parent for `super` to name (super)"]);
}
