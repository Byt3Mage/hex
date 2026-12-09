use std::rc::Rc;

use super::*;
use crate::{db::Db, source::MemoryFileSystem, syntax::ast::ItemKind};

fn db_with(files: &[(&str, &str)]) -> Db {
    let mut fs = MemoryFileSystem::new();
    for (path, text) in files {
        fs.insert(*path, *text);
    }
    Db::new(Box::new(fs)).expect("core declares what the compiler names")
}

/// A database with one package, `app`, rooted at `app.hxl`.
fn app(files: &[(&str, &str)]) -> (Db, PackageId) {
    let mut db = db_with(files);
    let package = db.add_file("app", "app.hxl");
    (db, package)
}

fn path_of(db: &Db, def: DefId) -> String {
    let mut parts = Vec::new();
    let mut current = Some(def);
    while let Some(id) = current {
        let data = db.def(id);
        parts.push(match data.name {
            Some(name) => db.name(name).to_string(),
            None => "<impl>".to_string(),
        });
        current = data.parent;
    }
    parts.reverse();
    parts.join("::")
}

fn describe(db: &Db, resolution: &DefResolution, res: Res) -> String {
    match res {
        Res::Local(local) => {
            format!(
                "local {}#{}",
                db.name(resolution.locals[local.index()].name.name),
                local.index()
            )
        }
        Res::Def(def) => format!("{:?} {}", db.def(def).kind, path_of(db, def)).to_lowercase(),
        Res::Generic { owner, index } => format!("generic {}#{index}", path_of(db, owner)),
        Res::SelfType(owner) => format!("Self of {}", path_of(db, owner)),
        Res::Builtin(builtin) => format!("builtin {}", builtin.name()),
    }
}

/// Finds a definition by its path from the package root, such as
/// `["physics", "step"]`. Impls are reached with `"<impl>"`.
fn find(db: &mut Db, package: PackageId, path: &[&str]) -> DefId {
    let items = db.package_items(package);
    let root = items.root;
    let prefix = path_of(db, root);
    let wanted = std::iter::once(prefix.as_str())
        .chain(path.iter().copied())
        .collect::<Vec<_>>()
        .join("::");
    *items
        .defs
        .iter()
        .find(|&&def| path_of(db, def) == wanted)
        .unwrap_or_else(|| panic!("no definition {wanted}"))
}

/// Renders every resolved name of a definition as `text -> meaning`, in
/// source order.
fn names(db: &mut Db, def: DefId) -> Vec<String> {
    let resolution = db.resolve_def(def);
    let file = db.def(def).file;
    let ast = db.file_ast(file);
    let text = db.sources.get(file).text.clone();
    let mut entries: Vec<(u32, u32, String)> = resolution
        .names
        .iter()
        .map(|(expr, &res)| {
            let span = ast.ast[expr].span;
            (
                span.start,
                span.end,
                format!("{} -> {}", &text[span.range()], describe(db, &resolution, res)),
            )
        })
        .collect();
    entries.sort_by_key(|&(start, end, _)| (start, std::cmp::Reverse(end)));
    entries.into_iter().map(|(_, _, line)| line).collect()
}

/// The lexing, parsing and resolution diagnostics of a package; type errors
/// are left to the sema tests. Paths are shown with `/` on every platform,
/// because module files are found by joining paths, which uses `\` on
/// Windows.
fn diagnostics(db: &mut Db, package: PackageId) -> Vec<String> {
    db.diagnostics(package)
        .into_iter()
        .filter(|diagnostic| !matches!(diagnostic.kind, crate::diagnostics::DiagnosticKind::Sema(_)))
        .map(|diagnostic| match diagnostic.file {
            Some(file) => {
                let source = db.sources.get(file);
                format!(
                    "{}: {} `{}`",
                    source.path.display(),
                    diagnostic.kind,
                    &source.text[diagnostic.span.range()]
                )
            }
            None => diagnostic.kind.to_string(),
        })
        .map(|line| line.replace('\\', "/"))
        .collect()
}

#[test]
fn locals_shadowing_and_prelude() {
    let (mut db, app) = app(&[("app.hxl", "fn f(x: int): int { let y = x + 1; let x = y; x }")]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec![
            "int -> builtin int",
            "int -> builtin int",
            "x -> local x#0",
            "y -> local y#1",
            "x -> local x#2"
        ]
    );
}

#[test]
fn items_are_visible_in_any_order() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "fn a() { b(); S { x: 1 }; } fn b() { a(); } struct S { x: int }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty());
    let a = find(&mut db, app, &["a"]);
    assert_eq!(names(&mut db, a), vec!["b -> fn app::b", "S -> struct app::s"]);
}

#[test]
fn modules_files_and_imports() {
    let (mut db, app) = app(&[
        (
            "app.hxl",
            "mod util { pub fn helper(): int { 1 } fn hidden() {} }\n\
             use physics::step;\n\
             use util::helper as h;\n\
             use package::tools::deep::probe;\n\
             fn main() { step(); h(); physics::step(); util::helper(); probe(); }",
        ),
        ("app/physics.hxl", "pub fn step() { collide::check(); }"),
        (
            "app/physics/collide.hxl",
            "pub fn check() { super::super::util::helper(); package::util::helper(); }",
        ),
        ("app/tools/deep.hxl", "pub fn probe() { super::super::util::helper(); }"),
        ("app/notes.txt", "not a module"),
    ]);
    assert!(diagnostics(&mut db, app).is_empty(), "{:?}", diagnostics(&mut db, app));
    let main = find(&mut db, app, &["main"]);
    assert_eq!(
        names(&mut db, main),
        vec![
            "step -> fn app::physics::step",
            "h -> fn app::util::helper",
            "physics::step -> fn app::physics::step",
            "physics -> module app::physics",
            "util::helper -> fn app::util::helper",
            "util -> module app::util",
            "probe -> fn app::tools::deep::probe",
        ]
    );
    let check = find(&mut db, app, &["physics", "collide", "check"]);
    assert_eq!(
        names(&mut db, check),
        vec![
            "super::super::util::helper -> fn app::util::helper",
            "super::super::util -> module app::util",
            "super::super -> module app",
            "super -> module app::physics",
            "package::util::helper -> fn app::util::helper",
            "package::util -> module app::util",
            "package -> module app",
        ]
    );
    // `tools` has no file of its own: it is a directory holding `deep`.
    let tools = find(&mut db, app, &["tools"]);
    assert_eq!(db.def(tools).kind, DefKind::Module);
    let items = db.package_items(app);
    assert_eq!(items.files.len(), 4);
}

#[test]
fn bare_names_do_not_fall_back_to_the_root() {
    let (mut db, app) = app(&[("app.hxl", "fn helper() {} mod inner { fn f() { helper(); } }")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app.hxl: cannot find `helper` in this scope `helper`"]
    );
}

#[test]
fn private_items() {
    let (mut db, app) = app(&[
        (
            "app.hxl",
            "mod util { fn hidden() {} pub fn shown() {} mod child { fn f() { super::hidden(); } } }\n\
             use util::hidden;\n\
             fn main() { util::hidden(); util::shown(); }",
        ),
        // A file module is `pub(package)`, its own items private to it.
        (
            "app/a.hxl",
            "fn secret() {}\npub(super) fn near() {}\npub(package) fn wide() {}\nmod b { fn g() { super::secret(); } }",
        ),
        (
            "app/c.hxl",
            "fn h() { package::a::wide(); package::a::near(); package::a::secret(); }",
        ),
    ]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `hidden` is private `hidden`",
            "app.hxl: `hidden` is private `hidden`",
            "app/c.hxl: `secret` is private `secret`",
        ]
    );
}

#[test]
fn imports_wait_for_other_imports() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "use a::x;\nmod a { pub use super::b::y as x; }\nmod b { pub fn y() {} }\nfn main() { x(); a::x(); }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty(), "{:?}", diagnostics(&mut db, app));
    let main = find(&mut db, app, &["main"]);
    assert_eq!(
        names(&mut db, main),
        vec!["x -> fn app::b::y", "a::x -> fn app::b::y", "a -> module app::a"]
    );
}

#[test]
fn path_roots() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "use super::x;\nuse package::m::package;\nmod m { pub(super) fn f() {} }\n\
         pub(super) fn g() {}\nfn h() { package; super::m::f(); m::super::f(); }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: the root module has no parent for `super` to name `super`",
            "app.hxl: `package` only starts a path `package`",
            "app.hxl: `pub(super)` in the root module: it has no parent `g`",
            "app.hxl: `package` must be followed by `::` and a name `package`",
            "app.hxl: the root module has no parent for `super` to name `super`",
            "app.hxl: `super` only starts a path `super`",
        ]
    );
}

#[test]
fn import_errors() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "use x as y;\nuse y as x;\nuse nowhere::thing;\nuse f::g;\nuse m::missing;\nmod m {}\nfn f() {}",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: unresolved import `x` `x`",
            "app.hxl: unresolved import `y` `y`",
            "app.hxl: unresolved import `nowhere` `nowhere`",
            "app.hxl: `f` is not a module `f`",
            "app.hxl: cannot find `missing` in module `m` `missing`",
        ]
    );
}

#[test]
fn duplicates() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "fn a() {}\nstruct a {}\nmod m { pub fn b() {} }\nuse m::b;\nfn b() {}\nfn f() { fn g() {} fn g() {} }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `a` is defined more than once in this scope `a`",
            "app.hxl: `b` is defined more than once in this scope `b`",
            "app.hxl: `g` is defined more than once in this scope `g`",
        ]
    );
}

#[test]
fn other_packages() {
    let mut db = db_with(&[
        (
            "engine.hxl",
            "pub mod math { pub struct Vec2 { x: f32 } struct Hidden {} }\npub fn tick() {}\nfn internal() {}\n\
             use math::Vec2 as V;\npub use package::physics;\npub use package::audio::play;",
        ),
        ("engine/physics.hxl", "pub fn step() {}"),
        ("engine/audio.hxl", "pub fn play() {}"),
        ("engine/net.hxl", "pub fn send() {}"),
        (
            "app.hxl",
            "use engine::math::Vec2;\nuse engine::V;\nuse engine::math::Nope;\nuse engine::net::send;\n\
             fn f() { engine::tick(); engine::internal(); engine::math::Hidden; Vec2; engine::physics::step(); engine::play(); }",
        ),
        ("lonely.hxl", "fn f() { engine::tick(); }"),
    ]);
    let engine = db.add_file("engine", "engine.hxl");
    let app = db.add_file("app", "app.hxl");
    let lonely = db.add_file("lonely", "lonely.hxl");
    db.add_dependency(app, engine).expect("no cycle");
    assert_eq!(db.add_dependency(engine, app), Err(crate::db::DependencyError::Cycle));
    assert!(
        diagnostics(&mut db, engine).is_empty(),
        "{:?}",
        diagnostics(&mut db, engine)
    );
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `V` is private `V`",
            "app.hxl: cannot find `Nope` in module `math` `Nope`",
            "app.hxl: `net` is private `net`",
            "app.hxl: `internal` is private `internal`",
            "app.hxl: `Hidden` is private `Hidden`",
        ]
    );
    // A package names only its dependencies.
    assert_eq!(
        diagnostics(&mut db, lonely),
        vec!["lonely.hxl: cannot find `engine` in this scope `engine`"]
    );
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec![
            "engine::tick -> fn engine::tick",
            "engine -> module engine",
            "engine -> module engine",
            "engine::math -> module engine::math",
            "engine -> module engine",
            "Vec2 -> struct engine::math::vec2",
            "engine::physics::step -> fn engine::physics::step",
            "engine::physics -> module engine::physics",
            "engine -> module engine",
            "engine::play -> fn engine::audio::play",
            "engine -> module engine",
        ]
    );
}

#[test]
fn dependency_names_are_taken() {
    let mut db = db_with(&[
        ("math.hxl", "pub fn sqrt() {}"),
        (
            "app.hxl",
            "fn math() {}\nmod m { use package::math as x; struct core {} }",
        ),
    ]);
    let math = db.add_file("math", "math.hxl");
    let app = db.add_file("app", "app.hxl");
    db.add_dependency(app, math).expect("no cycle");
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `math` is the name of a dependency, so nothing else in this package may have it `math`",
            "app.hxl: `core` is the name of a dependency, so nothing else in this package may have it `core`",
        ]
    );
}

#[test]
fn generics_and_self() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "trait Show(X: type) { fn show(a: &Self): X; }\n\
         struct Grid(T: type, N: int) { cells: [T; N], next: ?*Self }\n\
         impl<T> Show(T) for Grid(T, 3) { fn show(g: &Self): T { g.cells[0] } }\n\
         fn pick<A, B: type(Show(A))>(b: B): A { b.show() }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty(), "{:?}", diagnostics(&mut db, app));
    let grid = find(&mut db, app, &["Grid"]);
    assert_eq!(
        names(&mut db, grid),
        vec![
            "int -> builtin int",
            "T -> generic app::Grid#0",
            "N -> generic app::Grid#1",
            "Self -> Self of app::Grid"
        ]
    );
    let show = find(&mut db, app, &["<impl>", "show"]);
    assert_eq!(
        names(&mut db, show),
        vec![
            "Self -> Self of app::<impl>",
            "T -> generic app::<impl>#0",
            "g -> local g#0"
        ]
    );
    let trait_show = find(&mut db, app, &["Show", "show"]);
    assert_eq!(
        names(&mut db, trait_show),
        vec!["Self -> Self of app::Show", "X -> generic app::Show#0"]
    );
    let pick = find(&mut db, app, &["pick"]);
    assert_eq!(
        names(&mut db, pick),
        vec![
            "Show -> trait app::show",
            "A -> generic app::pick#0",
            "B -> generic app::pick#1",
            "A -> generic app::pick#0",
            "b -> local b#0",
        ]
    );
    let impl_def = find(&mut db, app, &["<impl>"]);
    assert_eq!(
        names(&mut db, impl_def),
        vec![
            "Show -> trait app::show",
            "T -> generic app::<impl>#0",
            "Grid -> struct app::grid",
            "T -> generic app::<impl>#0"
        ]
    );
}

#[test]
fn dependent_parameters() {
    let (mut db, app) = app(&[("app.hxl", "fn zeros(comptime N: int, xs: [f32; N]): [f32; N] { xs }")]);
    assert!(diagnostics(&mut db, app).is_empty());
    let zeros = find(&mut db, app, &["zeros"]);
    assert_eq!(
        names(&mut db, zeros),
        vec![
            "int -> builtin int",
            "f32 -> builtin f32",
            "N -> generic app::zeros#0",
            "f32 -> builtin f32",
            "N -> generic app::zeros#0",
            "xs -> local xs#0",
        ]
    );
}

#[test]
fn patterns() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "const LIMIT: int = 3;\n\
         fn f(v: int) {\n\
             match v { LIMIT => 0, x => x, var y => y };\n\
             let .{ a, a } = v;\n\
             match v { 1 | z => 0, w | w => w };\n\
             if let n! = v { n } else { n };\n\
         }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `a` is bound more than once in the same pattern or parameter list `a`",
            "app.hxl: `z` is not bound in every alternative of this pattern `z`",
            "app.hxl: cannot find `n` in this scope `n`",
        ]
    );
    let f = find(&mut db, app, &["f"]);
    let resolution = db.resolve_def(f);
    let consts = resolution
        .pats
        .values()
        .filter(|res| matches!(res, PatRes::Const(_)))
        .count();
    assert_eq!(consts, 1);
    let lines = names(&mut db, f);
    assert!(lines.contains(&"x -> local x#1".to_string()), "{lines:?}");
    assert!(lines.contains(&"y -> local y#2".to_string()), "{lines:?}");
    let w_locals: Vec<_> = resolution
        .locals
        .iter()
        .filter(|l| db.name(l.name.name) == "w")
        .collect();
    assert_eq!(w_locals.len(), 1);
}

// rule: 4.0.1, 4.4.2, 4.4.4
#[test]
fn one_namespace_per_scope() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "struct S { a: int }\n\
         impl S { fn f(s: &Self) {} const C: int = 1; fn f(s: &Self) {} fn C() {} }\n\
         trait T { fn g(s: &Self); fn g(s: &Self); }\n\
         fn h(a: int, .{ b, a }: S, b: int) {}\n\
         fn k(comptime n: int, n: int) {}\n\
         fn m() { let f = |x: int, x: int| x; fn core() {} }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `f` is defined more than once in this scope `f`",
            "app.hxl: `C` is defined more than once in this scope `C`",
            "app.hxl: `g` is defined more than once in this scope `g`",
            "app.hxl: `a` is bound more than once in the same pattern or parameter list `a`",
            "app.hxl: `b` is bound more than once in the same pattern or parameter list `b`",
            "app.hxl: `n` is bound more than once in the same pattern or parameter list `n`",
            "app.hxl: `x` is bound more than once in the same pattern or parameter list `x`",
            "app.hxl: `core` is the name of a dependency, so nothing else in this package may have it `core`",
        ]
    );
}

#[test]
fn closures_capture_outer_locals() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "fn f() { let a = 1; let b = 2; let g = |x| a + x + { let c = 3; c } + a; let h = || || b; }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    let resolution = db.resolve_def(f);
    let file = db.def(f).file;
    let ast = db.file_ast(file);
    let text = db.sources.get(file).text.clone();
    let mut captures: Vec<(u32, String)> = resolution
        .captures
        .iter()
        .map(|(&closure, locals)| {
            let names: Vec<&str> = locals
                .iter()
                .map(|l| db.name(resolution.locals[l.index()].name.name))
                .collect();
            let span = ast.ast[closure].span;
            (span.start, format!("{} => [{}]", &text[span.range()], names.join(", ")))
        })
        .collect();
    captures.sort();
    let captures: Vec<String> = captures.into_iter().map(|(_, s)| s).collect();
    assert_eq!(
        captures,
        vec![
            "|x| a + x + { let c = 3; c } + a => [a]",
            "|| || b => [b]",
            "|| b => [b]"
        ]
    );
}

#[test]
fn labels() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "fn f() { outer: loop { loop { break :outer; continue; } } break; continue :nope; let c = || { break; }; }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `break` outside of a loop `break`",
            "app.hxl: use of undeclared label `nope` `nope`",
            "app.hxl: `break` outside of a loop `break`",
        ]
    );
    let f = find(&mut db, app, &["f"]);
    let resolution = db.resolve_def(f);
    let file = db.def(f).file;
    let ast = db.file_ast(file);
    let text = db.sources.get(file).text.clone();
    let mut targets: Vec<(u32, String)> = resolution
        .labels
        .iter()
        .map(|(&jump, &target)| {
            let jump_span = ast.ast[jump].span;
            let target_span = ast.ast[target].span;
            (
                jump_span.start,
                format!("{} -> {}", &text[jump_span.range()], &text[target_span.range()][..10]),
            )
        })
        .collect();
    targets.sort();
    let targets: Vec<String> = targets.into_iter().map(|(_, s)| s).collect();
    assert_eq!(targets, vec!["break :outer -> outer: loo", "continue -> loop { bre"]);
}

#[test]
fn block_items() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "fn f() { g(); fn g() { h(); f(); } fn h() {} let x = 1; fn k() { x; } { fn inner() { h(); } inner(); } }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app.hxl: cannot find `x` in this scope `x`"]
    );
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec!["g -> fn app::f::g", "inner -> fn app::f::inner"]
    );
    let g = find(&mut db, app, &["f", "g"]);
    assert_eq!(names(&mut db, g), vec!["h -> fn app::f::h", "f -> fn app::f"]);
    let inner = find(&mut db, app, &["f", "inner"]);
    assert_eq!(names(&mut db, inner), vec!["h -> fn app::f::h"]);
}

#[test]
fn module_level_only_and_self_outside() {
    let (mut db, app) = app(&[("app.hxl", "fn f() { use a::b; mod m {} Self; }")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app.hxl: `use` is only allowed at module level `use a::b;`",
            "app.hxl: `mod` is only allowed at module level `mod m {}`",
            "app.hxl: `Self` is only available inside a type, trait or impl `Self`",
        ]
    );
}

#[test]
fn module_files_and_names() {
    // Files beside the root file are other packages, not modules.
    let (mut db, files) = app(&[
        ("app.hxl", "fn f() { gone::x(); }"),
        ("gone.hxl", "pub fn x() {}"),
        ("app/bad-name.hxl", ""),
        ("app/fn.hxl", ""),
    ]);
    assert_eq!(
        diagnostics(&mut db, files),
        vec![
            "app.hxl: cannot find `gone` in this scope `gone`",
            "app/bad-name.hxl: `bad-name` cannot name a module: a module file or directory is named with an identifier that is not a keyword ``",
            "app/fn.hxl: `fn` cannot name a module: a module file or directory is named with an identifier that is not a keyword ``",
        ]
    );
    let mut db = db_with(&[]);
    let lost = db.add_file("lost", "lost.hxl");
    assert_eq!(
        diagnostics(&mut db, lost),
        vec!["root file of package `lost` not found at `lost.hxl`"]
    );
    // A file module and an inline module of one name are a duplicate.
    let (mut db, app) = app(&[("app.hxl", "mod twin {}"), ("app/twin.hxl", "")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app/twin.hxl: `twin` is defined more than once in this scope ``"]
    );
    // A module file that cannot be read is reported, not left out.
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", "");
    fs.insert("app/fine.hxl", "");
    let mut db = Db::new(Box::new(Unreadable(fs))).expect("core declares what the compiler names");
    let app = db.add_file("app", "app.hxl");
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app.hxl: the module file `app/broken.hxl` cannot be read as UTF-8 text ``"]
    );
}

/// The files of a `MemoryFileSystem`, and `app/broken.hxl`, which is
/// listed but cannot be read.
struct Unreadable(MemoryFileSystem);

impl crate::source::FileSystem for Unreadable {
    fn read(&self, path: &std::path::Path) -> Option<String> {
        self.0.read(path)
    }

    fn entries(&self, dir: &std::path::Path) -> Vec<crate::source::DirEntry> {
        let mut entries = self.0.entries(dir);
        if dir == std::path::Path::new("app") {
            entries.push(crate::source::DirEntry { name: "broken.hxl".to_string(), is_dir: false });
            entries.sort();
        }
        entries
    }
}

#[test]
fn struct_literal_names_may_be_void_variants() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "union State { running: int, idle }\nfn f(running: int): State { let a: State = .{ idle }; .{ running } }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec![
            "int -> builtin int",
            "State -> union app::state",
            "State -> union app::state",
            "running -> local running#0"
        ]
    );
}

#[test]
fn paths_through_types_are_left_to_sema() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "enum Color { Red }\nstruct V {}\nfn f() { Color::Red; V::new(); List::new(); }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec![
            "Color -> enum app::color",
            "V -> struct app::v",
            "List -> struct core::list::list"
        ]
    );
}

#[test]
fn shadowing_the_prelude() {
    let (mut db, app) = app(&[("app.hxl", "struct vec {}\nfn f(int: bool) { vec; int; }")]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec!["bool -> builtin bool", "vec -> struct app::vec", "int -> local int#0"]
    );
}

#[test]
fn parse_errors_are_reported_per_file() {
    let (mut db, app) = app(&[("app.hxl", "fn f( {}"), ("app/b.hxl", "const X = ;")]);
    let diagnostics = diagnostics(&mut db, app);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics[0].starts_with("app.hxl: expected"));
    assert!(diagnostics[1].starts_with("app/b.hxl: expected expression"));
}

#[test]
fn queries_are_memoized() {
    let (mut db, app) = app(&[("app.hxl", "fn f() {}")]);
    let first = db.package_items(app);
    let second = db.package_items(app);
    assert!(Rc::ptr_eq(&first, &second));
    let f = find(&mut db, app, &["f"]);
    assert!(Rc::ptr_eq(&db.resolve_def(f), &db.resolve_def(f)));
    assert!(Rc::ptr_eq(&db.def_map(app), &db.def_map(app)));
    let defs_before = db.defs.len();
    db.diagnostics(app);
    assert_eq!(db.defs.len(), defs_before);
}

#[test]
fn every_item_kind_resolves() {
    let (mut db, app) = app(&[(
        "app.hxl",
        "#[syscall] fn draw(x: f32);\n\
         const COUNTER: int = 3;\n\
         enum(u8) Key { Up = 1, Down = Key::Up as u8 + 1 }\n\
         #[linear] struct File { fd: int }\n\
         fn close(f: File): ?File { null }\n\
         fn main() {\n\
             let e = @alloc(File { fd: 1 });\n\
             let c = close(e) catch |err| err;\n\
             for i in 0..COUNTER { draw(i as f32); }\n\
             while var item! = pop() { item; }\n\
             unsafe { let p: *raw u8 = addr(); }\n\
             comptime if File is type(Copy) { 1 } else { 2 };\n\
         }\n\
         fn pop(): ?int { null }\n\
         fn addr(): *raw u8 { addr() }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty(), "{:?}", diagnostics(&mut db, app));
    let main = find(&mut db, app, &["main"]);
    let lines = names(&mut db, main);
    assert!(lines.contains(&"err -> local err#1".to_string()), "{lines:?}");
    assert!(
        lines.contains(&"COUNTER -> const app::counter".to_string()),
        "{lines:?}"
    );
    assert!(lines.contains(&"item -> local item#4".to_string()), "{lines:?}");
    let key = find(&mut db, app, &["Key"]);
    assert_eq!(
        names(&mut db, key),
        vec!["u8 -> builtin u8", "Key -> enum app::key", "u8 -> builtin u8"]
    );
    let draw = find(&mut db, app, &["draw"]);
    assert_eq!(names(&mut db, draw), vec!["f32 -> builtin f32"]);
    assert!(matches!(
        db.file_ast(db.def(draw).file).ast[db.def(draw).item.unwrap()].kind,
        ItemKind::Fn(_)
    ));
}

#[test]
fn core_package_is_clean() {
    let mut db = db_with(&[]);
    let core = db.core_package();
    assert_eq!(diagnostics(&mut db, core), Vec::<String>::new());
}
