use std::rc::Rc;

use super::*;
use crate::{db::Db, source::MemoryFileSystem, syntax::ast::ItemKind};

fn db_with(files: &[(&str, &str)]) -> Db {
    let mut fs = MemoryFileSystem::new();
    for (path, text) in files {
        fs.insert(*path, *text);
    }
    Db::new(Box::new(fs))
}

/// A database with one package, `app`, rooted at `app/main.hxl`.
fn app(files: &[(&str, &str)]) -> (Db, PackageId) {
    let mut db = db_with(files);
    let package = db.add_package("app", "app/main.hxl");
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
        .map(|(&expr, &res)| {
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
    let (mut db, app) = app(&[("app/main.hxl", "fn f(x: int): int { let y = x + 1; let x = y; x }")]);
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
        "app/main.hxl",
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
            "app/main.hxl",
            "mod physics;\n\
             mod util { pub fn helper(): int { 1 } fn hidden() {} pub mod deep; }\n\
             use physics::step;\n\
             use util::{helper as h, deep::{probe}};\n\
             fn main() { step(); h(); physics::step(); util::helper(); probe(); }",
        ),
        ("app/physics.hxl", "pub fn step() { collide::check(); }\nmod collide;"),
        ("app/physics/collide.hxl", "pub fn check() { util::helper(); }"),
        ("app/util/deep.hxl", "pub fn probe() { util::hidden(); }"),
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
            "probe -> fn app::util::deep::probe",
        ]
    );
    let step = find(&mut db, app, &["physics", "step"]);
    assert_eq!(
        names(&mut db, step),
        vec![
            "collide::check -> fn app::physics::collide::check",
            "collide -> module app::physics::collide"
        ]
    );
    let probe = find(&mut db, app, &["util", "deep", "probe"]);
    assert_eq!(
        names(&mut db, probe),
        vec!["util::hidden -> fn app::util::hidden", "util -> module app::util"]
    );
    let items = db.package_items(app);
    assert_eq!(items.files.len(), 4);
}

#[test]
fn bare_names_do_not_fall_back_to_the_root() {
    let (mut db, app) = app(&[("app/main.hxl", "fn helper() {} mod inner { fn f() { helper(); } }")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app/main.hxl: cannot find `helper` in this scope `helper`"]
    );
}

#[test]
fn private_items() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
        "mod util { fn hidden() {} pub fn shown() {} mod child { fn f() { util::hidden(); } } }\n\
         use util::hidden;\n\
         fn main() { util::hidden(); util::shown(); }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: `hidden` is private `hidden`",
            "app/main.hxl: `hidden` is private `hidden`"
        ]
    );
}

#[test]
fn imports_wait_for_other_imports() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
        "use a::x;\nmod a { pub use b::y as x; }\nmod b { pub fn y() {} }\nfn main() { x(); a::x(); }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty(), "{:?}", diagnostics(&mut db, app));
    let main = find(&mut db, app, &["main"]);
    assert_eq!(
        names(&mut db, main),
        vec!["x -> fn app::b::y", "a::x -> fn app::b::y", "a -> module app::a"]
    );
}

#[test]
fn import_errors() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
        "use x as y;\nuse y as x;\nuse nowhere::thing;\nuse f::g;\nuse m::missing;\nmod m {}\nfn f() {}",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: unresolved import `x` `x`",
            "app/main.hxl: unresolved import `y` `y`",
            "app/main.hxl: unresolved import `nowhere` `nowhere`",
            "app/main.hxl: `f` is not a module `f`",
            "app/main.hxl: cannot find `missing` in module `m` `missing`",
        ]
    );
}

#[test]
fn duplicates() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
        "fn a() {}\nstruct a {}\nmod m { pub fn b() {} }\nuse m::b;\nfn b() {}\nfn f() { fn g() {} fn g() {} }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: `a` is defined more than once in this scope `a`",
            "app/main.hxl: `b` is defined more than once in this scope `b`",
            "app/main.hxl: `g` is defined more than once in this scope `g`",
        ]
    );
}

#[test]
fn other_packages() {
    let mut db = db_with(&[
        (
            "engine/lib.hxl",
            "pub mod math { pub struct Vec2 { x: f32 } struct Hidden {} }\npub fn tick() {}\nfn internal() {}\nuse math::Vec2 as V;",
        ),
        (
            "app/main.hxl",
            "use engine::math::Vec2;\nuse engine::V;\nuse engine::math::Nope;\n\
             fn f() { engine::tick(); engine::internal(); engine::math::Hidden; Vec2; }",
        ),
    ]);
    let engine = db.add_package("engine", "engine/lib.hxl");
    let app = db.add_package("app", "app/main.hxl");
    assert!(diagnostics(&mut db, engine).is_empty());
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: cannot find `V` in module `engine` `V`",
            "app/main.hxl: cannot find `Nope` in module `math` `Nope`",
            "app/main.hxl: `internal` is private `internal`",
            "app/main.hxl: `Hidden` is private `Hidden`",
        ]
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
        ]
    );
}

#[test]
fn generics_and_self() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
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
    let (mut db, app) = app(&[(
        "app/main.hxl",
        "fn zeros(comptime N: int, xs: [f32; N]): [f32; N] { xs }",
    )]);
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
        "app/main.hxl",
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
            "app/main.hxl: `a` is bound more than once in the same pattern `a`",
            "app/main.hxl: `z` is not bound in every alternative of this pattern `z`",
            "app/main.hxl: cannot find `n` in this scope `n`",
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

#[test]
fn closures_capture_outer_locals() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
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
        "app/main.hxl",
        "fn f() { outer: loop { loop { break :outer; continue; } } break; continue :nope; let c = || { break; }; }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: `break` outside of a loop `break`",
            "app/main.hxl: use of undeclared label `nope` `nope`",
            "app/main.hxl: `break` outside of a loop `break`",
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
        "app/main.hxl",
        "fn f() { g(); fn g() { h(); f(); } fn h() {} let x = 1; fn k() { x; } { fn inner() { h(); } inner(); } }",
    )]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec!["app/main.hxl: cannot find `x` in this scope `x`"]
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
    let (mut db, app) = app(&[("app/main.hxl", "fn f() { use a::b; mod m {} Self; }")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: `use` is only allowed at module level `use a::b;`",
            "app/main.hxl: `mod` is only allowed at module level `mod m {}`",
            "app/main.hxl: `Self` is only available inside a type, trait or impl `Self`",
        ]
    );
}

#[test]
fn missing_files() {
    let (mut db, app) = app(&[("app/main.hxl", "mod gone;\nfn f() { gone::x(); }")]);
    assert_eq!(
        diagnostics(&mut db, app),
        vec![
            "app/main.hxl: file for module `gone` not found at `app/gone.hxl` `gone`",
            "app/main.hxl: cannot find `x` in module `gone` `x`",
        ]
    );
    let mut db = db_with(&[]);
    let lost = db.add_package("lost", "lost/main.hxl");
    assert_eq!(
        diagnostics(&mut db, lost),
        vec!["root file of package `lost` not found at `lost/main.hxl`"]
    );
}

#[test]
fn struct_literal_names_may_be_void_variants() {
    let (mut db, app) = app(&[(
        "app/main.hxl",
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
        "app/main.hxl",
        "enum Color { Red }\nstruct V {}\nfn f() { Color::Red; V::new(); Vec::new(); }",
    )]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec![
            "Color -> enum app::color",
            "V -> struct app::v",
            "Vec -> struct core::vec"
        ]
    );
}

#[test]
fn shadowing_the_prelude() {
    let (mut db, app) = app(&[("app/main.hxl", "struct Vec {}\nfn f(int: bool) { Vec; int; }")]);
    assert!(diagnostics(&mut db, app).is_empty());
    let f = find(&mut db, app, &["f"]);
    assert_eq!(
        names(&mut db, f),
        vec!["bool -> builtin bool", "Vec -> struct app::vec", "int -> local int#0"]
    );
}

#[test]
fn parse_errors_are_reported_per_file() {
    let (mut db, app) = app(&[("app/main.hxl", "mod b;\nfn f( {}"), ("app/b.hxl", "const X = ;")]);
    let diagnostics = diagnostics(&mut db, app);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics[0].starts_with("app/main.hxl: expected"));
    assert!(diagnostics[1].starts_with("app/b.hxl: expected expression"));
}

#[test]
fn queries_are_memoized() {
    let (mut db, app) = app(&[("app/main.hxl", "fn f() {}")]);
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
        "app/main.hxl",
        "#[host] fn draw(x: f32);\n\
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
