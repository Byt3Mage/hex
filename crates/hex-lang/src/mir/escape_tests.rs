//! Tests of escape analysis: where named locals live.

use super::{
    body::LocalKind,
    escape::placement,
    instance::{Instance, Item},
};
use crate::sema::test_support::{app, item};

/// The home of each named local of the function `name` in `src`, as
/// `name: home`.
fn homes(src: &str, name: &str) -> Vec<String> {
    let (mut db, package) = app(src);
    assert!(db.diagnostics(package).is_empty(), "{src}");
    let def = item(&mut db, package, name);
    let id = db.instances.intern(Instance {
        item: Item::Def(def),
        args: crate::sema::ty::List::EMPTY,
    });
    let body = db.mir_body(id);
    let resolution = db.resolve_def(def);
    let homes = placement(&mut db, &body);
    body.locals
        .iter()
        .zip(homes)
        .filter_map(|(decl, home)| match decl.kind {
            LocalKind::User(local) | LocalKind::Arg(Some(local)) => {
                let name = db.name(resolution.locals[local.index()].name.name).to_string();
                Some(format!("{name}: {home:?}"))
            }
            _ => None,
        })
        .collect()
}

#[test]
fn unborrowed_locals_live_in_registers() {
    assert_eq!(homes("fn f(): int { let x = 1; x + 1 }", "f"), ["x: Register"]);
}

#[test]
fn borrows_that_stay_inside_use_the_shadow_stack() {
    assert_eq!(
        homes("fn f(): int { let x = 1; let r = &x; *r }", "f"),
        ["x: Stack", "r: Register"]
    );
    // Neither `len` nor `pass` keeps the reference it is given.
    assert_eq!(
        homes("fn f(): int { let v: List(int) = List::new(); v.len() }", "f"),
        ["v: Stack"]
    );
    assert_eq!(
        homes("fn pass(r: &int): int { *r } fn f(): int { let x = 1; pass(&x) }", "f"),
        ["x: Stack"]
    );
}

#[test]
fn borrows_that_outlive_the_call_use_the_heap() {
    assert_eq!(homes("fn f(): &int { let x = 1; &x }", "f"), ["x: Heap"]);
    assert_eq!(
        homes("fn keep(r: &int): &int { r } fn f(): &int { let x = 1; keep(&x) }", "f"),
        ["x: Heap"]
    );
    assert_eq!(
        homes("fn f(v: &mut List(&int)) { let x = 1; v.push(&x); }", "f"),
        ["v: Register", "x: Heap"]
    );
    // A reference stored in a local that escapes escapes with it.
    assert_eq!(
        homes(
            "struct H { r: &int } fn f(): &H { let x = 1; let h = H { r: &x }; @alloc(h) }",
            "f"
        ),
        ["x: Heap", "h: Register"]
    );
}
