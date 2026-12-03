//! Tests for trait solving, the `Copy` rule, associated types, and the
//! checks on impls. Types under test are written as the parameters of a
//! function `probe`, so they come from real source.

use super::{
    display, items,
    traits::{self, Answer, Source},
    ty::{Arg, Prim, TraitRef, TyId, TyKind},
};
use crate::{
    db::Db,
    diagnostics::DiagnosticKind,
    resolve::{DefId, DefKind, PackageId},
    source::MemoryFileSystem,
};

/// A database with one package, `app`, whose root file is `src`.
fn app(src: &str) -> (Db, PackageId) {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app/main.tks", src);
    let mut db = Db::new(Box::new(fs));
    let app = db.add_package("app", "app/main.tks");
    (db, app)
}

/// The item `name` at the root of `package`.
fn item(db: &mut Db, package: PackageId, name: &str) -> DefId {
    let items = db.package_items(package);
    let symbol = db.interner.intern(name);
    items.modules[&items.root].items[&symbol]
}

/// The parameter types of `fn probe` in `src`, with the database.
fn probe(src: &str) -> (Db, PackageId, Vec<TyId>) {
    let (mut db, app) = app(src);
    let probe = item(&mut db, app, "probe");
    let params = db.fn_sig(probe).params.clone();
    (db, app, params)
}

/// A core trait by name, public or private.
fn core_trait(db: &mut Db, name: &str) -> DefId {
    let core = db.core_package();
    item(db, core, name)
}

/// The associated type `name` of the trait `trait_def`.
fn assoc(db: &mut Db, trait_def: DefId, name: &str) -> DefId {
    let name = db.interner.intern(name);
    items::child_named(db, trait_def, name, DefKind::Const).expect("the trait declares it")
}

/// Whether each type implements the core trait `name`: `Some(true)`,
/// `Some(false)`, or `None` when unknown.
fn implements(db: &mut Db, name: &str, types: &[TyId]) -> Vec<Option<bool>> {
    let trait_def = core_trait(db, name);
    types
        .iter()
        .map(|&ty| match traits::solve(db, trait_def, ty) {
            Answer::Yes(_) => Some(true),
            Answer::No => Some(false),
            Answer::Unknown => None,
        })
        .collect()
}

/// The type errors of `src`, as messages.
fn errors(src: &str) -> Vec<String> {
    let (mut db, app) = app(src);
    db.diagnostics(app)
        .into_iter()
        .filter_map(|d| match d.kind {
            DiagnosticKind::Sema(kind) => Some(kind.to_string()),
            _ => None,
        })
        .collect()
}

const YES: Option<bool> = Some(true);
const NO: Option<bool> = Some(false);

#[test]
fn primitives_follow_the_table() {
    let (mut db, _, tys) = probe("fn probe(a: int, b: u8, c: f32, d: bool, e: char, f: void) {}");
    assert_eq!(implements(&mut db, "Add", &tys), [YES, YES, YES, NO, NO, NO]);
    assert_eq!(implements(&mut db, "Neg", &tys), [YES, NO, YES, NO, NO, NO]);
    assert_eq!(implements(&mut db, "BitAnd", &tys), [YES, YES, NO, YES, NO, NO]);
    assert_eq!(implements(&mut db, "BitNot", &tys), [YES, YES, NO, NO, NO, NO]);
    assert_eq!(implements(&mut db, "Ord", &tys), [YES, YES, YES, YES, YES, NO]);
    assert_eq!(implements(&mut db, "Int", &tys), [YES, YES, NO, NO, NO, NO]);
}

#[test]
fn compound_types_compare_by_their_elements() {
    let (mut db, _, tys) = probe(
        "struct P { x: int }
         enum E { A, B }
         fn probe(a: ?int, b: [f32; 3], c: [char], d: struct { int, bool }, e: union { a: int },
                  f: *raw P, g: ?P, h: E, i: fn(): void) {}",
    );
    assert_eq!(
        implements(&mut db, "Eq", &tys),
        [YES, YES, YES, YES, NO, YES, NO, YES, NO]
    );
    assert_eq!(
        implements(&mut db, "Ord", &tys),
        [YES, YES, YES, YES, NO, NO, NO, YES, NO]
    );
}

#[test]
fn impls_apply_when_their_bounds_hold() {
    let (mut db, _, tys) = probe("struct P { x: int } fn probe(a: &int, b: &P, c: &mut str, d: &&f64) {}");
    assert_eq!(implements(&mut db, "Eq", &tys), [YES, NO, YES, YES]);
    let eq = core_trait(&mut db, "Eq");
    let Answer::Yes(found) = traits::solve(&mut db, eq, tys[0]) else { panic!("&int is Eq") };
    assert!(matches!(found.source, Source::Impl { .. }));
}

#[test]
fn bounds_and_supertraits() {
    let (mut db, _, tys) = probe("fn probe<T: type(Ord), U>(a: T, b: U, c: &any(Ord)) {}");
    // `&any(Ord)` is `Eq` and `Ord` through core's impls for `&T`.
    assert_eq!(implements(&mut db, "Eq", &tys), [YES, NO, YES]);
    assert_eq!(implements(&mut db, "Ord", &tys), [YES, NO, YES]);
    // `any(Ord)` itself is the type behind the reference.
    let any = match db.types.kind(tys[2]) {
        TyKind::Ref { to, .. } => *to,
        _ => unreachable!(),
    };
    assert_eq!(implements(&mut db, "Eq", &[any]), [YES]);
}

#[test]
fn the_copy_rule() {
    let (mut db, _, tys) = probe(
        "struct P { x: int, y: int }
         struct Bag { items: Vec(int) }
         struct Token { id: int }
         impl Move for Token {}
         struct Holder(T: type) { value: T }
         fn probe<T, C: type(Copy)>(a: P, b: Bag, c: Token, d: ?Token, e: &Token, f: Holder(int),
                                    g: Holder(String), h: T, i: C, j: [P; 4], k: fn(Token): Token) {}",
    );
    assert_eq!(
        implements(&mut db, "Copy", &tys),
        [YES, NO, NO, NO, YES, YES, NO, NO, YES, YES, YES]
    );
    // `Move` is the opposite for concrete types; a parameter is `Move` only
    // when bounded by it.
    assert_eq!(implements(&mut db, "Move", &tys[..3]), [NO, YES, YES]);
    assert_eq!(implements(&mut db, "Move", &tys[7..8]), [NO]);
}

#[test]
fn function_types_implement_call() {
    let (mut db, _, tys) = probe("fn probe(f: fn(int, bool): char) {}");
    let call = core_trait(&mut db, "Call");
    let Answer::Yes(found) = traits::solve(&mut db, call, tys[0]) else { panic!("fn types are Call") };
    let args: Vec<String> = found
        .trait_args
        .iter()
        .map(|a| match a {
            Arg::Ty(ty) => display::show(&mut db, *ty),
            Arg::Value(_) => unreachable!(),
        })
        .collect();
    assert_eq!(args, ["struct { i64, bool }"]);
    let output = assoc(&mut db, call, "Output");
    let ret = traits::assoc_of(&mut db, tys[0], output).unwrap();
    assert_eq!(display::show(&mut db, ret), "char");
}

#[test]
fn associated_types_resolve_through_impls() {
    // `T::Output` with `T := ?int` is `int` (shown as `i64`), through `impl<T> Try for ?T`.
    let (mut db, _, tys) = probe("fn probe(a: ?int, b: ?&str) {}");
    let try_trait = core_trait(&mut db, "Try");
    let output = assoc(&mut db, try_trait, "Output");
    let shown: Vec<String> = tys
        .iter()
        .map(|&ty| {
            let found = traits::assoc_of(&mut db, ty, output).unwrap();
            display::show(&mut db, found)
        })
        .collect();
    assert_eq!(shown, ["i64", "&str"]);
}

#[test]
fn bounds_with_arguments_are_satisfied_exactly() {
    let (mut db, _, tys) = probe("fn probe(a: ?int, b: int) {}");
    let from_residual = core_trait(&mut db, "FromResidual");
    let never_opt = {
        let never = db.types.prim(Prim::Never);
        db.types.intern(TyKind::Optional(never))
    };
    let goal = TraitRef {
        def: from_residual,
        args: Box::new([Arg::Ty(never_opt)]),
        assoc: Box::new([]),
    };
    assert_eq!(traits::satisfies(&mut db, &goal, tys[0]), YES);
    assert_eq!(traits::satisfies(&mut db, &goal, tys[1]), NO);
    let wrong = TraitRef { args: Box::new([Arg::Ty(tys[1])]), ..goal };
    assert_eq!(traits::satisfies(&mut db, &wrong, tys[0]), NO);
}

#[test]
fn impl_placement_errors() {
    assert_eq!(
        errors("impl Eq for String {}"),
        ["an impl must be in the package that declares its trait or its type"]
    );
    assert_eq!(
        errors("impl str {}"),
        ["an impl must be in the package that declares its trait or its type"]
    );
    assert_eq!(
        errors("struct P {} impl Copy for P {}"),
        ["`Copy` cannot be implemented: a type is `Copy` when it is not `Move`"]
    );
    assert_eq!(
        errors("trait Show {} impl Show for int {} impl Show for int {}"),
        ["`i64` already implements `Show`"]
    );
    assert_eq!(
        errors("trait Show {} impl<T> Show for ?T {} impl<U> Show for ?U {}"),
        ["`?U` already implements `Show`"]
    );
    // Plain enums are `Eq` already.
    assert_eq!(
        errors("enum E { A } impl Eq for E { fn eq(a: &Self, b: &Self): bool { true } }"),
        ["`E` already implements `Eq`"]
    );
    assert_eq!(
        errors("trait Show {} struct P {} impl Show for P {} impl P {} impl P {}"),
        Vec::<String>::new()
    );
}

#[test]
fn impl_member_errors() {
    let shape = "trait Shape { fn area(s: &Self): f32; fn name(s: &Self): int { 0 } const Out: type; } struct Sq {}";
    assert_eq!(
        errors(&format!("{shape} impl Shape for Sq {{ const Out: type = int; }}")),
        ["this impl is missing `area`"]
    );
    assert_eq!(
        errors(&format!(
            "{shape} impl Shape for Sq {{ fn area(s: &Self): f32 {{ 1.0 }} const Out: type = int; fn side(s: &Self): f32 {{ 1.0 }} }}"
        )),
        ["`side` is not a member of trait `Shape`"]
    );
    assert_eq!(
        errors(&format!(
            "{shape} impl Shape for Sq {{ fn area(s: Self): f32 {{ 1.0 }} const Out: type = int; }}"
        )),
        ["`area` must have the trait's signature `fn(&Sq): f32`, but has `fn(Sq): f32`"]
    );
    assert_eq!(
        errors(&format!(
            "{shape} impl Shape for Sq {{ fn area(s: &Self): f32 {{ 1.0 }} }}"
        )),
        ["this impl is missing `Out`"]
    );
    assert_eq!(
        errors(
            "trait Map { fn map<U>(x: &Self, u: U): U; } struct B {}
             impl Map for B { fn map(x: &Self, u: int): int { u } }"
        ),
        ["the generic parameters of `map` must match the trait's"]
    );
    // Trait parameters and the method's own generics line up.
    assert_eq!(
        errors(
            "trait Map(A: type) { fn map<U: type(Eq)>(x: &Self, a: A, u: U): U; } struct B {}
             impl Map(int) for B { fn map<V: type(Eq)>(x: &Self, a: int, u: V): V { u } }"
        ),
        Vec::<String>::new()
    );
}
