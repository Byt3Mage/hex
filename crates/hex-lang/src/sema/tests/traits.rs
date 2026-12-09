//! Tests for trait solving, the `Copy` rule, associated types, and the
//! checks on impls. Types under test are written as the parameters of a
//! function `probe`, so they come from real source.

use super::super::{
    display, items,
    test_support::{core, errors, probe},
    traits::{self, Answer, Source},
    ty::{Arg, List, Prim, TraitRef, TyId, TyKind, VarId, VarKind},
};
use crate::{
    db::Db,
    resolve::{DefId, DefKind},
};

/// The associated type `name` of the trait `trait_def`.
fn assoc(db: &mut Db, trait_def: DefId, name: &str) -> DefId {
    let name = db.interner.intern(name);
    items::child_named(db, trait_def, name, DefKind::Const).expect("the trait declares it")
}

/// An inference variable of the given kind, standing for an argument not
/// known yet.
fn var(db: &mut Db, kind: VarKind) -> TyId {
    db.types.intern(TyKind::Var(VarId(0), kind))
}

/// An answer as `Some(true)`, `Some(false)`, or `None` when unknown.
fn truth(answer: Answer) -> Option<bool> {
    match answer {
        Answer::Yes(_) => Some(true),
        Answer::No => Some(false),
        Answer::Unknown => None,
    }
}

/// Whether each type implements the core trait `name`. A trait with a
/// parameter is asked about with each type as its own argument, as in
/// `int: Add(int)`.
fn implements(db: &mut Db, name: &str, types: &[TyId]) -> Vec<Option<bool>> {
    let trait_def = core(db, name);
    let takes_arg = !db.generics(trait_def).params.is_empty();
    types
        .iter()
        .map(|&ty| {
            let args: Vec<Arg> = if takes_arg { vec![Arg::Ty(ty)] } else { Vec::new() };
            let args = db.types.intern_list(&args);
            truth(traits::solve(db, trait_def, args, ty))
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
fn primitive_operators_take_their_own_type() {
    let (mut db, _, tys) = probe("fn probe(a: i64, b: u8, c: f32) {}");
    let (add, shl) = (core(&mut db, "Add"), core(&mut db, "Shl"));
    let int_lit = var(&mut db, VarKind::Int);
    let float_lit = var(&mut db, VarKind::Float);
    let ask = |db: &mut Db, t, arg, ty| {
        let args = db.types.intern_list(&[Arg::Ty(arg)]);
        truth(traits::solve(db, t, args, ty))
    };
    // `i64 + 1` fits, `i64 + u8` and `i64 + 1.0` do not.
    assert_eq!(ask(&mut db, add, int_lit, tys[0]), YES);
    assert_eq!(ask(&mut db, add, tys[1], tys[0]), NO);
    assert_eq!(ask(&mut db, add, float_lit, tys[0]), NO);
    // A shift amount may be any integer type.
    assert_eq!(ask(&mut db, shl, tys[1], tys[0]), YES);
    assert_eq!(ask(&mut db, shl, int_lit, tys[0]), YES);
    assert_eq!(ask(&mut db, shl, tys[2], tys[0]), NO);
    // A primitive's `Output` is itself.
    let output = assoc(&mut db, add, "Output");
    let args = db.types.intern_list(&[Arg::Ty(tys[2])]);
    let out = traits::assoc_of(&mut db, tys[2], args, output).unwrap();
    assert_eq!(out, tys[2]);
}

#[test]
fn impls_are_chosen_by_their_arguments() {
    let (mut db, app, tys) = probe(
        "struct V { x: f32 }
         impl Mul(f32) for V { const Output: type = V; fn mul(a: Self, b: f32): V { a } }
         impl Mul(V) for V { const Output: type = f32; fn mul(a: Self, b: V): f32 { 0.0 } }
         fn probe(v: V, f: f32) {}",
    );
    assert_eq!(db.diagnostics(app), Vec::new());
    let mul = core(&mut db, "Mul");
    let output = assoc(&mut db, mul, "Output");
    let (v, f) = (tys[0], tys[1]);
    let float_lit = var(&mut db, VarKind::Float);
    let int_lit = var(&mut db, VarKind::Int);
    let unknown = var(&mut db, VarKind::Any);
    // `v * 2.0` can only be `Mul(f32)`; `v * 2` fits neither impl.
    let [float_lit, int_lit, unknown, f_arg, v_arg] =
        [float_lit, int_lit, unknown, f, v].map(|ty| db.types.intern_list(&[Arg::Ty(ty)]));
    let Answer::Yes(found) = traits::solve(&mut db, mul, float_lit, v) else { panic!() };
    assert_eq!(db.types.list(found.trait_args), &[Arg::Ty(f)]);
    assert_eq!(truth(traits::solve(&mut db, mul, int_lit, v)), NO);
    // With nothing known about the argument, both fit, so it waits.
    assert_eq!(truth(traits::solve(&mut db, mul, unknown, v)), None);
    // Each impl gives its own `Output`.
    let by_scalar = traits::assoc_of(&mut db, v, f_arg, output).unwrap();
    let by_vector = traits::assoc_of(&mut db, v, v_arg, output).unwrap();
    assert_eq!((by_scalar, by_vector), (v, f));
}

#[test]
fn compound_types_compare_by_their_elements() {
    // The slice is a parameter's pointee, since it has no size of its own.
    let (mut db, _, mut tys) = probe(
        "struct P { x: int }
         enum E { A, B }
         fn probe(a: ?int, b: [f32; 3], c: &[char], d: struct { int, bool }, e: union { a: int },
                  f: *raw P, g: ?P, h: E, i: fn(): void) {}",
    );
    if let TyKind::Ref { to, .. } = db.types.kind(tys[2]) {
        tys[2] = to;
    }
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
    let eq = core(&mut db, "Eq");
    let Answer::Yes(found) = traits::solve(&mut db, eq, List::EMPTY, tys[0]) else {
        panic!("&int is Eq")
    };
    assert!(matches!(found.source, Source::Impl { .. }));
}

#[test]
fn bounds_and_supertraits() {
    let (mut db, _, tys) = probe("fn probe<T: type(Ord), U>(a: T, b: U, c: &any(Ord)) {}");
    // `Eq::eq` and `Ord::cmp` take a second `&Self`, which a vtable cannot
    // call, so neither `any(Ord)` nor, through core's impls for `&T`,
    // `&any(Ord)` implements them.
    assert_eq!(implements(&mut db, "Eq", &tys), [YES, NO, NO]);
    assert_eq!(implements(&mut db, "Ord", &tys), [YES, NO, NO]);
    let any = match db.types.kind(tys[2]) {
        TyKind::Ref { to, .. } => to,
        _ => unreachable!(),
    };
    assert_eq!(implements(&mut db, "Eq", &[any]), [NO]);
}

#[test]
fn the_copy_rule() {
    let (mut db, _, tys) = probe(
        "struct P { x: int, y: int }
         struct Bag { items: List(int) }
         struct Token { id: int }
         impl Move for Token {}
         struct Holder(T: type) { value: T }
         union Slot { items: List(int), n: int }
         union Small { a: int, b: bool }
         fn probe<T, C: type(Copy)>(a: P, b: Bag, c: Token, d: ?Token, e: &Token, f: Holder(int),
                                    g: Holder(String), h: T, i: C, j: [P; 4], k: fn(Token): Token,
                                    l: Slot, m: Small) {}",
    );
    // A struct or union is `Copy` exactly when every field is, unless it
    // implements `Move` itself.
    assert_eq!(
        implements(&mut db, "Copy", &tys),
        [YES, NO, NO, NO, YES, YES, NO, NO, YES, YES, YES, NO, YES]
    );
    // `Move` is the opposite for concrete types; a parameter is `Move` only
    // when bounded by it.
    assert_eq!(implements(&mut db, "Move", &tys[..3]), [NO, YES, YES]);
    assert_eq!(implements(&mut db, "Move", &tys[7..8]), [NO]);
    assert_eq!(implements(&mut db, "Move", &tys[11..]), [YES, NO]);
}

#[test]
fn function_types_implement_call() {
    let (mut db, _, tys) = probe("fn probe(f: fn(int, bool): char) {}");
    let call = core(&mut db, "Call");
    let unknown = var(&mut db, VarKind::Any);
    let asked = db.types.intern_list(&[Arg::Ty(unknown)]);
    let Answer::Yes(found) = traits::solve(&mut db, call, asked, tys[0]) else {
        panic!("fn types are Call")
    };
    let args: Vec<String> = db
        .types
        .list(found.trait_args)
        .to_vec()
        .into_iter()
        .map(|a| match a {
            Arg::Ty(ty) => display::show(&mut db, ty),
            Arg::Value(_) => unreachable!(),
        })
        .collect();
    assert_eq!(args, ["struct { i64, bool }"]);
    let output = assoc(&mut db, call, "Output");
    let ret = traits::assoc_of(&mut db, tys[0], found.trait_args, output).unwrap();
    assert_eq!(display::show(&mut db, ret), "char");
}

#[test]
fn associated_types_resolve_through_impls() {
    // `T::Output` with `T := ?int` is `int` (shown as `i64`), through `impl<T> Try for ?T`.
    let (mut db, _, tys) = probe("fn probe(a: ?int, b: ?&str) {}");
    let try_trait = core(&mut db, "Try");
    let output = assoc(&mut db, try_trait, "Output");
    let shown: Vec<String> = tys
        .iter()
        .map(|&ty| {
            let found = traits::assoc_of(&mut db, ty, List::EMPTY, output).unwrap();
            display::show(&mut db, found)
        })
        .collect();
    assert_eq!(shown, ["i64", "&str"]);
}

#[test]
fn bounds_with_arguments_are_satisfied_exactly() {
    let (mut db, _, tys) = probe("fn probe(a: ?int, b: int) {}");
    let from_residual = core(&mut db, "FromResidual");
    let never_opt = {
        let never = db.types.prim(Prim::Never);
        db.types.intern(TyKind::Optional(never))
    };
    let goal = TraitRef {
        def: from_residual,
        args: db.types.intern_list(&[Arg::Ty(never_opt)]),
        assoc: List::EMPTY,
    };
    assert_eq!(traits::satisfies(&mut db, goal, tys[0]), YES);
    assert_eq!(traits::satisfies(&mut db, goal, tys[1]), NO);
    let wrong = TraitRef {
        args: db.types.intern_list(&[Arg::Ty(tys[1])]),
        ..goal
    };
    assert_eq!(traits::satisfies(&mut db, wrong, tys[0]), NO);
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
    // Impls differing in a trait argument's constructor are separate.
    assert_eq!(
        errors("trait Into(T: type) {} struct P {} impl Into(int) for P {} impl Into(String) for P {}"),
        Vec::<String>::new()
    );
    // Constructors are compared at every depth (spec 6.2.4).
    assert_eq!(
        errors("trait Into(T: type) {} struct P {} impl Into(List(int)) for P {} impl Into(List(bool)) for P {}"),
        Vec::<String>::new()
    );
    assert_eq!(
        errors("trait Into(T: type) {} struct P {} impl Into([f32; 3]) for P {} impl Into([i32; 3]) for P {}"),
        Vec::<String>::new()
    );
    assert_eq!(
        errors("trait Into(T: type) {} struct P {} impl Into([int; 3]) for P {} impl Into([int; 4]) for P {}"),
        Vec::<String>::new()
    );
    // An impl parameter inside an argument overlaps what is there in the
    // other impl.
    assert_eq!(
        errors(
            "trait X(A: type) {} struct S(T: type) { x: T } impl<T> X(struct { T }) for S(T) {} impl<T> X(struct { int }) for S(T) {}"
        ),
        ["`S(T)` already implements `X(struct { i64 })`"]
    );
    // A value with a parameter in it overlaps every value.
    assert_eq!(
        errors(
            "trait X(M: int) {} struct S(N: int) { x: int } impl<N: int> X(N + 1) for S(N) {} impl<N: int> X(5) for S(N) {}"
        ),
        ["`S(N)` already implements `X(5)`"]
    );
    // An impl parameter as an argument matches every constructor.
    assert_eq!(
        errors(
            "trait Into(T: type) {} struct W(T: type) {}
             impl<T> Into(T) for W(T) {} impl<T> Into(f32) for W(T) {}"
        ),
        ["`W(T)` already implements `Into(f32)`"]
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

// rule: 6.5.9
#[test]
fn every_type_is_from_itself() {
    let (mut db, _, tys) = probe(
        "enum IoError { Failed } enum AllError { Io }
         impl From(IoError) for AllError { fn from(x: IoError): Self { .Io } }
         fn probe<T>(a: int, b: AllError, c: T, d: IoError) {}",
    );
    let from = core(&mut db, "From");
    let (int, all, t, io) = (tys[0], tys[1], tys[2], tys[3]);
    let asked = |db: &mut Db, ty: TyId| db.types.intern_list(&[Arg::Ty(ty)]);
    // A known argument that is the type itself: the identity.
    for ty in [int, all, t] {
        let args = asked(&mut db, ty);
        let answer = traits::solve(&mut db, from, args, ty);
        assert!(matches!(answer, Answer::Yes(ref found) if found.source == Source::Builtin));
    }
    // Another known argument: the written impls answer, as for any trait.
    let args = asked(&mut db, io);
    let answer = traits::solve(&mut db, from, args, all);
    assert!(matches!(answer, Answer::Yes(ref found) if matches!(found.source, Source::Impl { .. })));
    let args = asked(&mut db, io);
    assert_eq!(traits::solve(&mut db, from, args, int), Answer::No);
    // An argument still being inferred: the identity when nothing else fits,
    // unknown while a written impl fits too.
    let unknown = var(&mut db, VarKind::Any);
    let args = asked(&mut db, unknown);
    let Answer::Yes(found) = traits::solve(&mut db, from, args, int) else {
        panic!("only the identity fits `i64`")
    };
    assert_eq!(db.types.list(found.trait_args), [Arg::Ty(int)]);
    let unknown = var(&mut db, VarKind::Any);
    let args = asked(&mut db, unknown);
    assert_eq!(traits::solve(&mut db, from, args, all), Answer::Unknown);
}

// rule: 6.2.4, 6.5.9
#[test]
fn a_from_impl_that_could_convert_a_type_into_itself_conflicts() {
    let itself = |trait_name: &str, ty: &str| {
        format!(
            "`{trait_name}` for `{ty}` could convert `{ty}` into itself, which every type already does through the built-in `From`; implement it for each source type instead"
        )
    };
    assert_eq!(
        errors(
            "struct Wrapper(T: type) { v: T } struct Stack(T: type) { items: List(T) }
             struct Holder(T: type) { v: ?T }
             impl<T> From(T) for Wrapper(T) { fn from(x: T): Self { Wrapper(T) { v: x } } }
             impl<T> From(List(T)) for Stack(T) { fn from(x: List(T)): Self { Stack(T) { items: x } } }
             impl<T> From(?T) for Holder(T) { fn from(x: ?T): Self { Holder(T) { v: x } } }"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(
            "trait Error {} struct AppError {}
             impl<E: type(Error)> From(E) for AppError { fn from(x: E): Self { AppError {} } }"
        ),
        [itself("From(E)", "AppError")]
    );
    assert_eq!(
        errors(
            "struct Pair(A: type, B: type) { a: A, b: B }
             impl<T, U> From(Pair(T, U)) for Pair(U, T) { fn from(x: Pair(T, U)): Self { Pair(U, T) { a: x.b, b: x.a } } }"
        ),
        [itself("From(Pair(T, U))", "Pair(U, T)")]
    );
    assert_eq!(
        errors("struct S {} impl From(S) for S { fn from(x: S): Self { x } }"),
        [itself("From(S)", "S")]
    );
}
