//! Tests of MIR's data structures: instances, the text form, and the
//! verifier. Bodies are built by hand here; lowering has its own tests.

use super::{
    Trap,
    body::{BlockId, Body, LocalKind},
    fmt,
    instance::{self, Instance, InstanceId, Item},
    operand::{Const, Operand},
    place::{Place, Proj},
    stmt::{BinOp, Callee, Rvalue, Stmt, Terminator},
    verify::verify,
};
use crate::{
    db::Db,
    resolve::DefId,
    sema::{
        test_support::{app, item},
        ty::{Arg, ClosureId, List, Prim, TyId, TyKind},
    },
    syntax::span::Span,
};

/// A database for `src`, which must compile without errors. Checking it
/// also collects every definition, so `def_named` can find them.
fn checked(src: &str) -> (Db, crate::resolve::PackageId) {
    let (mut db, package) = app(src);
    let messages: Vec<String> = db
        .diagnostics(package)
        .iter()
        .map(|d| format!("{:?}", d.kind))
        .collect();
    assert_eq!(messages, Vec::<String>::new(), "{src}");
    (db, package)
}

/// The instance of the non-generic root item `name`.
fn plain(db: &mut Db, package: crate::resolve::PackageId, name: &str) -> InstanceId {
    let def = item(db, package, name);
    db.instances
        .intern(Instance { item: Item::Def(def), args: List::EMPTY })
}

/// An empty body for `id`, with its signature's locals.
fn body_for(db: &mut Db, id: InstanceId) -> Body {
    let (params, ret) = instance::signature(db, id);
    Body::new(id, &params, ret)
}

/// The first definition named `name`, wherever it is declared.
fn def_named(db: &Db, name: &str) -> DefId {
    (0..db.defs.len())
        .map(DefId::new)
        .find(|&def| db.def(def).name.is_some_and(|n| db.name(n) == name))
        .expect("the definition exists")
}

fn int(db: &mut Db, value: i64) -> Operand {
    let ty = db.types.prim(Prim::I64);
    Operand::Const(Const::Scalar { ty, bits: value as u64 })
}

fn copy(place: Place) -> Operand {
    Operand::Copy(place)
}

fn assign(body: &mut Body, block: BlockId, place: Place, value: Rvalue) {
    body.push(block, Stmt::Assign(place, value), Span::default());
}

fn prim(db: &mut Db, prim: Prim) -> TyId {
    db.types.prim(prim)
}

#[test]
fn equal_places_share_one_projection_list() {
    let (mut db, app) = checked("struct P { x: int, y: int } struct Q { a: int, p: P } fn f(q: Q): int { 0 }");
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let a = Place::local(body.arg(0));
    let inner = body.project(a, Proj::Field(1));
    let first = body.project(inner, Proj::Field(0));
    let again = body.project(a, Proj::Field(1));
    let second = body.project(again, Proj::Field(0));
    assert_eq!(first, second);
    assert_eq!(body.projs(first), &[Proj::Field(1), Proj::Field(0)]);
    assert!(!body.in_payload(first));
}

#[test]
fn checked_addition_prints_and_verifies() {
    let (mut db, app) = checked("fn add(a: int, b: int): int { a + b }");
    let id = plain(&mut db, app, "add");
    let mut body = body_for(&mut db, id);
    let bool_ty = prim(&mut db, Prim::Bool);
    let flag = body.add_local(bool_ty, LocalKind::Temp, false);
    let (a, b) = (Place::local(body.arg(0)), Place::local(body.arg(1)));
    let entry = BlockId::ENTRY;
    assign(
        &mut body,
        entry,
        Place::local(flag),
        Rvalue::Overflows(BinOp::Add, copy(a), copy(b)),
    );
    let check = Stmt::Check {
        cond: copy(Place::local(flag)),
        expected: false,
        trap: Trap::Overflow,
    };
    body.push(entry, check, Span::default());
    assign(
        &mut body,
        entry,
        Place::local(super::Local::RETURN),
        Rvalue::Binary(BinOp::Add, copy(a), copy(b)),
    );
    body.finish(entry, Terminator::Return, Span::default());

    assert_eq!(verify(&mut db, &body), Vec::<String>::new());
    assert_eq!(
        fmt::body(&mut db, &body),
        "fn add(_1: i64, _2: i64): i64 {
    let _0: i64;
    let _3: bool;

    bb0: {
        _3 = overflows Add copy _1, copy _2;
        check copy _3 == false else trap overflow;
        _0 = Add copy _1, copy _2;
        return;
    }
}
"
    );
}

#[test]
fn switches_payloads_and_calls_print_and_verify() {
    let (mut db, app) = checked(
        "union U { a: int, b: bool }
         fn g(n: int): int { n }
         fn f(u: U, xs: [int; 3]): int { 0 }",
    );
    let f = plain(&mut db, app, "f");
    let g = plain(&mut db, app, "g");
    let mut body = body_for(&mut db, f);
    let (u, xs) = (Place::local(body.arg(0)), Place::local(body.arg(1)));
    let [u32_ty, int_ty, bool_ty] = [Prim::U32, Prim::I64, Prim::Bool].map(|p| prim(&mut db, p));
    let union_ty = body.local(body.arg(0)).ty;
    let variant = body.add_local(u32_ty, LocalKind::Temp, false);
    let len = body.add_local(int_ty, LocalKind::Temp, false);
    let payload = body.add_local(int_ty, LocalKind::Temp, false);
    let other = body.add_local(union_ty, LocalKind::Temp, true);
    let (on_a, on_b) = (body.add_block(), body.add_block());

    let entry = BlockId::ENTRY;
    assign(&mut body, entry, Place::local(variant), Rvalue::VariantIndex(u));
    let switch = Terminator::Switch {
        value: copy(Place::local(variant)),
        cases: Box::new([(0, on_a)]),
        otherwise: on_b,
    };
    body.finish(entry, switch, Span::default());

    assign(&mut body, on_a, Place::local(len), Rvalue::Len(xs));
    let inside = body.project(u, Proj::Payload(0));
    assign(&mut body, on_a, Place::local(payload), Rvalue::Use(copy(inside)));
    let call = Rvalue::Call(Callee::Fn(g), Box::new([copy(Place::local(payload))]));
    assign(&mut body, on_a, Place::local(super::Local::RETURN), call);
    body.finish(on_a, Terminator::Return, Span::default());

    let yes = Operand::Const(Const::Scalar { ty: bool_ty, bits: 1 });
    assign(
        &mut body,
        on_b,
        Place::local(other),
        Rvalue::Variant { ty: union_ty, index: 1, payload: yes },
    );
    let zero = int(&mut db, 0);
    assign(&mut body, on_b, Place::local(super::Local::RETURN), Rvalue::Use(zero));
    body.finish(on_b, Terminator::Return, Span::default());

    assert_eq!(verify(&mut db, &body), Vec::<String>::new());
    assert_eq!(
        fmt::body(&mut db, &body),
        "fn f(_1: U, _2: [i64; 3]): i64 {
    let _0: i64;
    let _3: u32;
    let _4: i64;
    let _5: i64;
    let var _6: U;

    bb0: {
        _3 = variant_index _1;
        switch copy _3 [0: bb1, otherwise: bb2];
    }

    bb1: {
        _4 = len _2;
        _5 = copy _1.payload(0);
        _0 = call g(copy _5);
        return;
    }

    bb2: {
        _6 = U variant 1 { const true };
        _0 = const 0_i64;
        return;
    }
}
"
    );
}

#[test]
fn verify_reports_each_broken_invariant() {
    let (mut db, app) = checked(
        "struct P { x: int, y: bool }
         union U { a: int, b: bool }
         fn f(p: P, u: U): int { 0 }",
    );
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let (p, u) = (Place::local(body.arg(0)), Place::local(body.arg(1)));
    let ret = Place::local(super::Local::RETURN);
    let [int_ty, bool_ty] = [Prim::I64, Prim::Bool].map(|t| prim(&mut db, t));
    let ref_ty = db.types.intern(TyKind::Ref { mutable: false, to: int_ty });
    let reference = body.add_local(ref_ty, LocalKind::Temp, false);
    let entry = BlockId::ENTRY;

    let yes = Operand::Const(Const::Scalar { ty: bool_ty, bits: 1 });
    assign(&mut body, entry, ret, Rvalue::Use(yes));
    let borrow = Rvalue::Ref {
        mutable: false,
        place: body.project(u, Proj::Payload(0)),
    };
    assign(&mut body, entry, Place::local(reference), borrow);
    let missing = body.project(p, Proj::Field(5));
    assign(&mut body, entry, ret, Rvalue::Use(copy(missing)));
    let check = Stmt::Check {
        cond: copy(body.project(p, Proj::Field(0))),
        expected: false,
        trap: Trap::Overflow,
    };
    body.push(entry, check, Span::default());
    let field = body.project(u, Proj::Field(0));
    assign(&mut body, entry, ret, Rvalue::Use(copy(field)));
    let one = int(&mut db, 1);
    let second = body.project(p, Proj::Field(1));
    assign(&mut body, entry, ret, Rvalue::Binary(BinOp::Add, copy(second), one));
    body.finish(entry, Terminator::Goto(BlockId::new(7)), Span::default());
    body.add_block();

    assert_eq!(
        verify(&mut db, &body),
        [
            "bb0[0]: assigns `bool` to a place of type `i64`",
            "bb0[1]: borrows into a union's payload",
            "bb0[2]: Field(5) does not apply to `P`",
            "bb0[3]: expects `bool`, found `i64`",
            "bb0[4]: Field(0) does not apply to `U`",
            "bb0[5]: applies Add to `bool` and `i64`",
            "bb0[5]: assigns `bool` to a place of type `i64`",
            "bb0 terminator: jumps to bb7, which does not exist",
            "bb1 terminator: the block is not finished",
        ]
    );
}

#[test]
fn instances_name_and_sign_generic_methods_and_closures() {
    let (mut db, _) = checked(
        "struct W(T: type) { v: T }
         impl<T> W(T) { fn get<U>(w: &Self, u: U): int { 0 } }
         fn f(x: int): int { let add = |y: int| x + y; add(1) }",
    );
    let [int_ty, bool_ty] = [Prim::I64, Prim::Bool].map(|t| prim(&mut db, t));

    let get = def_named(&db, "get");
    let args = db.types.intern_list(&[Arg::Ty(int_ty), Arg::Ty(bool_ty)]);
    let id = db.instances.intern(Instance { item: Item::Def(get), args });
    assert_eq!(db.instances.intern(Instance { item: Item::Def(get), args }), id);
    assert_eq!(instance::show(&mut db, id), "W(i64)::get<bool>");
    let (params, ret) = instance::signature(&mut db, id);
    let shown: Vec<String> = params.iter().map(|&t| crate::sema::display::show(&mut db, t)).collect();
    assert_eq!((shown, ret), (vec!["&W(i64)".to_string(), "bool".to_string()], int_ty));

    let f = def_named(&db, "f");
    let typed = db.typed_body(f);
    assert_eq!(typed.closures.len(), 1, "the body holds one closure");
    let closure = db.instances.intern(Instance {
        item: Item::Closure(ClosureId { owner: f, index: 0 }),
        args: List::EMPTY,
    });
    assert_eq!(instance::show(&mut db, closure), "f::closure#0");
    let (params, ret) = instance::signature(&mut db, closure);
    let shown: Vec<String> = params.iter().map(|&t| crate::sema::display::show(&mut db, t)).collect();
    assert_eq!(
        (shown, ret),
        (vec!["&closure(i64): i64".to_string(), "i64".to_string()], int_ty)
    );
}
