//! Tests of MIR's data structures: instances, the text form, and the
//! verifier. Bodies are built by hand here; lowering has its own tests.
//!
//! - `escape`: escape analysis.
//! - `inline`: inlining and reference forwarding.
//! - `lower`: lowering checked bodies to MIR.
//! - `moves`: move checking.

mod escape;
mod inline;
mod lower;
mod moves;

use super::{
    Trap,
    body::{Block, BlockId, Body, Local, LocalKind},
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
    db.instances.intern(Instance::plain(def))
}

/// An empty body for `id`, with its signature's locals.
/// A body for `id` with its signature's locals and an entry block to fill
/// by hand, ending as unreachable until `finish` gives it a terminator.
fn body_for(db: &mut Db, id: InstanceId) -> Body {
    let (params, ret) = instance::signature(db, id);
    let mut body = Body::new(crate::mir::Lowering::Instance(id), &params, ret);
    body.blocks.push(Block::bare(Terminator::Unreachable));
    body
}

/// A new block of `body`, ending as unreachable until `finish` gives it a
/// terminator.
fn add_block(body: &mut Body) -> BlockId {
    body.blocks.push(Block::bare(Terminator::Unreachable));
    BlockId::new(body.blocks.len() - 1)
}

/// Adds `stmt` to `block` of `body`.
fn push(body: &mut Body, block: BlockId, stmt: Stmt) {
    let block = &mut body.blocks[block.index()];
    block.stmts.push(stmt);
    block.spans.push(Span::default());
}

/// Ends `block` of `body` with `term`.
fn finish(body: &mut Body, block: BlockId, term: Terminator) {
    body.blocks[block.index()].term = term;
}

/// The first definition named `name`, wherever it is declared.
/// The definition named `name` in the program, outside `core`.
fn def_named(db: &Db, name: &str) -> DefId {
    let core = db.core_package();
    (0..db.defs.len())
        .map(DefId::new)
        .find(|&def| (db.def(def).package != core) && db.def(def).name.is_some_and(|n| db.name(n) == name))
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
    push(body, block, Stmt::Assign(place, value));
}

fn prim(db: &mut Db, prim: Prim) -> TyId {
    db.types.prim(prim)
}

#[test]
fn equal_places_share_one_projection_list() {
    let (mut db, app) = checked("struct P { x: int, y: int } struct Q { a: int, p: P } fn f(q: Q): int { 0 }");
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let a = Place::local(Local::new(1));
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
    let (a, b) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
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
    push(&mut body, entry, check);
    assign(
        &mut body,
        entry,
        Place::local(super::Local::RETURN),
        Rvalue::Binary(BinOp::Add, copy(a), copy(b)),
    );
    finish(&mut body, entry, Terminator::Return);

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
    let (u, xs) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
    let [u32_ty, int_ty, bool_ty] = [Prim::U32, Prim::I64, Prim::Bool].map(|p| prim(&mut db, p));
    let union_ty = body.local(Local::new(1)).ty;
    let variant = body.add_local(u32_ty, LocalKind::Temp, false);
    let len = body.add_local(int_ty, LocalKind::Temp, false);
    let payload = body.add_local(int_ty, LocalKind::Temp, false);
    let other = body.add_local(union_ty, LocalKind::Temp, true);
    let (on_a, on_b) = (add_block(&mut body), add_block(&mut body));

    let entry = BlockId::ENTRY;
    assign(&mut body, entry, Place::local(variant), Rvalue::VariantIndex(u));
    let switch = Terminator::Switch {
        value: copy(Place::local(variant)),
        cases: Box::new([(0, on_a)]),
        otherwise: on_b,
    };
    finish(&mut body, entry, switch);

    assign(&mut body, on_a, Place::local(len), Rvalue::Len(xs));
    let inside = body.project(u, Proj::Payload(0));
    assign(&mut body, on_a, Place::local(payload), Rvalue::Use(copy(inside)));
    let call = Rvalue::Call(Callee::Fn(g), Box::new([copy(Place::local(payload))]));
    assign(&mut body, on_a, Place::local(super::Local::RETURN), call);
    finish(&mut body, on_a, Terminator::Return);

    let yes = Operand::Const(Const::Scalar { ty: bool_ty, bits: 1 });
    assign(
        &mut body,
        on_b,
        Place::local(other),
        Rvalue::Variant { ty: union_ty, index: 1, payload: yes },
    );
    let zero = int(&mut db, 0);
    assign(&mut body, on_b, Place::local(super::Local::RETURN), Rvalue::Use(zero));
    finish(&mut body, on_b, Terminator::Return);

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
    let (p, u) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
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
    push(&mut body, entry, check);
    let field = body.project(u, Proj::Field(0));
    assign(&mut body, entry, ret, Rvalue::Use(copy(field)));
    let one = int(&mut db, 1);
    let second = body.project(p, Proj::Field(1));
    assign(&mut body, entry, ret, Rvalue::Binary(BinOp::Add, copy(second), one));
    finish(&mut body, entry, Terminator::Goto(BlockId::new(7)));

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
    let instance = Instance::new(&mut db, Item::Def(get), args).expect("the arguments are concrete");
    let id = db.instances.intern(instance);
    assert_eq!(db.instances.intern(instance), id);
    assert_eq!(instance::show(&mut db, id), "W(i64)::get<bool>");
    let (params, ret) = instance::signature(&mut db, id);
    let shown: Vec<String> = params.iter().map(|&t| crate::sema::display::show(&mut db, t)).collect();
    assert_eq!((shown, ret), (vec!["&W(i64)".to_string(), "bool".to_string()], int_ty));

    let f = def_named(&db, "f");
    let typed = db.typed_body(f);
    assert_eq!(typed.closures.len(), 1, "the body holds one closure");
    let closure = Instance::new(&mut db, Item::Closure(ClosureId { owner: f, index: 0 }), List::EMPTY)
        .expect("the closure's owner is not generic");
    let closure = db.instances.intern(closure);
    assert_eq!(instance::show(&mut db, closure), "f::closure#0");
    let (params, ret) = instance::signature(&mut db, closure);
    let shown: Vec<String> = params.iter().map(|&t| crate::sema::display::show(&mut db, t)).collect();
    assert_eq!(
        (shown, ret),
        (vec!["&closure(i64): i64".to_string(), "i64".to_string()], int_ty)
    );
}

#[test]
fn only_a_generic_body_holds_what_only_an_instance_knows() {
    let (mut db, app) = checked(
        "trait Low { const LOW: int; }
         fn f(x: int): int { x }
         fn g<T: type(Low)>(): int { @sizeof(T) + T::LOW }",
    );
    let int_ty = prim(&mut db, Prim::I64);
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let ret = Place::local(super::Local::RETURN);
    let x = copy(Place::local(Local::new(1)));
    assign(&mut body, BlockId::ENTRY, ret, Rvalue::Abstract(Box::new([x])));
    assign(
        &mut body,
        BlockId::ENTRY,
        ret,
        Rvalue::Use(copy(Place::abstract_const(int_ty))),
    );
    finish(&mut body, BlockId::ENTRY, Terminator::Return);
    assert_eq!(
        verify(&mut db, &body),
        [
            "bb0[0]: holds a value only an instance knows in an instance",
            "bb0[1]: reads a constant only an instance knows in an instance",
        ]
    );

    // A generic body lowered for the move check may hold both.
    let g = def_named(&db, "g");
    let generic = super::lower::generic_body(&mut db, g).expect("`g` has a signature");
    let shown = fmt::body(&mut db, &generic);
    assert!(
        shown.contains("abstract(") && shown.contains("abstract const i64"),
        "{shown}"
    );
    assert_eq!(verify(&mut db, &generic), Vec::<String>::new());
}

#[test]
fn an_instances_scalar_constant_is_a_scalar() {
    let (mut db, app) = checked("struct P { a: int, b: int } fn f(p: P): P { p }");
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let p_ty = body.locals[1].ty;
    let ret = Place::local(super::Local::RETURN);
    let bits = Operand::Const(Const::Scalar { ty: p_ty, bits: 3 });
    assign(&mut body, BlockId::ENTRY, ret, Rvalue::Use(bits));
    finish(&mut body, BlockId::ENTRY, Terminator::Return);
    assert_eq!(
        verify(&mut db, &body),
        ["bb0[0]: a scalar constant of `P`, which is no primitive scalar or enum"]
    );
}

#[test]
fn an_operand_has_a_size() {
    let (mut db, app) = checked("fn f(s: &[u8]): int { s.len() }");
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let ret = Place::local(super::Local::RETURN);
    let elements = body.project(Place::local(Local::new(1)), Proj::Deref);
    let int = int(&mut db, 0);
    assign(&mut body, BlockId::ENTRY, ret, Rvalue::Repeat(copy(elements), 1));
    assign(&mut body, BlockId::ENTRY, ret, Rvalue::Use(int));
    finish(&mut body, BlockId::ENTRY, Terminator::Return);
    let refused = verify(&mut db, &body);
    assert!(
        refused
            .iter()
            .any(|error| error == "bb0[0]: reads a value of the unsized type `[u8]`"),
        "{refused:?}"
    );
}

#[test]
fn verify_checks_what_running_a_body_relies_on() {
    use crate::{
        mir::vtable::Route,
        sema::{
            coerce::{Coercion, Pointee},
            tables::intrinsics::Intrinsic,
        },
    };
    let (mut db, app) = checked(
        "trait Show { fn show(s: &Self): int; }
         fn f(x: int, a: &any(Show)): int { 0 }",
    );
    let id = plain(&mut db, app, "f");
    let mut body = body_for(&mut db, id);
    let (x, a) = (Place::local(Local::new(1)), Place::local(Local::new(2)));
    let ret = Place::local(super::Local::RETURN);
    let [int_ty, bool_ty] = [Prim::I64, Prim::Bool].map(|t| prim(&mut db, t));
    let ref_int = db.types.intern(TyKind::Ref { mutable: false, to: int_ty });
    let slice = db.types.intern(TyKind::Slice(int_ty));
    let opt_int = db.types.intern(TyKind::Optional(int_ty));
    let entry = BlockId::ENTRY;
    // A local of a type with no layout.
    let unsized_local = body.add_local(slice, LocalKind::Temp, false);
    let maybe = body.add_local(opt_int, LocalKind::Temp, false);
    let reference = body.add_local(ref_int, LocalKind::Temp, false);
    let flag = body.add_local(bool_ty, LocalKind::Temp, false);

    // `T` to `?T` of another `T`, and a reference coerced as a slice.
    let wrong_wrap = Rvalue::Coerce(Coercion::WrapOptional, copy(Place::local(flag)), opt_int);
    assign(&mut body, entry, Place::local(maybe), wrong_wrap);
    let wrong_ref = Rvalue::Coerce(
        Coercion::Ref { to_shared: false, pointee: Pointee::ArrayToSlice },
        copy(Place::local(reference)),
        ref_int,
    );
    assign(&mut body, entry, Place::local(reference), wrong_ref);
    // `@alloc` whose result does not refer to its value's type.
    let alloc = Rvalue::Intrinsic(Intrinsic::Alloc, Box::new([copy(Place::local(flag))]));
    assign(&mut body, entry, Place::local(reference), alloc);
    // An intrinsic lowering turns into an operation.
    let wrapped = Rvalue::Intrinsic(Intrinsic::WrappingAdd, Box::new([copy(x), copy(x)]));
    assign(&mut body, entry, ret, wrapped);
    // A dynamic call through a slot `Show`'s vtable does not have.
    let call = Rvalue::Call(
        Callee::Dynamic {
            route: Route { part: 0, loads: Box::new([]) },
            slot: 7,
            object: copy(a),
        },
        Box::new([]),
    );
    assign(&mut body, entry, ret, call);
    finish(&mut body, entry, Terminator::Return);
    let _ = unsized_local;

    let found = verify(&mut db, &body);
    assert_eq!(
        found,
        [
            "body: _3 has the type `[i64]`, which has no layout",
            "bb0[0]: coerces `bool` to `?i64` with WrapOptional",
            "bb0[1]: coerces `&i64` to `&i64` with Ref { to_shared: false, pointee: ArrayToSlice }",
            "bb0[2]: calls the intrinsic Alloc on (bool) for a `&i64`",
            "bb0[3]: keeps the intrinsic WrappingAdd, which lowers to an operation",
            "bb0[4]: calls slot 7 by Route { part: 0, loads: [] }, which is no method of `any(Show)`",
        ],
    );
}

// The builder lays blocks out in the order they are placed, drops code
// after a jump, and finishes every block it makes.
#[test]
fn the_builder_finishes_every_block() {
    use crate::mir::builder::{Builder, LeavingTerm, Structured};
    let (mut db, app) = checked("fn pick(c: bool): int { 0 }");
    let id = plain(&mut db, app, "pick");
    let (params, ret) = instance::signature(&mut db, id);
    let mut b = Builder::new(Body::new(crate::mir::Lowering::Instance(id), &params, ret));
    let ret_place = Place::local(super::Local::RETURN);
    let cond = copy(Place::local(Local::new(1)));
    let (one, two) = (int(&mut db, 1), int(&mut db, 2));
    b.either(
        |b, otherwise| {
            b.require(cond, true, otherwise);
            b.assign(ret_place, Rvalue::Use(one));
        },
        |b| b.assign(ret_place, Rvalue::Use(two)),
    );
    b.end(LeavingTerm::Return);
    // Nothing is open after the return: this is never run, and dropped.
    let three = int(&mut db, 3);
    b.assign(ret_place, Rvalue::Use(three));
    let body = b.finish(LeavingTerm::Unreachable).expect("every block is finished");
    assert_eq!(verify(&mut db, &body), Vec::<String>::new());
    assert_eq!(
        fmt::body(&mut db, &body),
        "fn pick(_1: bool): i64 {
    let _0: i64;

    bb0: {
        if copy _1 then bb1 else bb2;
    }

    bb1: {
        _0 = const 1_i64;
        goto bb3;
    }

    bb2: {
        _0 = const 2_i64;
        goto bb3;
    }

    bb3: {
        return;
    }
}
"
    );
}

// Every operand of every rvalue is walked, a union payload, a repeated
// element and a callee's included, so a function or description named
// there is collected.
#[test]
fn every_operand_is_walked() {
    let (mut db, app) = checked("union U { f: fn(): int } fn g(): int { 1 } fn h(): int { 0 }");
    let g = plain(&mut db, app, "g");
    let h = plain(&mut db, app, "h");
    let u = def_named(&db, "U");
    let union_ty = db
        .types
        .intern(crate::sema::ty::TyKind::Named { def: u, args: crate::sema::ty::List::EMPTY });
    let variant = Rvalue::Variant {
        ty: union_ty,
        index: 0,
        payload: Operand::Const(Const::Fn(g)),
    };
    assert_eq!(super::types::rvalue_instances(&variant), [g]);
    let repeat = Rvalue::Repeat(Operand::Const(Const::Fn(h)), 2);
    assert_eq!(super::types::rvalue_instances(&repeat), [h]);
    let call = Rvalue::Call(Callee::Value(Operand::Const(Const::Fn(g))), Box::new([]));
    assert_eq!(super::types::rvalue_instances(&call), [g]);
    let info = Const::TypeInfo {
        ty: union_ty,
        viewer: crate::reflect::Viewer::Everywhere,
    };
    let wrapped = Rvalue::Variant {
        ty: union_ty,
        index: 0,
        payload: Operand::Const(info),
    };
    assert_eq!(
        super::types::reflected_in(&wrapped),
        [(union_ty, crate::reflect::Viewer::Everywhere)]
    );
}
