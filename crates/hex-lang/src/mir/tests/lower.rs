//! Tests of lowering: each source program is checked, lowered, verified,
//! and its MIR text compared where the exact shape matters.

use super::super::{
    fmt,
    instance::{Instance, InstanceId},
    verify::verify,
};
use crate::{
    db::Db,
    resolve::{DefId, PackageId},
    sema::test_support::{app, item},
};

/// A database for `src`, which must compile without errors.
fn checked(src: &str) -> (Db, PackageId) {
    let (mut db, package) = app(src);
    let messages: Vec<String> = db
        .diagnostics(package)
        .iter()
        .map(|d| format!("{:?}", d.kind))
        .collect();
    assert_eq!(messages, Vec::<String>::new(), "{src}");
    (db, package)
}

fn instance(db: &mut Db, def: DefId) -> InstanceId {
    db.instances.intern(Instance::plain(def))
}

/// Lowers the non-generic function `name`, verifies it and every body it
/// calls, and gives its text.
fn lowered(src: &str, name: &str) -> String {
    let (mut db, package) = checked(src);
    let def = item(&mut db, package, name);
    let id = instance(&mut db, def);
    verify_reachable(&mut db, id);
    let body = db.checked_body(id).expect("the instance passes its checks");
    fmt::body(&mut db, &body)
}

/// Lowers and verifies `root` and every instance and vtable method it
/// reaches, as lowered and once inlined and optimized.
fn verify_reachable(db: &mut Db, root: InstanceId) {
    let program = super::super::mono::collect(db, &[root]);
    for id in program.instances {
        let body = db.checked_body(id).expect("the instance passes its checks");
        let errors = verify(db, &body);
        let text = fmt::body(db, &body);
        assert_eq!(errors, Vec::<String>::new(), "{text}");
        let inlined = db.inlined_body(id);
        assert_eq!(inlined.broken, None, "{text}");
        let errors = verify(db, &inlined);
        let text = fmt::body(db, &inlined);
        assert_eq!(errors, Vec::<String>::new(), "{text}");
    }
}

#[test]
fn arithmetic_is_checked() {
    assert_eq!(
        lowered("fn add(a: int, b: int): int { a + b }", "add"),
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

/// A program using every kind of expression, pattern and statement.
const EVERYTHING: &str = r#"
struct P { x: int, y: int }
union Shape { circle: f64, rect: P, none }
enum Color { Red, Green, Blue }
const LIMIT: int = 10;
trait Area { fn area(s: &Self): f64; }
impl Area for P { fn area(s: &Self): f64 { (s.x * s.y) as f64 } }
fn sum(xs: &[int]): int { var total = 0; for x in xs { total += *x; } total }
fn literals(): int { let a: u8 = 200; let b: i32 = -5; let c = 'x'; let d = 1.5; let s = "hi"; let n: ?int = null; 0 }
fn structs(p: P): int { let q = P { x: 1, y: p.y }; let .{ x, y } = q; x + y }
fn unions(s: Shape): f64 { match s { .{ circle } => circle, .{ rect } => rect.area(), .{ none } => 0.0 } }
fn union_reads(s: Shape): f64 { s.circle or 1.0 }
fn enums(c: Color): int { match c { .Red => 1, .Green => 2, .Blue => 3 } }
fn optionals(o: ?P): int { let a = o?.x or 0; let b = if let v! = o { v.y } else { 0 }; a + b + o!.x }
fn arrays(): int { let a = [1, 2, 3]; let b = [0; 4]; let c = a ++ b; c[2] + a[0] }
fn loops(n: int): int {
    var i = 0;
    var acc = 0;
    while i < n { i += 1; if i == 3 { continue; } acc += i; }
    let r = loop { if acc > 0 { break acc; } acc += 1; };
    for j in 0..n { acc += j; }
    for k in 0..=n { acc -= k; }
    for c in 'a'..'e' { }
    for e in [1, 2] { acc += e; }
    acc + r
}
fn compares(a: ?int, b: ?int, x: [int; 2], y: [int; 2]): bool { (a == b) and (x < y) or (a != null) }
fn closures(k: int): int { let add = |v: int| v + k; add(1) }
fn generic<T: type(Copy)>(t: T): T { t }
fn calls(): int { let g = generic(5); let f: fn(int): int = |v| v * 2; f(g) + LIMIT }
fn opt_try(o: ?int): ?int { let v = try o; v + 1 }
fn catches(o: ?int): int { o catch 7 }
fn vecs(): int { var v: List(int) = List::new(); v.push(3); let s = &v[0..1]; v[0] + v.len() }
fn wrapping(a: int): int { @wrappingadd(a, 1) }
fn casts(a: int): f64 { (a as u8) as f64 }
fn shifts(a: u32, b: u8): u32 { a << b }
fn refs(p: &mut P) { p.x = 5; (*p).y += 1; }
fn guards(x: int): int { match x { 0 => 1, n if n > 5 => n, 1..=4 => 2, _ => 3 } }
"#;

#[test]
fn every_construct_lowers_and_verifies() {
    let (mut db, package) = checked(EVERYTHING);
    for name in [
        "sum",
        "literals",
        "structs",
        "unions",
        "union_reads",
        "enums",
        "optionals",
        "arrays",
        "loops",
        "compares",
        "closures",
        "calls",
        "opt_try",
        "catches",
        "vecs",
        "wrapping",
        "casts",
        "shifts",
        "refs",
        "guards",
    ] {
        let def = item(&mut db, package, name);
        let id = instance(&mut db, def);
        verify_reachable(&mut db, id);
    }
}

#[test]
fn branches_join() {
    assert_eq!(
        lowered("fn pick(c: bool): int { if c { 1 } else { 2 } }", "pick"),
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

#[test]
fn union_match_tests_then_binds() {
    assert_eq!(
        lowered(
            "union U { a: int, b: bool }
             fn f(u: U): int { match u { .{ a } => a, .{ b: true } => 1, .{ b: _ } => 0 } }",
            "f"
        ),
        "fn f(_1: U): i64 {
    let _0: i64;
    let _2: u32;
    let _3: bool;
    let _4: i64; // a
    let _5: u32;
    let _6: bool;
    let _7: bool;
    let _8: u32;
    let _9: bool;

    bb0: {
        _2 = variant_index _1;
        _3 = Eq copy _2, const 0_u32;
        if copy _3 then bb1 else bb2;
    }

    bb1: {
        _4 = copy _1.payload(0);
        _0 = copy _4;
        goto bb8;
    }

    bb2: {
        _5 = variant_index _1;
        _6 = Eq copy _5, const 1_u32;
        if copy _6 then bb3 else bb5;
    }

    bb3: {
        _7 = Eq copy _1.payload(1), const true;
        if copy _7 then bb4 else bb5;
    }

    bb4: {
        _0 = const 1_i64;
        goto bb8;
    }

    bb5: {
        _8 = variant_index _1;
        _9 = Eq copy _8, const 1_u32;
        if copy _9 then bb6 else bb7;
    }

    bb6: {
        _0 = const 0_i64;
        goto bb8;
    }

    bb7: {
        unreachable;
    }

    bb8: {
        return;
    }
}
"
    );
}

#[test]
fn ranges_count_up() {
    // `for` calls the iterator's `next` until it gives `null`; inlining
    // (`tests::inline`) turns the calls into the count.
    assert_eq!(
        lowered(
            "fn f(n: int): int { var acc = 0; for i in 0..n { acc += i; } acc }",
            "f"
        ),
        "fn f(_1: i64): i64 {
    let _0: i64;
    let var _2: i64; // acc
    let _3: void;
    let var _4: RangeIter(i64);
    let _5: Range(i64);
    let _6: i64;
    let _7: void;
    let _8: ?i64;
    let _9: &mut RangeIter(i64);
    let _10: bool;
    let _11: i64; // i
    let _12: void;
    let _13: bool;

    bb0: {
        _2 = const 0_i64;
        _6 = copy _1;
        _5 = Range(i64) { const 0_i64, copy _6 };
        _4 = call Range(i64)::into_iter(copy _5);
        goto bb1;
    }

    bb1: {
        _9 = &mut _4;
        _8 = call RangeIter(i64)::next(copy _9);
        _10 = is_present _8;
        if copy _10 then bb2 else bb3;
    }

    bb2: {
        _11 = copy _8.present;
        _13 = overflows Add copy _2, copy _11;
        check copy _13 == false else trap overflow;
        _2 = Add copy _2, copy _11;
        _12 = const void;
        _7 = const void;
        goto bb1;
    }

    bb3: {
        _3 = const void;
        _0 = copy _2;
        return;
    }
}
"
    );
}

/// Calls in every form: methods with each receiver, trait methods through
/// generics and `any`, `Call` through a bound, and functions as values.
const CALLS: &str = r#"
struct P { x: int, y: int }
trait Area { fn area(s: &Self): f64; }
impl Area for P { fn area(s: &Self): f64 { (s.x * s.y) as f64 } }
impl P {
    fn grow(p: &mut Self) { p.x += 1; }
    fn total(p: Self): int { p.x + p.y }
}
fn twice<F: type(fn(int): int)>(f: F, v: int): int { f(f(v)) }
fn measure<T: type(Area)>(t: &T): f64 { t.area() }
fn dynamic(shape: &any(Area)): f64 { shape.area() }
fn methods(): f64 {
    var p = P { x: 1, y: 2 };
    p.grow();
    let r = &p;
    let t = r.total();
    let o: ?P = p;
    let a = o?.area() or 0.0;
    measure(&p) + dynamic(&p) + Area::area(&p) + a + (t as f64)
}
fn calls(): int {
    let k = 3;
    let add = |v: int| v + k;
    let f: fn(int): int = |v| v * 2;
    twice(add, 1) + twice(f, 2)
}
fn floats(a: f64, b: f64): bool { (a < b) and (Ord::cmp(&a, &b) == .Less) }
fn heap(): int { let p = @alloc(P { x: 1, y: 2 }); p.x }
fn chars(): int { var n = 0; for c in 'a'..='z' { n += 1; } n }
"#;

#[test]
fn calls_of_every_form_lower_and_verify() {
    let (mut db, package) = checked(CALLS);
    for name in ["methods", "calls", "floats", "heap", "chars"] {
        let def = item(&mut db, package, name);
        let id = instance(&mut db, def);
        verify_reachable(&mut db, id);
    }
}

#[test]
fn supplied_functions_are_values_and_take_uses_empty() {
    let (mut db, package) = checked(
        "struct Bag { items: List(int) }
         impl Empty for Bag { fn empty(): Self { Bag { items: List::new() } } }
         fn values(): int {
             let len: fn(&List(int)): int = List::len;
             let eq: fn(&int, &int): bool = Eq::eq;
             let add: fn(int, int): int = Add::add;
             let v: List(int) = List::new();
             if eq(&1, &2) { add(1, 2) } else { len(&v) }
         }
         fn takes(b: &mut Bag): Bag { var o: ?int = 5; let t = @take(&mut o); @take(b) }",
    );
    for name in ["values", "takes"] {
        let def = item(&mut db, package, name);
        let id = instance(&mut db, def);
        verify_reachable(&mut db, id);
    }
    let def = item(&mut db, package, "values");
    let id = instance(&mut db, def);
    let callees = super::super::types::callees(&db.checked_body(id).expect("the instance passes its checks"));
    let shown: Vec<String> = callees
        .into_iter()
        .map(|c| super::super::instance::show(&mut db, c))
        .collect();
    assert_eq!(shown, ["List(i64)::len", "Eq::eq", "Add::add", "List(i64)::new"]);
}

#[test]
fn programs_collect_their_instances_and_vtables() {
    let (mut db, package) = checked(
        "trait Show { fn show(s: &Self): int; }
         struct A { v: int }
         impl Show for A { fn show(s: &Self): int { s.v } }
         fn id<T: type(Copy)>(t: T): T { t }
         fn print(s: &any(Show)): int { s.show() }
         fn main(): int { let a = A { v: 1 }; print(&a) + id(2) + (id(true) as int) }",
    );
    let roots = super::super::mono::roots(&mut db, package);
    let shown: Vec<String> = roots
        .iter()
        .map(|&r| super::super::instance::show(&mut db, r))
        .collect();
    assert_eq!(shown, ["A::show", "print", "main"]);
    let program = super::super::mono::collect(&mut db, &roots);
    let shown: Vec<String> = program
        .instances
        .iter()
        .map(|&r| super::super::instance::show(&mut db, r))
        .collect();
    assert_eq!(shown, ["A::show", "print", "main", "id<i64>", "id<bool>"]);
    let [vtable] = &program.vtables[..] else { panic!("one vtable") };
    let any = crate::sema::display::show(&mut db, vtable.any);
    let ty = crate::sema::display::show(&mut db, vtable.ty);
    assert_eq!((ty.as_str(), any.as_str()), ("A", "any(Show)"));
    let methods: Vec<String> = vtable
        .words
        .iter()
        .map(|word| match *word {
            super::super::vtable::Word::Method(m) => super::super::instance::show(&mut db, m),
            super::super::vtable::Word::Super(_) => unreachable!("`Show` has no supertrait"),
            super::super::vtable::Word::Unresolved => unreachable!("`A::show` resolves"),
        })
        .collect();
    assert_eq!(methods, ["A::show"]);
    for id in program.instances {
        let body = db.checked_body(id).expect("the instance passes its checks");
        assert_eq!(verify(&mut db, &body), Vec::<String>::new());
    }
}

/// Simplifying keeps a loop that never ends as a block jumping to itself.
#[test]
fn an_endless_loop_jumps_to_itself() {
    assert_eq!(
        lowered("fn f(): never { loop {} }", "f"),
        "fn f(): never {
    let _0: never;
    let _1: never;
    let _2: void;

    bb0: {
        goto bb1;
    }

    bb1: {
        _2 = const void;
        goto bb1;
    }
}
"
    );
}

// A cast decided while a literal's type was open is decided again once it
// is known: `5 as int` is the identity, not a conversion of `int` to
// itself, and the verifier takes only the cast the table gives.
#[test]
fn casts_of_literals_are_decided_once_their_type_is_known() {
    let text = lowered("fn f(): int { 5 as int }", "f");
    assert!(text.contains("cast Identity"), "{text}");
    let text = lowered("fn f(): f32 { 5 as f32 }", "f");
    assert!(text.contains("cast IntToFloat"), "{text}");
    let text = lowered("fn f(x: i8): int { x as int }", "f");
    assert!(text.contains("cast IntToInt"), "{text}");
}

// A `type` value given where a `type(Copy)` is wanted is converted
// explicitly, so every value has the type of the place it goes to.
#[test]
fn type_values_change_bounds_explicitly() {
    let (mut db, package) = checked("const Wide(T: type): type(Copy) = if @sizeof(T) > 4 { int } else { i32 };");
    let def = item(&mut db, package, "Wide");
    let i64_ty = db.types.prim(crate::sema::ty::Prim::I64);
    let args = db.types.intern_list(&[crate::sema::ty::Arg::Ty(i64_ty)]);
    let instance = Instance::new(&mut db, crate::mir::Item::Def(def), args).expect("the arguments are concrete");
    let id = db.instances.intern(instance);
    let body = db.checked_body(id).expect("the instance passes its checks");
    let text = fmt::body(&mut db, &body);
    assert!(text.contains("coerce Bounds"), "{text}");
    assert_eq!(verify(&mut db, &body), Vec::<String>::new(), "{text}");
}

// A tree with an error is not lowered: a struct literal missing a field
// still has its type, but nothing builds it, and the body never runs.
#[test]
fn trees_with_errors_are_not_lowered() {
    let (mut db, package) = app("struct P { x: int, y: int } fn f(): P { P { y: 1 } }");
    let def = item(&mut db, package, "f");
    let id = instance(&mut db, def);
    match db.checked_body(id) {
        Ok(_) => panic!("a body whose tree has an error passed its checks"),
        Err(unchecked) => assert!(unchecked.erroneous.is_none()),
    }
    let body = crate::mir::lower::mir_body(&mut db, id);
    assert!(body.broken.is_some());
    assert_eq!(body.blocks.len(), 1);
}

// An instance has one argument per generic parameter of its definition;
// one made with another number is refused, with an internal error.
#[test]
fn instances_take_one_argument_per_parameter() {
    let (mut db, package) = checked("fn id<T>(x: T): T { x }");
    let def = item(&mut db, package, "id");
    let i64_ty = db.types.prim(crate::sema::ty::Prim::I64);
    let two = db
        .types
        .intern_list(&[crate::sema::ty::Arg::Ty(i64_ty), crate::sema::ty::Arg::Ty(i64_ty)]);
    let refused = Instance::new(&mut db, crate::mir::Item::Def(def), two);
    assert!(matches!(refused, Err(crate::sema::ty::NotConcrete::Erroneous(_))));
    let none = crate::sema::ty::List::EMPTY;
    let refused = Instance::new(&mut db, crate::mir::Item::Def(def), none);
    assert!(matches!(refused, Err(crate::sema::ty::NotConcrete::Erroneous(_))));
    let one = db.types.intern_list(&[crate::sema::ty::Arg::Ty(i64_ty)]);
    assert!(Instance::new(&mut db, crate::mir::Item::Def(def), one).is_ok());
}

// The methods of the traits the compiler implements are known by their
// definitions: each operator method, `eq`, `cmp` and `call` has its
// operation, and `core` declares no other on those traits.
#[test]
fn built_in_methods_are_known_by_definition() {
    use crate::{
        lang::OpTrait,
        mir::{
            builtins::{self, BuiltinOp},
            stmt::{BinOp, UnOp},
        },
    };
    let (mut db, package) = checked("fn f(): int { 0 }");
    assert_eq!(builtins::validate(&mut db), Ok(()));
    let method = |db: &Db, op: OpTrait| db.lang.operator(op).method;
    assert_eq!(builtins::op(&db, method(&db, OpTrait::Eq)), Some(BuiltinOp::Equal));
    assert_eq!(builtins::op(&db, method(&db, OpTrait::Ord)), Some(BuiltinOp::Order));
    assert_eq!(
        builtins::op(&db, method(&db, OpTrait::Shl)),
        Some(BuiltinOp::Binary(BinOp::Shl))
    );
    assert_eq!(
        builtins::op(&db, method(&db, OpTrait::Neg)),
        Some(BuiltinOp::Unary(UnOp::Neg))
    );
    assert_eq!(builtins::op(&db, db.lang.call.method), Some(BuiltinOp::Call));
    let f = item(&mut db, package, "f");
    assert_eq!(builtins::op(&db, f), None);
    let flow = db.lang.control_flow;
    assert_ne!(flow.proceed, flow.exit);
}
