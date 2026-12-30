//! Tests of the builder and the printer, on bodies made by hand.

use hex_syntax::{index::Idx, list::List, span::Span};

use super::{build::Builder, *};
use crate::{
    asm::isa,
    db::Db,
    resolve::{DefId, DefKind, PackageId},
    source::MemoryFileSystem,
    types::ty::{Arg, TyKind},
};

const CORE: &str = r#"
pub trait Copy {}
pub trait Reflect {}
pub trait Drop { fn drop(x: &mut Self); }
pub union(u8) Option(T: type) { none, some: T }
#[must_use] pub union(u8) Result(T: type, E: type) { ok: T, err: E }
"#;

const AT: Span = Span { start: 0, end: 0 };

struct Program {
    db: Db,
    app: PackageId,
}

fn file(text: &str) -> Program {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", text);
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)], crate::target::Target::HOST);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    let errors = db.declaration_diagnostics(app);
    assert!(errors.is_empty(), "{errors:?}");
    Program { db, app }
}

impl Program {
    fn def(&mut self, name: &str) -> DefId {
        let symbol = self.db.interner.intern(name);
        let root = self.db.package_items(self.app).root;
        self.db.module_scope(root).names[&symbol].def
    }

    /// A builder for the function `name`, with the places of its parameters.
    fn start(&mut self, name: &str, params: &[&str]) -> (Builder, Vec<PlaceId>) {
        let def = self.def(name);
        let signature = self.db.signature(def);
        assert_eq!(signature.params.len(), params.len());
        let mut b = Builder::new(Owner::Def(def), params.len());
        b.temp(signature.ret, AT);
        let mut places = Vec::new();
        for (name, &ty) in params.iter().zip(&signature.params) {
            places.push(self.named(&mut b, name, ty, false));
        }
        (b, places)
    }

    fn named(&mut self, b: &mut Builder, name: &str, ty: TyId, mutable: bool) -> PlaceId {
        let name = Some(self.db.interner.intern(name));
        let ty = b.ty(ty);
        let local = b.local(Local {
            name,
            ty,
            declared: None,
            mutable,
            late: false,
            span: AT,
        });
        b.local_place(local)
    }

    fn int(&mut self, signed: bool, bits: u8) -> TyId {
        self.db.types.intern(TyKind::Int { signed, bits })
    }

    fn usize(&mut self) -> TyId {
        self.db.types.intern(TyKind::Size { signed: false })
    }

    #[track_caller]
    fn check(&self, body: &Body, expected: &str) {
        let found = self.db.show_mir(body, &body.tables);
        assert!(found == expected, "found:\n{found}\nexpected:\n{expected}");
    }
}

fn local_of(b: &Builder, place: PlaceId) -> LocalId {
    let Step::Local(local) = b.body()[place].step else { panic!("{place:?} is a part") };
    local
}

#[test]
fn a_loop_over_a_slice() {
    let mut p = file("fn total(xs: &[i32]): i32 { 0 }");
    let (mut b, params) = p.start("total", &["xs"]);
    let (i32, usize, bool) = (p.int(true, 32), p.usize(), p.db.types.intern(TyKind::Bool));
    let slice = p.db.types.intern(TyKind::Slice(i32));
    let result = b.local_place(LocalId::RESULT);
    let i = p.named(&mut b, "i", usize, true);
    let len = b.temp(usize, AT);
    let len = b.local_place(len);
    let is_less = b.temp(bool, AT);
    let is_less = b.local_place(is_less);

    let ty = b.ty(slice);
    let all = b.place(Some(params[0]), Step::Deref, ty);
    let ty = b.ty(i32);
    let step = Step::Index(local_of(&b, i));
    let elem = b.place(Some(all), step, ty);
    let zero = b.constant(ConstKind::Int(0), i32);
    let start = b.constant(ConstKind::Int(0), usize);
    let one = b.constant(ConstKind::Int(1), usize);

    let (head, inside, done) = (b.block(), b.block(), b.block());
    b.stmt(
        Stmt::Set {
            to: result,
            value: Value::Use(Operand::Const(zero)),
        },
        AT,
    );
    b.stmt(Stmt::Set { to: i, value: Value::Use(Operand::Const(start)) }, AT);
    b.exit(Exit::Goto(head), AT);

    b.begin(head);
    b.stmt(Stmt::Set { to: len, value: Value::Len(all) }, AT);
    let test = Value::Binary(BinOp::Compare(Compare::Lt), Operand::Copy(i), Operand::Copy(len));
    b.stmt(Stmt::Set { to: is_less, value: test }, AT);
    let cases = b.lists().cases.alloc(&[(1, inside)]);
    let on = Operand::Copy(is_less);
    b.exit(Exit::Switch { on, cases, otherwise: done }, AT);

    b.begin(inside);
    b.stmt(Stmt::Bounds(elem), AT);
    let sum = Value::Binary(BinOp::Add(Mode::Checked), Operand::Copy(result), Operand::Copy(elem));
    b.stmt(Stmt::Set { to: result, value: sum }, AT);
    let next = Value::Binary(BinOp::Add(Mode::Unchecked), Operand::Copy(i), Operand::Const(one));
    b.stmt(Stmt::Set { to: i, value: next }, AT);
    b.exit(Exit::Goto(head), AT);

    b.begin(done);
    b.exit(Exit::Return, AT);

    p.check(
        &b.finish(),
        "\
fn app::total(xs: &[i32]): i32 {
    let mut i: usize;
    let %3: usize;
    let %4: bool;

bb0:
    %0 = 0i32;
    i = 0usize;
    goto bb1;

bb1:
    %3 = len *xs;
    %4 = copy i < copy %3;
    switch copy %4 { 1 => bb2, _ => bb3 };

bb2:
    bounds (*xs)[i];
    %0 = copy %0 + copy (*xs)[i];
    i = copy i +? 1usize;
    goto bb1;

bb3:
    return;
}
",
    );
}

#[test]
fn each_place_has_one_id_and_reads_as_in_the_source() {
    let mut p = file(
        "
        struct Vec2 { x: f32, y: f32 }
        struct Player { name: ?i32, pos: Vec2 }
        struct World { score: i32, players: [Player; 4] }
        static ORIGIN: Vec2 = .{ x: 0.0, y: 0.0 };
        fn f(w: &World, p: Player, v: Vec2, s: ?i32): f32 { 0.0 }
        ",
    );
    let (mut b, params) = p.start("f", &["w", "p", "v", "s"]);
    let slot = |b: &Builder, place: PlaceId| b.body()[place].ty;
    let (player, vec, optional) = (slot(&b, params[1]), slot(&b, params[2]), slot(&b, params[3]));
    let TyKind::Ref { to: world, .. } = p.db.types.kind(b.body().tables[slot(&b, params[0])]) else {
        panic!()
    };
    let world = b.ty(world);
    let def = p.def("World");
    let players = p.db.fields(def).fields[1].ty;
    let (i32, usize) = (p.int(true, 32), p.usize());
    let (i32, players) = (b.ty(i32), b.ty(players));
    let i = b.temp(usize, AT);

    let whole = b.place(Some(params[0]), Step::Deref, world);
    let all = b.place(Some(whole), Step::Field(1), players);
    let one = b.place(Some(all), Step::Index(i), player);
    let pos = b.place(Some(one), Step::Field(1), vec);
    let name = b.place(Some(one), Step::Field(0), optional);
    let payload = b.place(Some(name), Step::Payload(1), i32);
    let first = b.place(Some(all), Step::FromStart(0), player);
    let last = b.place(Some(all), Step::FromEnd { back: 1, least: 1 }, player);
    let middle = b.place(Some(all), Step::Middle { front: 1, back: 2 }, players);
    let rest = b.place(Some(all), Step::Middle { front: 1, back: 0 }, players);
    let part = b.place(Some(all), Step::Range { start: i, end: i }, players);
    let origin = p.def("ORIGIN");
    let origin = b.place(None, Step::Static(origin), vec);

    let count = b.body().places.len();
    assert_eq!(b.place(Some(whole), Step::Field(1), players), all);
    assert_eq!(b.local_place(i), b.local_place(i));
    assert_ne!(all, one);
    assert_eq!(b.body().places.len(), count + 1, "only the place of `i` alone is new");

    for place in [pos, payload, first, last, middle, rest, part, origin] {
        b.stmt(Stmt::Use(place), AT);
    }
    b.exit(Exit::Return, AT);
    p.check(
        &b.finish(),
        "\
fn app::f(w: &World, p: Player, v: Vec2, s: ?i32): f32 {
    let %5: usize;

bb0:
    use (*w).players[%5].pos;
    use (*w).players[%5].name.some!;
    use (*w).players[0];
    use (*w).players[-1];
    use (*w).players[1..-2];
    use (*w).players[1..];
    use (*w).players[%5..%5];
    use app::ORIGIN;
    return;
}
",
    );
}

#[test]
fn every_statement_has_a_text() {
    let mut p = file(
        "
        struct World { score: i32, items: i32 }
        struct Bag(T: type) { item: T }
        impl<T> Bag(T) { fn put<U>(b: &mut Self, x: U) {} }
        trait Show { fn show(x: &Self): bool; }
        fn id<T>(x: T): T { x }
        fn f(w: *own World, x: i32, r: &World, t: &str): i32 { 0 }
        ",
    );
    let (mut b, params) = p.start("f", &["w", "x", "r", "t"]);
    let &[own, x, r, text] = &params[..] else { unreachable!() };
    let slot = |b: &Builder, place: PlaceId| b.body()[place].ty;
    let own_ty = b.body().tables[slot(&b, own)];
    let TyKind::Own(world) = p.db.types.kind(own_ty) else { panic!() };
    let (i32, bool, void) = (
        p.int(true, 32),
        p.db.types.intern(TyKind::Bool),
        p.db.types.intern(TyKind::Void),
    );
    let raw = p.db.types.intern(TyKind::Raw { mutable: false, to: world });
    let array = p.db.types.intern_value(crate::types::value::Value::constant(4));
    let array = p.db.types.intern(TyKind::Array(i32, array));
    let place = |b: &mut Builder, ty: TyId| {
        let local = b.temp(ty, AT);
        b.local_place(local)
    };
    let result = b.local_place(LocalId::RESULT);
    let (flag, pointer, list, nothing, record) = (
        place(&mut b, bool),
        place(&mut b, raw),
        place(&mut b, array),
        place(&mut b, void),
        place(&mut b, world),
    );

    let (world, int) = (b.ty(world), b.ty(i32));
    let inside = b.place(Some(own), Step::Deref, world);
    let score = b.place(Some(inside), Step::Field(0), int);
    let items = b.place(Some(inside), Step::Field(1), int);
    let behind = b.place(Some(r), Step::Deref, world);

    let str = p.db.types.intern(TyKind::Str);
    let str = b.ty(str);
    let bytes = b.place(Some(text), Step::Deref, str);

    let four = b.constant(ConstKind::Int(4), i32);
    let truth = b.constant(ConstKind::Int(1), bool);
    let f32 = p.db.types.intern(TyKind::Float { bits: 32 });
    let half = b.constant(ConstKind::Float(0.5f64.to_bits()), f32);
    let quoted = p.db.interner.intern("a \"b\"");
    let quoted = b.constant(ConstKind::Str(quoted), i32);
    let unit = b.constant(ConstKind::Void, void);

    let set = |b: &mut Builder, to, value| b.stmt(Stmt::Set { to, value }, AT);
    set(&mut b, result, Value::Use(Operand::Move(score)));
    let only = b.lists().places.alloc(&[score, items]);
    set(&mut b, pointer, Value::Borrow { mutable: true, place: inside, only });
    set(
        &mut b,
        pointer,
        Value::Borrow { mutable: false, place: behind, only: List::EMPTY },
    );
    set(&mut b, pointer, Value::Address { mutable: false, place: behind });
    set(&mut b, result, Value::Unary(UnOp::Neg(Mode::Checked), Operand::Copy(x)));
    set(&mut b, flag, Value::Unary(UnOp::Not, Operand::Copy(flag)));
    for op in [
        BinOp::Mul(Mode::Wrapping),
        BinOp::Shl(Mode::Saturating),
        BinOp::Div(Mode::Checked),
        BinOp::BitXor,
    ] {
        set(
            &mut b,
            result,
            Value::Binary(op, Operand::Copy(x), Operand::Const(four)),
        );
    }
    set(&mut b, pointer, Value::Convert(Convert::Pointer, Operand::Copy(r)));
    let parts = b.lists().operands.alloc(&[Operand::Copy(x), Operand::Const(four)]);
    set(&mut b, record, Value::Build(parts));
    set(&mut b, list, Value::Build(parts));
    set(&mut b, list, Value::Repeat { value: Operand::Copy(x), count: four });
    set(
        &mut b,
        record,
        Value::Variant { index: 1, payload: Operand::Const(unit) },
    );
    set(&mut b, result, Value::Tag(record));
    set(&mut b, result, Value::Len(bytes));
    set(&mut b, result, Value::TypeOf(behind));
    set(&mut b, flag, Value::Use(Operand::Const(truth)));
    set(&mut b, flag, Value::Use(Operand::Const(half)));
    set(&mut b, flag, Value::Use(Operand::Const(quoted)));

    let args = p.db.types.list_of(&[Arg::Ty(i32)]);
    let two = p.db.types.list_of(&[Arg::Ty(i32), Arg::Ty(bool)]);
    let id = p.def("id");
    let show = p.def("Show");
    let show = member(&mut p, show, "show");
    let table = p.db.impl_table();
    let bag = *table.inherent.values().flatten().next().expect("there is one impl");
    let put = member(&mut p, bag, "put");
    let callees = [
        Callee::Fn(FnRef { def: id, args }),
        Callee::Fn(FnRef { def: show, args }),
        Callee::Fn(FnRef { def: put, args: two }),
        Callee::Value { ty: i32, kind: CallKind::CallMut },
        Callee::Compare { how: Compare::Le, ty: array },
    ];
    for callee in callees {
        let callee = b.callee(callee);
        let args = b.lists().operands.alloc(&[Operand::Copy(x), Operand::Move(own)]);
        b.stmt(Stmt::Call { to: nothing, callee, args }, AT);
    }
    let parts = b.lists().parts.alloc(&[Part::Value(items), Part::Block(own)]);
    b.stmt(Stmt::Drop(parts), AT);
    b.stmt(Stmt::Drop(List::EMPTY), AT);
    let binds = vec![
        (0, AsmBind::In(Operand::Copy(x))),
        (2, AsmBind::Out { place: result, reads: true }),
        (3, AsmBind::Out { place: result, reads: false }),
    ];
    let block = asm::Block {
        isa: isa("x86_64").expect("there is one"),
        binds: Vec::new(),
        lines: Vec::new(),
        named: Vec::new(),
    };
    let asm = Asm {
        block: block.into(),
        binds,
        values: Vec::new(),
        widths: Vec::new(),
    };
    b.asm(asm, AT);
    let last = local_of(&b, record);
    b.stmt(Stmt::End(last), AT);
    b.exit(Exit::Unreachable, AT);
    p.check(
        &b.finish(),
        "\
fn app::f(w: *own World, x: i32, r: &World, t: &str): i32 {
    let %5: bool;
    let %6: *World;
    let %7: [i32; 4];
    let %8: void;
    let %9: World;

bb0:
    %0 = move (*w).score;
    %6 = &mut *w only { (*w).score, (*w).items };
    %6 = &*r;
    %6 = @raw(*r);
    %0 = -copy x;
    %5 = not copy %5;
    %0 = copy x *% 4i32;
    %0 = copy x <<| 4i32;
    %0 = copy x / 4i32;
    %0 = copy x ^ 4i32;
    %6 = copy r as *World by pointer;
    %9 = .{ copy x, 4i32 };
    %7 = [copy x, 4i32];
    %7 = [copy x; 4i32];
    %9 = .{ items: void };
    %0 = tag %9;
    %0 = len *t;
    %0 = type *r;
    %5 = true;
    %5 = 0.5f32;
    %5 = \"a \\\"b\\\"\";
    %8 = call app::id(i32)(copy x, move w);
    %8 = call <i32 as Show>::show(copy x, move w);
    %8 = call <impl Bag(T)>::put(i32, bool)(copy x, move w);
    %8 = call {value &mut i32}(copy x, move w);
    %8 = call {compare <= [i32; 4]}(copy x, move w);
    drop (*w).items, block w;
    drop;
    asm [0: copy x, 2: in out %0, 3: out %0];
    end %9;
    unreachable;
}
",
    );
}

fn member(p: &mut Program, parent: DefId, name: &str) -> DefId {
    let name = p.db.interner.intern(name);
    p.db.member(parent, name, DefKind::Fn).expect("it has the member")
}

#[test]
fn code_that_nothing_reaches_is_left_out() {
    let mut p = file("fn f(c: bool): bool { c }");
    let (mut b, params) = p.start("f", &["c"]);
    let result = b.local_place(LocalId::RESULT);
    let value = Value::Use(Operand::Copy(params[0]));
    let (unused, then, otherwise, after) = (b.block(), b.block(), b.block(), b.block());
    let cases = b.lists().cases.alloc(&[(1, then)]);
    b.exit(Exit::Switch { on: Operand::Copy(params[0]), cases, otherwise }, AT);

    b.begin(otherwise);
    b.stmt(Stmt::Set { to: result, value }, AT);
    b.exit(Exit::Return, AT);
    assert!(!b.is_open());
    b.stmt(Stmt::Use(params[0]), AT);
    b.exit(Exit::Goto(after), AT);

    b.begin(after);
    assert!(!b.is_open());
    b.stmt(Stmt::Use(params[0]), AT);
    b.exit(Exit::Goto(unused), AT);

    b.begin(then);
    b.exit(Exit::Unreachable, AT);

    let body = b.finish();
    p.check(
        &body,
        "\
fn app::f(c: bool): bool {

bb0:
    switch copy c { 1 => bb2, _ => bb1 };

bb1:
    %0 = copy c;
    return;

bb2:
    unreachable;
}
",
    );
    let first = body.blocks[0];
    let targets: Vec<usize> = first.exit.targets(&body.lists).map(Idx::index).collect();
    assert_eq!(targets, [2, 1]);
}

#[test]
fn an_instance_is_the_same_body_with_other_tables() {
    let mut p = file("fn id<T>(x: T): T { x }");
    let (mut b, params) = p.start("id", &["x"]);
    let result = b.local_place(LocalId::RESULT);
    b.stmt(
        Stmt::Set {
            to: result,
            value: Value::Use(Operand::Move(params[0])),
        },
        AT,
    );
    let parts = b.lists().parts.alloc(&[Part::Value(params[0])]);
    b.stmt(Stmt::Drop(parts), AT);
    b.exit(Exit::Return, AT);
    let body = b.finish();
    assert_eq!(body.tables.tys.len(), 1, "a type has one slot");

    let text =
        |ty: &str| format!("fn app::id(x: {ty}): {ty} {{\n\nbb0:\n    %0 = move x;\n    drop x;\n    return;\n}}\n");
    p.check(&body, &text("T"));
    let instance = Tables { tys: vec![p.int(false, 8)], ..Tables::default() };
    assert_eq!(p.db.show_mir(&body, &instance), text("u8"));
}

#[test]
fn locals_of_one_name_are_told_apart() {
    let mut p = file("fn f(x: i32, y: i32): i32 { x }");
    let (mut b, params) = p.start("f", &["x", "y"]);
    let ty = p.int(true, 32);
    let inner = p.named(&mut b, "x", ty, true);
    b.stmt(
        Stmt::Set {
            to: inner,
            value: Value::Use(Operand::Copy(params[0])),
        },
        AT,
    );
    b.exit(Exit::Return, AT);
    p.check(
        &b.finish(),
        "\
fn app::f(x%1: i32, y: i32): i32 {
    let mut x%3: i32;

bb0:
    x%3 = copy x%1;
    return;
}
",
    );
}
