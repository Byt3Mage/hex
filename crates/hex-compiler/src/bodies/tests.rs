//! Tests of the types in bodies. A test names the rules it covers in a
//! `// rule: <id>` comment, after the language definition.

use std::path::Path;

use crate::{
    bodies::tree::{Body, CaptureMode, Coercion, Kind, Node, Step},
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind, Severity},
    resolve::{DefId, DefKind, PackageId},
    source::MemoryFileSystem,
    types::{
        closures::CallKind,
        ty::{Arg, TyId, TyKind},
    },
};

/// Enough of `core` for the tests, with bodies that are checked too.
const CORE: &str = r#"
pub trait Copy { derive {} }
pub trait Discard {}
pub trait Bits {}
pub trait Int {}
pub trait Float {}
pub trait Lane {}
pub unsafe trait Send {}
pub unsafe trait Sync {}
pub trait Drop { fn drop(x: Self); }
pub trait Clone {
    fn clone(x: &Self): Self;
    derive { fn clone(x: &Self): Self { @construct(Self, @typeinfo(Self), x) } }
}
pub trait Default {
    fn default(): Self;
    derive { fn default(): Self { @construct(Self, @typeinfo(Self), null) } }
}

pub trait Eq {
    fn eq(a: &Self, b: &Self): bool;
    derive {
        fn eq(a: &Self, b: &Self): bool {
            match a { .{ comptime t: x } => if y! := &@field(b, t) { *x == *y } else { false } }
        }
    }
}
pub trait Attribute(T: type(?Discard)) {}
pub struct DefaultMark {}
pub const default: DefaultMark = DefaultMark {};
impl Attribute(void) for DefaultMark {}
pub union Ordering { less, equal, greater }
pub trait Ord is type(Eq) {
    fn cmp(a: &Self, b: &Self): Ordering;
    fn max(a: Self, b: Self): Self { if a < b { b } else { a } }
    derive { fn cmp(a: &Self, b: &Self): Ordering { .equal } }
}

pub trait Add(Rhs: type(?Discard)) { const Output: type(?Discard); fn add(a: Self, b: Rhs): Self::Output; }
pub trait Sub(Rhs: type(?Discard)) { const Output: type(?Discard); fn sub(a: Self, b: Rhs): Self::Output; }
pub trait Mul(Rhs: type(?Discard)) { const Output: type(?Discard); fn mul(a: Self, b: Rhs): Self::Output; }
pub trait Shl(Rhs: type(?Discard)) { const Output: type(?Discard); fn shl(a: Self, b: Rhs): Self::Output; }
pub trait BitAnd(Rhs: type(?Discard)) { const Output: type(?Discard); fn bit_and(a: Self, b: Rhs): Self::Output; }
pub trait Neg { const Output: type(?Discard); fn neg(a: Self): Self::Output; }
pub trait BitNot { const Output: type(?Discard); fn bit_not(a: Self): Self::Output; }
pub trait AddAssign(Rhs: type(?Discard)) { fn add_assign(a: &mut Self, b: Rhs); }
pub trait MulAssign(Rhs: type(?Discard)) { fn mul_assign(a: &mut Self, b: Rhs); }

pub trait From(T: type(?Discard)) { fn from(x: T): Self; }
pub trait Index(I: type(?Discard)) { const Output: type(?Discard); fn index(x: &Self, i: I): &Self::Output; }
pub trait IndexMut(I: type(?Discard)) is type(Index(I)) { fn index_mut(x: &mut Self, i: I): &mut Self::Output; }
pub trait Deref { const Target: type(?Discard); fn deref(x: &Self): &Self::Target; }
pub trait DerefMut is type(Deref) { fn deref_mut(x: &mut Self): &mut Self::Target; }

pub trait CallOnce(Args: type(?Discard)) { const Output: type(?Discard); fn call_once(f: Self, args: Args): Self::Output; }
pub trait CallMut(Args: type(?Discard)) { const Output: type(?Discard); fn call_mut(f: &mut Self, args: Args): Self::Output; }
pub trait Call(Args: type(?Discard)) { const Output: type(?Discard); fn call(f: &Self, args: Args): Self::Output; }

pub trait Iterator {
    const Item: type(?Discard);
    fn next(it: &mut Self): ?Self::Item;
    fn map<B, F: type(CallMut(struct { Self::Item }, Output = B))>(it: Self, f: F): Mapped(Self, F) {
        Mapped { it, f }
    }
    fn filter<P: type(fn(&Self::Item): bool)>(it: Self, keep: P): Filtered(Self, P)
        where Self::Item: type(Discard)
    {
        Filtered { it, keep }
    }
    fn fold<A, F: type(CallMut(struct { A, Self::Item }, Output = A))>(it: Self, init: A, f: F): A {
        mut it := it;
        mut f := f;
        mut total := init;
        while x! := it.next() {
            total = f(total, x);
        }
        total
    }
    fn for_each<F: type(CallMut(struct { Self::Item }, Output = void))>(it: Self, f: F) {
        mut it := it;
        mut f := f;
        while x! := it.next() { f(x); }
    }
    fn collect<C: type(Collect(Self::Item))>(it: Self): C {
        mut it := it;
        mut out := C::default();
        while x! := it.next() { out.add(x); }
        out
    }
}
pub trait Collect(T: type(?Discard)) is type(Default) { fn add(c: &mut Self, x: T); }
pub trait IntoIterator { const IntoIter: type(Iterator, ?Discard); fn into_iter(x: Self): Self::IntoIter; }
pub trait Iterable { const Iter: type(Iterator); fn iter(x: &Self): Self::Iter; }
pub trait IterableMut is type(Iterable) { const IterMut: type(Iterator); fn iter_mut(x: &mut Self): Self::IterMut; }

pub struct Mapped(I: type(?Discard), F: type) { it: I, f: F }
impl<I: type(Iterator), F: type(CallMut(struct { I::Item }))> Iterator for Mapped(I, F) {
    const Item: type = F::Output;
    fn next(m: &mut Self): ?Self::Item {
        match m.it.next() {
            x! => (m.f)(x),
            null => null,
        }
    }
}
pub struct Filtered(I: type(?Discard), P: type) { it: I, keep: P }
impl<I: type(Iterator), P: type(fn(&I::Item): bool)> Iterator for Filtered(I, P)
    where I::Item: type(Discard)
{
    const Item: type = I::Item;
    fn next(m: &mut Self): ?I::Item {
        while x! := m.it.next() {
            if (m.keep)(&x) { return x; }
        }
        null
    }
}

impl<T: type(Eq)> Eq for &T { fn eq(a: &Self, b: &Self): bool { **a == **b } }
impl<T: type(Ord)> Ord for &T { fn cmp(a: &Self, b: &Self): Ordering { T::cmp(*a, *b) } }
impl Eq for str { fn eq(a: &str, b: &str): bool { a.len() == b.len() } }
impl str { #[builtin] pub fn len(s: &str): usize; }

pub union ControlFlow(C: type(?Discard), B: type(?Discard)) { proceed: C, exit: B }
pub trait Try {
    const Output: type(?Discard);
    const Residual: type(?Discard);
    fn branch(x: Self): ControlFlow(Self::Output, Self::Residual);
    fn failed(x: &Self): bool;
}
pub trait FromResidual(R: type(?Discard)) { fn from_residual(r: R): Self; }
impl<T> Try for ?T {
    const Output: type = T;
    const Residual: type = ?never;
    fn branch(x: ?T): ControlFlow(T, ?never) {
        match x { v! => .{ proceed: v }, null => .{ exit: null } }
    }
    fn failed(x: &?T): bool { match x { _! => false, null => true } }
}
impl<T> FromResidual(?never) for ?T { fn from_residual(r: ?never): ?T { null } }
pub union Result(T: type, E: type) { ok: T, err: E }
impl<T, E> Try for Result(T, E) {
    const Output: type = T;
    const Residual: type = E;
    fn branch(x: Self): ControlFlow(T, E) {
        match x { .{ ok } => .{ proceed: ok }, .{ err } => .{ exit: err } }
    }
    fn failed(x: &Self): bool { match x { .{ ok: _ } => false, .{ err: _ } => true } }
}
impl<T, E, F: type(From(E))> FromResidual(E) for Result(T, F) {
    fn from_residual(r: E): Self { .{ err: F::from(r) } }
}

pub struct Range(T: type) { pub start: T, pub end: T }
pub struct RangeInclusive(T: type) { pub start: T, pub end: T }
pub struct RangeFrom(T: type) { pub start: T }
pub struct RangeTo(T: type) { pub end: T }
pub struct RangeToInclusive(T: type) { pub end: T }
pub struct RangeFull {}
trait Step is type(Copy, Ord) { fn step(x: Self): Self; }
impl Step for i32 { fn step(x: i32): i32 { x + 1 } }
impl Step for u8 { fn step(x: u8): u8 { x + 1 } }
impl Step for usize { fn step(x: usize): usize { x + 1 } }
pub struct RangeIter(T: type) { next: T, end: T }
impl<T: type(Step)> Iterator for RangeIter(T) {
    const Item: type = T;
    fn next(it: &mut Self): ?T {
        if it.next >= it.end { return null; }
        x := it.next;
        it.next = x.step();
        x
    }
}
impl<T: type(Step)> IntoIterator for Range(T) {
    const IntoIter: type = RangeIter(T);
    fn into_iter(r: Self): RangeIter(T) { RangeIter { next: r.start, end: r.end } }
}

impl<T> [T] {
    #[builtin] pub fn len(s: &[T]): usize;
    pub fn first(s: &[T]): ?&T { match s { [x, ..] => x, [] => null } }
}
impl<T, N: usize> Deref for [T; N] { const Target: type = [T]; fn deref(x: &Self): &[T] { x } }
impl<T, N: usize> DerefMut for [T; N] { fn deref_mut(x: &mut Self): &mut [T] { x } }
impl<T> Index(i32) for [T] { const Output: type = T; fn index(x: &[T], i: i32): &T { &x[i as usize] } }
impl<T> IndexMut(i32) for [T] { fn index_mut(x: &mut [T], i: i32): &mut T { &mut x[i as usize] } }
pub struct SliceIter(T: type, 'o) { rest: &'o [T] }
impl<T, 'o> Iterator for SliceIter(T, 'o) {
    const Item: type = &'o T;
    fn next(it: &mut Self): ?&'o T {
        match it.rest {
            [first, ..rest] => { it.rest = rest; first }
            [] => null,
        }
    }
}
impl<T> Iterable for [T] { const Iter: type = SliceIter(T, 'static); fn iter(x: &[T]): Self::Iter { SliceIter { rest: x } } }
pub struct SliceIterMut(T: type, 'o) { rest: &mut 'o [T] }
impl<T, 'o> Iterator for SliceIterMut(T, 'o) {
    const Item: type = &mut 'o T;
    fn next(it: &mut Self): ?&mut 'o T { null }
}
impl<T> IterableMut for [T] { const IterMut: type = SliceIterMut(T, 'static); fn iter_mut(x: &mut [T]): Self::IterMut { SliceIterMut { rest: x } } }

pub struct List(T: type(?Discard)) { buf: *mut [T], used: usize }
impl<T> List(T) {
    pub fn new(): List(T) { List { buf: unsafe { @empty_buffer() }, used: 0 } }
    pub fn push(v: &mut List(T), x: T) { v.used += 1; _ := x; }
    pub fn pop(v: &mut List(T)): ?T { null }
    pub fn count(v: &Self): usize { v.used }
    fn hidden(v: &Self) {}
}
#[builtin] unsafe fn empty_buffer<T: type(?Discard)>(): *mut [T];
impl<T> Drop for List(T) { fn drop(x: List(T)) { @leak(x); } }
impl<T> Default for List(T) { fn default(): Self { List::new() } }
impl<T> Collect(T) for List(T) { fn add(c: &mut Self, x: T) { c.push(x); } }
impl<T> Deref for List(T) { const Target: type = [T]; fn deref(x: &Self): &[T] { unsafe { &*x.buf } } }
impl<T> DerefMut for List(T) { fn deref_mut(x: &mut Self): &mut [T] { unsafe { &mut *x.buf } } }
pub struct String { bytes: List(u8) }
impl Deref for String { const Target: type = str; fn deref(x: &Self): &str { "" } }
impl String { pub fn new(): String { String { bytes: List::new() } } }
pub struct Box(T: type(?Discard)) { ptr: *mut T }
impl<T> Box(T) { pub fn new(x: T): Box(T) { mut x := x; p := Box { ptr: @raw_mut(x) }; @leak(x); p } }
impl<T> Deref for Box(T) { const Target: type = T; fn deref(x: &Self): &T { unsafe { &*x.ptr } } }
impl<T> DerefMut for Box(T) { fn deref_mut(x: &mut Self): &mut T { unsafe { &mut *x.ptr } } }
pub struct TypeId { hash: u64 }

#[builtin] pub fn leak<T: type(?Discard)>(x: T);
#[builtin] pub fn replace<T: type(?Discard)>(p: &mut T, x: T): T;
#[builtin] pub fn sizeof(comptime T: type): usize;
#[builtin] pub fn bitcast<U>(comptime T: type, x: U): T;
#[builtin] pub fn trap(): never;
#[builtin] pub fn raw_mut<T>(x: T): T;
#[builtin] pub fn typeinfo<T>(x: T): T;
#[builtin] pub fn construct<T>(x: T): T;
#[builtin] pub fn field<T>(x: T): T;
#[builtin] pub fn tag<T>(x: T): T;
#[builtin] pub fn tagname<T>(x: T): T;
"#;

struct Program {
    db: Db,
    app: PackageId,
}

fn file(text: &str) -> Program {
    let mut fs = MemoryFileSystem::new();
    fs.insert("app.hxl", text);
    let mut db = Db::new(Box::new(fs), &[("core.hxl", CORE)]);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    Program { db, app }
}

impl Program {
    /// Every error, as `message (source text)`.
    fn errors(&mut self, package: PackageId) -> Vec<String> {
        let found = self.db.diagnostics(package);
        let text = |error: &Diagnostic| {
            let source = self.db.sources.get(error.file);
            format!("{} ({})", error.kind, &source.text[error.span.range()])
        };
        found.iter().map(text).collect()
    }

    /// The body of the function `name` of `app`.
    fn body(&mut self, name: &str) -> std::rc::Rc<Body> {
        let symbol = self.db.interner.intern(name);
        let root = self.db.package_items(self.app).root;
        let def = self.db.module_scope(root).names[&symbol].def;
        self.db.body(def)
    }
}

/// Each text, declared after `with`, has the errors given beside it.
#[track_caller]
fn each(with: &str, cases: &[(&str, &[&str])]) {
    let mut wrong = String::new();
    for (text, errors) in cases {
        let mut p = file(&format!("{with}\n{text}"));
        let found = p.errors(p.app);
        if found != *errors {
            wrong.push_str(&format!(
                "{text}\n  is\n    {}\n  not\n    {}\n",
                found.join("\n    "),
                errors.join("\n    ")
            ));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// Finds what is wrong with the types of a tree that has no errors.
fn verify(db: &mut Db, def: DefId) -> Vec<String> {
    let body = db.body(def);
    let mut wrong = Vec::new();
    let env = Some(def);
    let ty = |node: Node| body[node].ty;
    for expr in &body.exprs {
        let mut same = |db: &Db, what: &str, a: TyId, b: TyId| {
            if (a != b) && (db.types.kind(a) != TyKind::Never) {
                wrong.push(format!(
                    "{what}: `{}` and `{}` at {:?}",
                    db.show(a),
                    db.show(b),
                    expr.span
                ));
            }
        };
        if db.types.has_vars(Arg::Ty(expr.ty)) || db.types.has_error(Arg::Ty(expr.ty)) {
            same(db, "open", expr.ty, body.ret);
        }
        let erased = db.types.erase(expr.ty);
        same(db, "origin", expr.ty, erased);
        match &expr.kind {
            Kind::Error => {
                let void = db.types.intern(TyKind::Never);
                same(db, "error left", expr.ty, void);
            }
            Kind::Call { callee, args } => {
                let signature = db.signature(callee.def);
                let subst = db.member_subst(callee.def, callee.args);
                assert_eq!(callee.args.len(), db.member_args(callee.def).len());
                assert_eq!(signature.params.len(), args.len());
                for (&param, &arg) in signature.params.iter().zip(args) {
                    let param = subst.ty(db, env, param);
                    let param = db.types.erase(param);
                    same(db, "argument", ty(arg), param);
                }
                let ret = subst.ty(db, env, signature.ret);
                let ret = db.types.erase(ret);
                same(db, "result", expr.ty, ret);
            }
            Kind::Borrow { mutable, place } => {
                let origin = db.types.erased;
                let own = db
                    .types
                    .intern(TyKind::Ref { mutable: *mutable, origin, to: ty(*place) });
                same(db, "borrow", own, expr.ty);
            }
            Kind::Deref(inner) => match db.types.kind(ty(*inner)) {
                TyKind::Ref { to, .. } | TyKind::Raw { to, .. } => same(db, "deref", to, expr.ty),
                _ => same(db, "deref of", ty(*inner), expr.ty),
            },
            Kind::Assign { place, value } => same(db, "assign", ty(*value), ty(*place)),
            Kind::Local(local) => same(db, "local", body.locals[local.index()].ty, expr.ty),
            Kind::Coerce { how: Coercion::Wrap, value } => {
                let own = db.types.intern(TyKind::Optional(ty(*value)));
                same(db, "wrap", own, expr.ty);
            }
            Kind::OptOr { opt, other } => {
                let own = db.types.intern(TyKind::Optional(ty(*other)));
                if db.types.kind(ty(*other)) != TyKind::Never {
                    same(db, "or", own, ty(*opt));
                }
            }
            Kind::If { then, otherwise: Some(otherwise), .. } => {
                same(db, "then", ty(*then), expr.ty);
                same(db, "else", ty(*otherwise), expr.ty);
            }
            Kind::Match { arms, .. } => arms.iter().for_each(|arm| same(db, "arm", ty(arm.body), expr.ty)),
            Kind::Array(elems) => {
                if let TyKind::Array(elem, _) | TyKind::Simd(elem, _) = db.types.kind(expr.ty) {
                    elems.iter().for_each(|&node| same(db, "element", ty(node), elem));
                }
            }
            Kind::Block { tail: Some(tail), .. } => same(db, "tail", ty(*tail), expr.ty),
            Kind::Update { rest, .. } => same(db, "rest", ty(*rest), expr.ty),
            Kind::PayloadRef { base, variant, mutable } => {
                if let TyKind::Record { fields, .. } = db.types.kind(ty(*base)) {
                    let to = db.types.at(fields, *variant as usize).1;
                    let origin = db.types.erased;
                    let own = db.types.intern(TyKind::Ref { mutable: *mutable, origin, to });
                    let own = db.types.intern(TyKind::Optional(own));
                    same(db, "payload", own, expr.ty);
                }
            }
            Kind::Struct(fields) => {
                if let TyKind::Record { fields: tys, .. } = db.types.kind(expr.ty) {
                    for &(index, node) in fields {
                        let own = db.types.at(tys, index as usize).1;
                        same(db, "field", ty(node), own);
                    }
                }
            }
            _ => {}
        }
    }
    wrong
}

/// The tree of every body in `package` holds together.
fn verify_all(p: &mut Program, package: PackageId) {
    for &def in &p.db.package_items(package).defs {
        let wrong = verify(&mut p.db, def);
        assert!(wrong.is_empty(), "{}:\n{}", p.db.path(def), wrong.join("\n"));
    }
}

#[test]
fn the_core_of_these_tests_is_valid() {
    let mut p = file("");
    let errors = p.errors(Db::CORE);
    assert!(errors.is_empty(), "\n{}", errors.join("\n"));
    verify_all(&mut p, Db::CORE);
}

/// Programs that use many rules together, each after its name.
const PROGRAMS: &str = r#"
//# a game world
struct Vec2 { x: f32, y: f32 }
impl Copy for Vec2 {}
impl Add(Vec2) for Vec2 { const Output: type = Vec2; fn add(a: Self, b: Vec2): Vec2 { .{ x: a.x + b.x, y: a.y + b.y } } }
impl Mul(f32) for Vec2 { const Output: type = Vec2; fn mul(a: Self, b: f32): Vec2 { .{ x: a.x * b, y: a.y * b } } }
impl AddAssign(Vec2) for Vec2 { fn add_assign(a: &mut Self, b: Vec2) { a.x += b.x; a.y += b.y; } }
impl Eq for Vec2 { fn eq(a: &Self, b: &Self): bool { a.x == b.x and a.y == b.y } }
struct Entity { pos: Vec2, vel: Vec2, hp: i32, tag: ?i32, state: State }
union State { idle, chase: Vec2, dead: i32 }
struct World { entities: List(Entity), score: i32, time: f32 }
impl World {
    fn new(): Self { World { entities: List::new(), score: 0, time: 0.0 } }
    fn step(w: &mut Self, dt: f32) {
        w.time += dt;
        for e in &mut w.entities {
            e.pos += e.vel * dt;
            e.pos = e.pos + e.vel * dt;
            match &mut e.state {
                .idle => {}
                .{ chase } => { chase.x = 1.0; e.vel = *chase; }
                .{ dead: n } => { *n += 1; w.score += 1; }
            }
            if e.hp <= 0 { e.state = .{ dead: 0 }; }
        }
    }
    fn alive(w: &Self): i32 { w.entities.iter().filter(|e| e.hp > 0).fold(0, |n, e| n + e.hp) }
    fn find(w: &Self, tag: i32): ?&Entity {
        for e in &w.entities { if (e.tag or 0) == tag { return e; } }
        null
    }
    fn best(w: &Self): ?i32 {
        first := try w.entities.first();
        mut best := first.hp;
        for e in w.entities.iter() { best = Ord::max(best, e.hp); }
        best
    }
}
fn main() {
    mut world := World::new();
    world.entities.push(.{ pos: .{ x: 0.0, y: 1.0 }, vel: .{ x: 1.0, y: 1.0 }, hp: 10, tag: 3, state: .idle });
    world.step(0.16);
    x := world.find(3)?.hp or 0;
    y: i32 = x + (world.best() or 1);
    world.entities[0].hp -= 5;
    world.entities[y as usize].pos.x += 1.0;
    p := &mut world.entities[0];
    p.hp = 1;
}

//# traits, generics, and objects
trait Shape { const SIDES: i32; fn area(s: &Self): f32; fn name(s: &Self): &str { "shape" } }
struct Sq { a: f32 } struct Ci { r: f32 }
impl Shape for Sq { const SIDES: i32 = 4; fn area(s: &Self): f32 { s.a * s.a } }
impl Shape for Ci { const SIDES: i32 = 0; fn area(s: &Self): f32 { s.r * s.r * 3.14 } fn name(s: &Self): &str { "circle" } }
trait Drawn { fn draw(s: &Self, depth: i32); }
impl<T: type(Shape)> Drawn for Box(T) { fn draw(s: &Self, depth: i32) { s.name(); s.area(); } }
fn total<S: type(Shape)>(xs: &[S]): f32 { mut t := 0.0; for x in xs { t += x.area(); } t }
fn sides<A: type(Shape), B: type(Shape)>(a: &A, b: &B): i32 { A::SIDES + B::SIDES }
fn f() {
    b := Box::new(Sq { a: 2.0 }); b.draw(1);
    t := total(&[Ci { r: 1.0 }, Ci { r: 2.0 }]) + total<Sq>(&[]);
    n := sides(&Sq { a: 1.0 }, &Ci { r: 1.0 });
    objs: [&any(Drawn); 2] = [&b, &Box::new(Ci { r: 1.0 })];
    for o in &objs { o.draw(2); }
    for o in objs.iter() { Drawn::draw(*o, 1); }
}

//# closures
fn compose<A, B, C, F: type(fn(A): B), G: type(fn(B): C)>(f: F, g: G): some(fn(A): C) { move |x| g(f(x)) }
fn curry(n: i32): some(fn(i32): i32) { move |x| x + n }
fn twice(f: fn(i32): i32, x: i32): i32 { f(f(x)) }
fn main() {
    h := compose(|x: i32| x + 1, |y: i32| (y as f32) * 2.0);
    z: f32 = h(3);
    w := twice(|x| x * 2, curry(1)(5));
    mut log: List(i32) = List::new();
    mut add := |x| log.push(x);
    add(1); add(2);
    sorted := |a: &Ordering| a.cmp(&.less);
    k := (|a, b| a + b)(1, 2.0 as i32);
}

//# a list of nodes
struct Node(T: type) { value: T, next: ?Box(Node(T)) }
impl<T: type(Copy, Ord)> Node(T) {
    fn max(n: &Self): T { match &n.next { rest! => Ord::max(n.value, rest.max()), null => n.value } }
    fn depth(n: &Self): usize { match &n.next { rest! => 1 + rest.depth(), null => 1 } }
    fn push(n: &mut Self, x: T) { match &mut n.next { rest! => rest.push(x), null => {} } n.next = Box::new(Node { value: x, next: null }); }
}
fn f(): i32 { mut n := Node { value: 1, next: null }; n.push(5); n.max() + (n.depth() as i32) }

//# an expression evaluator
union Expr { num: i32, add: struct { Box(Expr), Box(Expr) }, neg: Box(Expr) }
union Bad { overflow, parse: String }
impl From(String) for Bad { fn from(s: String): Bad { .{ parse: s } } }
fn eval(e: &Expr): Result(i32, Bad) {
    match e {
        .{ num } => .{ ok: *num },
        .{ add: .{ a, b } } => { x := try eval(a); y := try eval(b); .{ ok: x + y } }
        .{ neg } => { .{ ok: -(try eval(neg)) } }
    }
}
fn read(): Result(i32, String) { .{ err: String::new() } }
fn both(): Result(i32, Bad) { a := try read(); errdefer |r| { s: &Result(i32, Bad) = r; } b := read() catch |s| return .{ err: .{ parse: s } }; .{ ok: a + b } }

//# sorting and grids
fn swap<T>(a: &mut T, b: &mut T) { t := @replace(a, @replace(b, loop {})); }
fn bubble<T: type(Ord, Copy)>(xs: &mut [T]) {
    mut done := false;
    while not done {
        done = true;
        for i in 1..xs.len() {
            if xs[i] < xs[i - 1] { t := xs[i]; xs[i] = xs[i - 1]; xs[i - 1] = t; done = false; }
        }
    }
}
fn grid<W: usize, H: usize>(g: &[[u8; W]; H]): usize { mut n := 0; for row in g { for c in row { if *c != 0 { n += 1; } } } n }
fn f() { mut a := [3, 1, 2]; bubble(&mut a); mut l: List(u8) = List::new(); bubble(&mut l); grid(&[[1, 2], [3, 4], [0, 0]]); c := [1 as i32 ** 2]; }

//# nested optionals and arrays
fn f(x: ?&mut i32, y: ??i32) { if p! := x { *p = 1; } match y { null => {}, null! => {}, v!! => { z: i32 = v; } } a := [[1, 2], [3, 4]]; b: i64 = a[0][1]; }

//# literals checked later
fn f() { p := .{ 1, 2.0 }; .{ a, b } := p; q := .{ ...p, "x" }; s: &str = q.2; mut m := .{ x: 1, y: 2 }; take(m); n: ?P = .{ x: 1, y: 2 }; c := .{}; e(c); }
struct P { x: i64, y: i64 } fn take(p: P) {} struct E {} fn e(e: E) {}

//# comparisons
fn f(a: &[i32], b: &[i32]): bool { a == b or a[..2] == b[1..] or [1, 2] < [2, 3] or .{ 1, "a" } == .{ 1, "b" } }

//# associated items and vectors
trait Z { const N: usize; fn zero(): Self; fn name(x: &Self): i32 { 1 } } impl Z for i32 { const N: usize = 4; fn zero(): i32 { 0 } }
fn f(x: i32) { i32::zero(); n: usize = i32::N; y: i32 = Z::zero(); x.name(); Z::name(&x); (i32 as Z)::N; g := i32::zero; h := Z::name; h(&x); }
fn g<T: type(Z)>(x: T): usize { y: T = T::zero(); x.name(); T::N }
struct R(I: type) { it: I } impl<I: type(Iterator)> R(I) where I::Item: type(Ord, Copy) { fn go(r: &mut Self): ?I::Item { a := try r.it.next(); b := try r.it.next(); if a < b { a } else { b } } }
fn k(a: simd(f32, 4), mut m: simd(i32, 2)): simd(bool, 4) { m[1] = 2; m[0] += 1; v: simd(f32, 4) = .{ 1.0, 2.0, 3.0, 4.0 }; c := a as simd(i32, 4); a < v }
"#;

/// Programs that use many rules together have no errors, and trees that hold
/// together.
#[test]
fn whole_programs() {
    for program in PROGRAMS.split("//# ").skip(1) {
        let (name, text) = program.split_once('\n').expect("a name");
        let mut p = file(text);
        let errors = p.errors(p.app);
        assert!(errors.is_empty(), "{name}:\n{}", errors.join("\n"));
        let app = p.app;
        verify_all(&mut p, app);
    }
}

/// The errors in the bodies of the samples of the language definition come
/// from what the samples leave out: names, bodies, and what `core` has here.
#[test]
fn the_samples_of_the_definition() {
    let expected = [
        "5.9: `simd(f32, 8)` has no associated item `load`",
        "5.9: `simd(f32, 8)` has no associated item `load_partial`",
        "7.1: expected `T`, and this is `void`",
        "7.1: expected `[f32; N]`, and this is `void`",
        "7.1: expected `Matrix(R, C)`, and this is `void`",
        "7.8: `comptime for` is not supported yet",
        "14.8: `asm` is not supported yet",
    ];
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../hex-syntax/conformance");
    let mut found: Vec<String> = Vec::new();
    for entry in std::fs::read_dir(dir).expect("the samples") {
        let text = std::fs::read_to_string(entry.expect("a file").path()).expect("a text file");
        for case in text.split("//# case: ").skip(1) {
            let (head, body) = case.split_once("//# as: ").expect("what the case is");
            let (form, body) = body.split_once('\n').expect("the text of the case");
            let source = match form.trim() {
                "items" => body.to_string(),
                "statements" => format!("fn sample() {{\n{body}}}\n"),
                _ => continue,
            };
            let mut p = file(&source);
            let errors = p.db.diagnostics(p.app);
            let errors = errors
                .iter()
                .filter(|error| matches!(error.kind, DiagnosticKind::Body(_)));
            let section = head.split_whitespace().next().expect("a section");
            found.extend(errors.map(|error| format!("{section}: {}", error.kind)));
        }
    }
    found.retain(|error| !expected.contains(&error.as_str()));
    assert!(found.is_empty(), "\n{}", found.join("\n"));
}

/// The captures of each closure in the function `f`, and its call trait.
#[track_caller]
fn captures(with: &str, cases: &[(&str, &[&str])]) {
    for (text, expected) in cases {
        let mut p = file(&format!("{with}\n{text}"));
        let errors = p.errors(p.app);
        assert!(errors.is_empty(), "{text}\n{}", errors.join("\n"));
        let body = p.body("f");
        let mut found = Vec::new();
        for closure in &body.closures {
            let mut out = p.db.closures[closure.id.0 as usize]
                .kind
                .map_or("", CallKind::trait_name)
                .to_string();
            for capture in &closure.captures {
                let local = body.locals[capture.local.index()];
                let mut place = p.db.text(local.name.name).to_string();
                for step in &capture.path {
                    place = match step {
                        Step::Field(index) => format!("{place}.{index}"),
                        Step::Deref => format!("(*{place})"),
                    };
                }
                out.push_str(match capture.mode {
                    CaptureMode::Shared => " &",
                    CaptureMode::Mutable => " &mut ",
                    CaptureMode::Move => " move ",
                });
                out.push_str(&place);
            }
            found.push(out);
        }
        assert_eq!(found, *expected, "\n{text}");
    }
}

// rule: 10.14.1, 10.14.2, 10.14.4, 10.14.5
#[test]
fn what_closures_capture() {
    captures(
        r#"
            struct W { all: List(i32), score: i32, name: String, at: ?i32 }
            struct Pair { a: W, b: W }
            fn take(s: String) {}
            fn call<F: type(CallMut(struct {}, Output = void))>(f: F) {}
            fn copy<T: type(Copy)>(x: T) {}
        "#,
        &[
            ("fn f() { g := |x: i32| x + 1; }", &["Call"]),
            ("fn f(w: W) { g := || w.score; }", &["Call &w.1"]),
            ("fn f(w: W) { g := || w.score + w.all[0]; }", &["Call &w.1 &w.0"]),
            (
                "fn f(mut w: W) { w.all.iter().for_each(|x| w.score += *x); }",
                &["CallMut &mut w.1"],
            ),
            ("fn f(w: W) { g := || take(w.name); }", &["CallOnce move w.2"]),
            (
                "fn f(w: W) { g := || { w.name.len(); take(w.name); }; }",
                &["CallOnce move w.2"],
            ),
            ("fn f(w: W) { g := move || w.score; }", &["Call move w.1"]),
            ("fn f(w: W) { g := move || { &w; w.score; }; }", &["Call move w"]),
            (
                "fn f(w: &mut W) { g := || { w.score = 1; }; }",
                &["CallMut &mut (*w).1"],
            ),
            (
                "fn f(w: &mut W) { g := move || { w.score = 1; }; }",
                &["CallMut move w"],
            ),
            ("fn f(w: &W) { g := || w.score; copy(g); }", &["Call &(*w).1"]),
            (
                "fn f(p: Pair) { g := || { p.a.score; p.a.name.len(); p.b.score }; }",
                &["Call &p.0.1 &p.0.2 &p.1.1"],
            ),
            ("fn f(p: Pair) { g := || { p.a.score; x := &p.a; }; }", &["Call &p.0"]),
            ("fn f(p: *i32) { g := || unsafe { *p }; }", &["Call &p"]),
            (
                "fn f(mut xs: [i32; 3], i: usize) { g := || { xs[i] = 1; }; }",
                &["CallMut &i &mut xs"],
            ),
            (
                "fn f(w: W) { g := || match w.at { v! => v, null => 0 }; }",
                &["Call &w.3"],
            ),
            (
                "fn f(x: ?String) { g := || match x { v! => take(v), null => {} }; }",
                &["CallOnce move x"],
            ),
            (
                "fn f(x: ?String) { g := || match &x { v! => v.len(), null => 0 }; }",
                &["Call &x"],
            ),
            (
                "fn f(mut n: i32) { g := || { h := || { n += 1; }; }; }",
                &["CallMut &mut n", "CallMut &mut n"],
            ),
            (
                "fn f() { g := || { mut n := 0; h := || { n += 1; }; }; }",
                &["Call", "CallMut &mut n"],
            ),
            (
                "fn f() { mut n := 0; mut g := || { n += 1; }; h := || g(); }",
                &["CallMut &mut n", "CallMut &mut g"],
            ),
            (
                "fn f(s: String) { g := || take(s); h := || g(); }",
                &["CallOnce move s", "CallOnce move g"],
            ),
            (
                "fn f() { mut n := 0; call(|| { n += 1; }); call(|| {}); }",
                &["CallMut &mut n", "Call"],
            ),
        ],
    );
    each(
        "fn copy<T: type(Copy)>(x: T) {}\nfn call<F: type(Call(struct {}, Output = void))>(f: F) {}",
        &[
            (
                "fn f(mut n: i32) { copy(|| { n += 1; }); }",
                &["`<closure>` does not implement `Copy` (copy(|| { n += 1; }))"],
            ),
            (
                "fn f(s: String) { copy(move || { &s; }); }",
                &["`<closure>` does not implement `Copy` (copy(move || { &s; }))"],
            ),
            (
                "fn f(mut n: i32) { call(|| { n += 1; }); }",
                &["`<closure>` does not implement `Call(struct {  })` (call(|| { n += 1; }))"],
            ),
        ],
    );
}

/// What the tree of the body of `f` shows of `node`.
fn shape(db: &Db, body: &Body, node: Node) -> String {
    let of = |node: Node| shape(db, body, node);
    let args = |nodes: &[Node]| nodes.iter().map(|&node| of(node)).collect::<Vec<_>>().join(", ");
    match &body[node].kind {
        Kind::Local(local) => db.text(body.locals[local.index()].name.name).to_string(),
        Kind::Int(value) => value.to_string(),
        Kind::Deref(inner) => format!("*{}", of(*inner)),
        Kind::Field { base, index } => format!("{}.{index}", of(*base)),
        Kind::Index { base, index } => format!("{}[{}]", of(*base), of(*index)),
        Kind::Borrow { mutable: true, place } => format!("&mut {}", of(*place)),
        Kind::Borrow { mutable: false, place } => format!("&{}", of(*place)),
        Kind::Coerce { how, value } => format!("{how:?}({})", of(*value)),
        Kind::Call { callee, args: given } => {
            let parent = db
                .def(callee.def)
                .parent
                .map_or(String::new(), |parent| db.name_of(parent));
            format!("{parent}::{}({})", db.name_of(callee.def), args(given))
        }
        Kind::CallTrait { callee, kind, args: given } => {
            let kind = kind.map_or("", CallKind::trait_name);
            format!("{kind}[{}]({})", of(*callee), args(given))
        }
        Kind::Assign { place, value } => format!("{} = {}", of(*place), of(*value)),
        Kind::AssignOp { place, value, method, .. } => {
            let method = method.map_or("op".to_string(), |method| db.name_of(method.def));
            format!("{method}({}, {})", of(*place), of(*value))
        }
        Kind::Binary { op, lhs, rhs } => format!("({} {op:?} {})", of(*lhs), of(*rhs)),
        Kind::Unary { op, operand } => format!("{op:?} {}", of(*operand)),
        Kind::Union { variant, payload: None } => format!(".{variant}"),
        Kind::Update { fields, rest } => {
            let fields: Vec<String> = fields
                .iter()
                .map(|&(index, node)| format!("{index}: {}", of(node)))
                .collect();
            format!("{{{}, ...{}}}", fields.join(", "), of(*rest))
        }
        Kind::Fn(_) => "fn".to_string(),
        Kind::Closure(_) => "closure".to_string(),
        Kind::Union { variant, payload: Some(payload) } => format!("union.{variant}({})", of(*payload)),
        kind => format!("{kind:?}"),
    }
}

/// The last expression of the body of `f`, as `shape` shows it.
#[track_caller]
fn trees(with: &str, cases: &[(&str, &str)]) {
    for (text, expected) in cases {
        let mut p = file(&format!("{with}\n{text}"));
        let errors = p.errors(p.app);
        assert!(errors.is_empty(), "{text}\n{}", errors.join("\n"));
        let app = p.app;
        verify_all(&mut p, app);
        let body = p.body("f");
        let Some(Kind::Block { tail: Some(tail), .. }) = body.root.map(|root| &body[root].kind) else {
            panic!("{text} has no value");
        };
        assert_eq!(shape(&p.db, &body, *tail), *expected, "\n{text}");
    }
}

// rule: 9.3.8, 9.4.1, 9.6, 9.7.4, 9.7.5, 9.8.2, 9.8.3, 10.4.6, 10.11.9
#[test]
fn what_is_not_written() {
    trees(
        r#"
            struct P { x: i32 }
            impl Eq for P { fn eq(a: &P, b: &P): bool { true } }
            impl Ord for P { fn cmp(a: &P, b: &P): Ordering { .less } }
            impl AddAssign(P) for P { fn add_assign(a: &mut P, b: P) {} }
            fn len(xs: &[i32]): usize { 0 }
            fn change(x: &mut i32) {}
        "#,
        &[
            ("fn f(x: i32): ?i32 { x }", "Wrap(x)"),
            ("fn f(x: &[i32; 2]): &[i32] { x }", "Slice(x)"),
            ("fn f(x: &mut i32): &i32 { x }", "&*x"),
            ("fn f(v: &List(i32)): &[i32] { v }", "Deref::deref(&*v)"),
            (
                "fn f(v: &mut List(i32)): &mut [i32] { v }",
                "&mut *DerefMut::deref_mut(&mut *v)",
            ),
            ("fn f(): fn(i32): i32 { |x| x }", "Function(closure)"),
            ("fn f(x: union { a: i32 }): union { b, a: i32 } { x }", "Widen(x)"),
            ("fn f(x: &any(Copy, Send)): &any(Copy) { x }", "Upcast(x)"),
            ("fn f(x: &i32): &any(Copy) { x }", "Object(x)"),
            ("fn f(a: P, b: P): bool { a == b }", "Eq::eq(&a, &b)"),
            ("fn f(a: P, b: P): bool { a != b }", "Not Eq::eq(&a, &b)"),
            ("fn f(a: P, b: P): bool { a <= b }", "(Ord::cmp(&a, &b) Le .1)"),
            ("fn f(a: i32, b: i32): bool { a <= b }", "(a Le b)"),
            ("fn f(mut a: P, b: P) { a += b }", "add_assign(a, b)"),
            ("fn f(mut a: i32) { a += 1 }", "op(a, 1)"),
            ("fn f(v: &List(P)): i32 { v[1].x }", "*Deref::deref(&*v)[1].0"),
            (
                "fn f(mut v: List(P)) { v[1].x = 2 }",
                "*DerefMut::deref_mut(&mut v)[1].0 = 2",
            ),
            (
                "fn f(v: [i32; 2], i: i32): i32 { v[i] }",
                "*Index::index(&*Deref::deref(&v), i)",
            ),
            ("fn f(v: List(i32)): usize { v.len() }", "impl::len(Deref::deref(&v))"),
            ("fn f(v: &&List(i32)): usize { v.count() }", "impl::count(*v)"),
            ("fn f(x: &mut i32) { change(x) }", "app::change(&mut *x)"),
            ("fn f(mut x: i32) { change(&mut x) }", "app::change(&mut x)"),
            ("fn f(g: &any(fn(i32): i32)): i32 { g(1) }", "Call[*g](1)"),
            ("fn f(p: &mut P): i32 { p.x }", "*p.0"),
        ],
    );
}

// rule: 4.3.1, 7.2.1
#[test]
fn every_kind_of_item_has_its_body() {
    let mut p = file("const A = 1 + 1;\nstatic B: [i32; 1] = [A];\ntrait T { fn d() { x: i32 = \"\"; } }\nimpl i8 {}");
    let app = p.app;
    let kinds: Vec<DefKind> =
        p.db.package_items(app)
            .defs
            .iter()
            .map(|&def| p.db.def(def).kind)
            .collect();
    assert!(kinds.contains(&DefKind::Trait));
    assert_eq!(p.body("A").exprs.len(), 3);
    let ret = p.body("A").ret;
    assert_eq!(p.db.show(ret), "i32");
    assert!(
        p.errors(app)
            .contains(&"expected `i32`, and this is `&str` (\"\")".to_string())
    );
}

// rule: 7.2.4, 9.3.2, 9.9.1
#[test]
fn literals() {
    each(
        "",
        &[
            ("fn f(): i32 { 1 }", &[]),
            ("fn f(): i32 { 1.5 }", &["expected `i32`, and this is `<float>` (1.5)"]),
            ("fn f(): u8 { 300 }", &["`300` does not fit `u8` (300)"]),
            ("fn f(): u8 { -1 }", &["`-1` does not fit `u8` (-1)"]),
            ("fn f(): i64 { -9223372036854775808 }", &[]),
            (
                "fn f(): f32 { 1e40 }",
                &["`10000000000000000000000000000000000000000` does not fit `f32` (1e40)"],
            ),
            ("fn f(): i64 { x := 5; x }", &[]),
            (
                "fn f(): i64 { x := 5; y: i32 = x; x }",
                &["expected `i64`, and this is `i32` (x)"],
            ),
            (
                "fn f() { 300 as u8; 5000000000 as i64; 3 as f32; 1.5 as i32; }",
                &["`300` does not fit `u8` (300)"],
            ),
            (
                "fn f() { a := [1, 2.0]; }",
                &["expected `<integer>`, and this is `<float>` (2.0)"],
            ),
            (
                "fn f() { a: [i32; 2] = [1, 2, 3]; }",
                &["expected `[i32; 2]`, and this is `[i32; 3]` ([1, 2, 3])"],
            ),
            ("fn f() { a: [?i32; 2] = [1, null]; b: [i64; 3] = [0 ** 3]; }", &[]),
            (
                "fn f() { a := [String::new() ** 3]; }",
                &["`String` does not implement `Copy` (String::new())"],
            ),
        ],
    );
}

// rule: 7.2.3, 9.9.1, 9.9.2, 9.9.3, 9.9.4
#[test]
fn struct_literals() {
    each(
        r#"
            struct P { x: i32, y: f32 }
            union S { idle, run: i32 }
        "#,
        &[
            ("fn f(): P { P { x: 1, y: 2.0 } }", &[]),
            ("fn f(): P { .{ x: 1 } }", &["missing in this `P`: `y` (.{ x: 1 })"]),
            ("fn f(): P { .{ x: 1, y: 1.0, z: 3 } }", &["`P` has no field `z` (z)"]),
            (
                "fn f(): P { .{ x: 1, x: 2, y: 1.0 } }",
                &["the field `x` is given twice (x)"],
            ),
            ("fn f(x: i32, y: f32): ?P { .{ x, y } }", &[]),
            (
                "fn f(): i32 { .{ x: 1 } }",
                &["`i32` cannot be written as a literal with fields (.{ x: 1 })"],
            ),
            ("fn f() { p := .{ x: 1, y: 2.0 }; g(p); } fn g(p: P) {}", &[]),
            (
                "fn f() { p := .{ x: 1, y: 2.0 }; }",
                &["cannot infer a type here; write it (.{ x: 1, y: 2.0 })"],
            ),
            (
                "fn f() { p := .{ x: 1, y: 2.0 }; p.x; }",
                &["the type of this must be known here; write it where the value is declared (p)"],
            ),
            (
                "fn f() { t := .{ 1, true }; a: i32 = t.0; b: bool = t.1; t.2; }",
                &["`struct { i32, bool }` has no field `2` (2)"],
            ),
            (
                "fn f() { t := .{ 1, ...(.{ 2.0, true }), 'c' }; b: bool = t.2; c: char = t.3; }",
                &[],
            ),
            (
                "fn f() { t: struct { i32, i32 } = .{ 1, 2, 3 }; }",
                &["`struct { i32, i32 }` has 2 elements, and 3 are given (.{ 1, 2, 3 })"],
            ),
            ("fn f(): S { .idle }", &[]),
            ("fn f(): S { S::idle }", &[]),
            ("fn f(idle: void): S { .{ idle } }", &[]),
            (
                "fn f(idle: u8): S { .{ idle } }",
                &["expected `void`, and this is `u8` (idle)"],
            ),
            (
                "fn f(): S { .run }",
                &["the variant `run` holds a `i32`, so it is written `.{ run: value }` (.run)"],
            ),
            (
                "fn f(): S { S::run }",
                &["the variant `run` holds a `i32`, so it is written `.{ run: value }` (S::run)"],
            ),
            ("fn f(run: i32): S { .{ run } }", &[]),
            (
                "fn f(): S { .{ run: 1, idle: {} } }",
                &["a union literal names exactly one variant (.{ run: 1, idle: {} })"],
            ),
            ("fn f(): S { .{ stop: 1 } }", &["`S` has no variant `stop` (stop)"]),
        ],
    );
}

// rule: 9.9.6, 9.9.3
#[test]
fn the_rest_of_a_struct() {
    each(
        r#"
            #[derive(Default)]
            struct P { x: i32, y: f32 }
            struct N { x: i32, s: String }
            #[derive(Default)]
            union S { [[default]] idle, run: i32 }
            struct G(T: type) { a: T, b: T }
        "#,
        &[
            ("fn f(): P { .{ x: 1, ... } }", &[]),
            ("fn f(): P { P { ... } }", &[]),
            ("fn f(p: P): P { P { x: 1, ...p } }", &[]),
            ("fn f(n: N): N { .{ x: 1, ...n } }", &[]),
            ("fn f<T: type(Default)>(): T { .{ ... } }", &[]),
            ("fn f(): S { .{ ... } }", &[]),
            (
                "fn f() { a: ?N = .{ ... }; b: [i32; 3] = .{ ... }; c: i32 = .{ ... }; }",
                &[],
            ),
            ("fn f() { p := .{ ... }; g(p); } fn g(p: P) {}", &[]),
            ("fn f() { p := .{ y: 1.0, ... }; g(p); } fn g(p: P) {}", &[]),
            ("fn f(): G(i32) { a: G(i32) = .{ a: 1, b: 2 }; .{ b: 3, ...a } }", &[]),
            (
                "fn f() { p := .{ ... }; }",
                &["cannot infer a type here; write it (.{ ... })"],
            ),
            (
                "fn f(): N { .{ x: 1, ... } }",
                &["`N` does not implement `Default` (...)"],
            ),
            ("fn f<T>(): T { .{ ... } }", &["`T` does not implement `Default` (...)"]),
            (
                "fn f(p: P, n: N): N { .{ x: 1, ...p } }",
                &["expected `N`, and this is `P` (p)"],
            ),
            (
                "fn f(p: P): P { .{ ...p, x: 1 } }",
                &["`...` with a value comes last in the literal, once (...p)"],
            ),
            (
                "fn f(): S { .{ run: 1, ... } }",
                &["a union literal names exactly one variant (.{ run: 1, ... })"],
            ),
            (
                "fn f(): struct { i32, i32 } { .{ 1, ... } }",
                &[
                    "`...` gives the fields that a literal of a struct with named fields leaves out, and this is `struct { i32, i32 }` (...)",
                ],
            ),
            ("fn f(): P { .{ z: 1, ... } }", &["`P` has no field `z` (z)"]),
        ],
    );
    trees(
        "struct P { x: i32, y: i32, z: i32 } #[derive(Default)] struct D { x: i32, y: i32 }",
        &[
            ("fn f(p: P): P { .{ z: 1, x: 2, ...p } }", "{2: 1, 0: 2, ...p}"),
            ("fn f(): D { .{ y: 1, ... } }", "{1: 1, ...Default::default()}"),
            ("fn f(): D { .{ ... } }", "Default::default()"),
            ("fn f(): ?D { .{ ... } }", "Default::default()"),
            ("fn f(): ?D { D { ... } }", "Wrap({, ...Default::default()})"),
        ],
    );
}

// rule: 9.9.4, 9.9.5
#[test]
fn array_literals() {
    each(
        "",
        &[
            ("fn f(): [i32; 3] { .{ 1, 2, 3 } }", &[]),
            ("fn f() { g(&.{ 1, 2 }); g(&.{}); } fn g(x: &[u8]) {}", &[]),
            (
                "fn f() { a: [?i32; 2] = .{ 1, null }; b: [[u8; 2]; 1] = .{ .{ 1, 2 } }; }",
                &[],
            ),
            (
                "fn f(t: struct { u8, u8 }) { a: [u8; 3] = .{ 1, ...t }; b: [u8; 5] = .{ ...t, 1, ...t }; }",
                &[],
            ),
            (
                "fn f(): [i32; 3] { .{ 1, 2 } }",
                &["`[i32; 3]` has 3 elements, and 2 are given (.{ 1, 2 })"],
            ),
            ("fn f(): [i32; 1] { .{ x: 1 } }", &["`[i32; 1]` has no field `x` (x)"]),
            (
                "fn f(t: struct { i32, bool }): [i32; 2] { .{ ...t } }",
                &["expected `i32`, and this is `bool` (t)"],
            ),
            (
                "fn f() { x := [0; 3]; }",
                &["`[0; 3]` is a type; an array of `3` copies is `[0 ** 3]` ([0; 3])"],
            ),
            ("fn f() { x := [i32; 3]; }", &["`[i32; 3]` is not a value ([i32; 3])"]),
            ("fn f<N: usize>(): [u8; N * 2] { [1 + 1 ** N * 2] }", &[]),
        ],
    );
}

// rule: 2.3.10, 7.2.4
#[test]
fn number_suffixes() {
    each(
        "",
        &[
            (
                "fn f(x: f32): f32 { a: u8 = 0xFFu8; b: f32 = 2f32; c: i8 = -128i8; 2.0f32 * x }",
                &[],
            ),
            (
                "fn f() { x: i64 = 1i32; }",
                &["expected `i64`, and this is `i32` (1i32)"],
            ),
            ("fn f() { x := 300u8; }", &["`300` does not fit `u8` (300u8)"]),
            ("fn f() { x := -1u8; }", &["`-1` does not fit `u8` (-1u8)"]),
            ("fn f() { x := 300i32 as u8; y := 1u3; }", &[]),
            (
                "fn f(x: u8) { match x { 0u8..10u8 => {}, 1i8 => {}, _ => {} } }",
                &["this pattern cannot match a `u8` (1i8)"],
            ),
        ],
    );
}

// rule: 7.7.13, 7.7.14, 9.7.3, 9.9.2, 9.9.3
#[test]
fn unions() {
    each(
        r#"
            union C { red, green }
            union S { idle, run: i32, name: String }
        "#,
        &[
            ("fn f(): ?C { .red }", &[]),
            ("fn f(): C { .Rad }", &["`C` has no variant `Rad` (.Rad)"]),
            (
                "fn f() { x := .red; }",
                &["`.red` needs a union as the expected type (.red)"],
            ),
            ("fn f(c: C): bool { c == .red and C::green == c }", &[]),
            ("fn f(s: &S): ?i32 { s.run }", &[]),
            (
                "fn f(s: &S, c: C) { n: union { idle, run, name } = @tag(s); t: &str = @tagname(s); u: &str = @tagname(c); d: union { red, green } = @tag(@tag(c)); @tag(1 as u8); }",
                &["`@tag` needs a union, and this is `u8` (1 as u8)"],
            ),
            ("fn f(s: &S): bool { @tag(s) == .idle and @tag(s) != .name }", &[]),
            (
                "union T(A: type) { none, some_of: A } impl<A> T(A) { fn some_of(x: A): Self { .{ some_of: x } } } fn f() { a: T(u8) = T::none; b := T::some_of(1 as u8); c: T(u8) = b; }",
                &[],
            ),
            (
                "linear union L { a, b } fn f(x: L, y: L) { x == y; }",
                &["there is no `==` for `L` and `L` (x == y)"],
            ),
            (
                "mod m { pub union V { a, b: i32 } } fn f(v: m::V) { x: m::V = .a; y := m::V::a; z: m::V = .{ b: 1 }; match v { .a => {}, .{ b } => { b; } } if .{ b } := &v {} &v.b; }",
                &[],
            ),
            (
                "mod m { union V { a, b: i32 } pub fn v(): V { .a } } fn f() { v := m::v(); match v { .a => {}, .{ b } => {} } w := v.b; }",
                &[
                    "`V` is private, so its variant `a` cannot be used here (a)",
                    "`V` is private, so its variant `b` cannot be used here (b)",
                    "`V` is private, so its variant `b` cannot be used here (b)",
                ],
            ),
        ],
    );
}

// rule: 9.7.3, 9.10.1, 9.10.7
#[test]
fn borrowed_payloads() {
    each(
        r#"
            struct P { x: i32, s: String }
            union S { idle, run: i32, name: String, p: P }
        "#,
        &[
            ("fn f(s: &S) { a: ?&String = &s.name; b: ?&P = &s.p; }", &[]),
            (
                "fn f(mut s: S) { a: ?&mut String = &mut s.name; if x! := &mut s.run { *x = 1; } }",
                &[],
            ),
            ("fn f(s: S) { &mut s.name; }", &["`s` is not declared `mut` (s)"]),
            (
                "fn f(s: &S) { &mut s.name; }",
                &["this is behind a `&`, so it cannot be changed (s)"],
            ),
            (
                "fn f(mut s: S) { s.run! = 2; s.p!.x += 1; s.p!.s = String::new(); }",
                &[],
            ),
            ("fn f(s: S) { s.run! = 2; }", &["`s` is not declared `mut` (s.run!)"]),
            (
                "fn f(mut s: S) { s.run = 2; s.run += 1; }",
                &[
                    "this does not say whether the variant changes: write `= .{ run: value }` for the whole union to change it, or `s.run! =` to write the payload of the active one (s.run)",
                    "this does not say whether the variant changes: write `= .{ run: value }` for the whole union to change it, or `s.run! =` to write the payload of the active one (s.run)",
                ],
            ),
            (
                "fn f(o: ?P, mut m: ?P) { a: ?&String = &o?.s; b: ?&mut i32 = &mut m?.x; c: &P = &o!; m!.x = 3; m! = .{ x: 1, s: String::new() }; }",
                &[],
            ),
            ("fn f(o: ?P) { &mut o?.x; }", &["`o` is not declared `mut` (o?.x)"]),
            ("fn f(o: ?P) { &mut o!; }", &["`o` is not declared `mut` (o!)"]),
            (
                "fn g(): ?i32 { 1 } fn f() { g()! = 1; }",
                &["this is not a place, so it cannot be assigned (g()!)"],
            ),
            (
                "fn f(s: &S, o: ?S) { a: ?&String = &(s.name); b: ??&String = &o?.name; }",
                &[],
            ),
            (
                "fn f(s: &S) { a: &?String = &s.name; }",
                &["expected `&?String`, and this is `?&String` (&s.name)"],
            ),
        ],
    );
    captures(
        "struct P { x: i32, s: String } union S { run: i32, name: String } fn take(s: String) {}",
        &[
            ("fn f(s: S) { g := || { &s.name; }; }", &["Call &s"]),
            ("fn f(mut s: S) { g := || { &mut s.name; }; }", &["CallMut &mut s"]),
            ("fn f(mut s: S) { g := || { s.run! = 1; }; }", &["CallMut &mut s"]),
            ("fn f(s: S) { g := || take(s.name!); }", &["CallOnce move s"]),
            (
                "fn f(o: ?P) { g := || o!.x; h := || { &o?.s; }; }",
                &["Call &o", "Call &o"],
            ),
            ("fn f(o: ?P) { g := || take(o!.s); }", &["CallOnce move o"]),
        ],
    );
}

// rule: 9.6.1, 9.6.2, 9.6.4, 9.6.5, 9.6.6, 9.6.7, 9.6.9, 9.6.10, 9.6.11, 8.2.1, 8.2.2
#[test]
fn coercions() {
    each(
        r#"
            trait Draw { fn draw(d: &Self); }
            struct D {}
            impl Draw for D { fn draw(d: &Self) {} }
            struct P {}
        "#,
        &[
            ("fn f(b: bool): ?i32 { if b { null } else { 1 } }", &[]),
            ("fn f(b: bool) { x := if b { null } else { 1 }; y: ?i32 = x; }", &[]),
            (
                "fn f(b: bool) { x := if b { 1 } else { null }; }",
                &["expected `<integer>`, and this is `?_` ({ null })"],
            ),
            (
                "fn f(x: ?i32) { y: ??i32 = x; z: ??i32 = 1; }",
                &["expected `??i32`, and this is `<integer>` (1)"],
            ),
            ("fn f(x: &mut i32): &i32 { x }", &[]),
            (
                "fn f(x: &i32): &mut i32 { x }",
                &["expected `&mut i32`, and this is `&i32` (x)"],
            ),
            (
                "fn f(x: &mut i32) { y: ?&i32 = x; }",
                &["expected `?&i32`, and this is `&mut i32` (x)"],
            ),
            (
                "fn f(x: &[i32; 3], y: &mut [i32; 3]) { a: &[i32] = x; b: &[i32] = y; c: &mut [i32] = y; }",
                &[],
            ),
            (
                "fn f(d: &D) { x: &any(Draw) = d; y: &mut any(Draw) = d; }",
                &["expected `&mut any(Draw)`, and this is `&D` (d)"],
            ),
            (
                "fn f(p: &P) { x: &any(Draw) = p; }",
                &["`P` does not implement `Draw` (p)"],
            ),
            (
                "fn f(d: &any(Draw, Send)) { a: &any(Draw) = d; b: &any = d; c: &any(Sync) = d; }",
                &["expected `&any(Sync)`, and this is `&any(Draw, Send)` (d)"],
            ),
            (
                "fn f(v: &List(i32), w: &mut List(i32), s: &String) { a: &[i32] = v; b: &mut [i32] = w; c: &[i32] = w; d: &str = s; e: &mut [i32] = v; }",
                &["expected `&mut [i32]`, and this is `&List(i32)` (v)"],
            ),
            (
                "fn f(v: &Box(List(i32))) { a: &[i32] = v; }",
                &["expected `&[i32]`, and this is `&Box(List(i32))` (v)"],
            ),
            (
                "fn f(x: union { a: i32, b }) { y: union { b, c: u8, a: i32 } = x; z: union { a: i64, b } = x; }",
                &["this does not become a `union { a: i64, b }`: its variant `a` holds a `i32`, and not a `i64` (x)"],
            ),
            (
                "fn f(x: &i32, y: &mut i32) { a: *i32 = x; b: *mut i32 = y; c: *mut i32 = x; }",
                &["expected `*mut i32`, and this is `&i32` (x)"],
            ),
            ("fn f(x: ?i32): i32 { x or return 0 }", &[]),
        ],
    );
}

// rule: 9.3.1, 9.3.8, 6.4.2, 13.5.2, 13.5.3
#[test]
fn operators() {
    each(
        r#"
            struct V { x: f32 }
            impl Copy for V {}
            impl Add(V) for V { const Output: type = V; fn add(a: V, b: V): V { .{ x: a.x + b.x } } }
            impl Mul(f32) for V { const Output: type = V; fn mul(a: V, b: f32): V { .{ x: a.x * b } } }
            impl Mul(V) for V { const Output: type = f32; fn mul(a: V, b: V): f32 { a.x * b.x } }
            impl MulAssign(f32) for V { fn mul_assign(a: &mut V, b: f32) { a.x *= b; } }
        "#,
        &[
            ("fn f(a: V, b: V): V { a + b }", &[]),
            ("fn f(a: V): V { a + .{ x: 1.0 } }", &[]),
            ("fn f(a: V): V { a * 2.0 }", &[]),
            ("fn f(a: V): f32 { a * a }", &[]),
            (
                "fn f(a: V): V { a * 2 }",
                &["there is no `*` for `V` and `<integer>` (a * 2)"],
            ),
            ("fn f(a: V) { a - a; }", &["there is no `-` for `V` and `V` (a - a)"]),
            (
                "fn f(mut a: V) { a *= 2.0; a += a; }",
                &["there is no `+=` for `V` and `V` (a += a)"],
            ),
            ("fn f(a: V) { a *= 2.0; }", &["`a` is not declared `mut` (a)"]),
            (
                "fn f(a: i32, b: i64) { a + b; }",
                &["there is no `+` for `i32` and `i64` (a + b)"],
            ),
            (
                "fn f(a: i32, b: &i32) { a + b; }",
                &["there is no `+` for `i32` and `&i32` (a + b)"],
            ),
            (
                "fn f(a: i32, b: u8) { a << 3; a << b; a & 1; a +% 1; a <<| 2; a <<| b; a <<| a; }",
                &["the amount of `<<|` has an unsigned type, and this is `i32` (a)"],
            ),
            (
                "fn f(a: f32) { a & 1.0; }",
                &["there is no `&` for `f32` and `<float>` (a & 1.0)"],
            ),
            (
                "fn f(a: f32) { a +% 1.0; }",
                &["there is no `+%` for `f32` and `<float>` (a +% 1.0)"],
            ),
            (
                "fn f(a: u8, b: f32) { ~a; -b; -a; }",
                &["there is no `-` for `u8` (-a)"],
            ),
            (
                "fn f(a: bool) { not a; a & a; not 1; }",
                &["expected `bool`, and this is `<integer>` (1)"],
            ),
            ("fn f(a: [i32; 2]): [i32; 4] { a ++ [1, 2] }", &[]),
            (
                "fn f(a: [i32; 2], b: [u8; 2]) { a ++ b; }",
                &["there is no `++` for `[i32; 2]` and `[u8; 2]` (a ++ b)"],
            ),
            (
                "fn f<N: usize, M: usize>(a: [i32; N], b: [i32; M]): [i32; N + M] { a ++ b }",
                &[],
            ),
        ],
    );
}

// rule: 9.4.1, 9.4.2, 9.4.3, 6.5.2, 6.5.3, 6.5.4, 5.9.7
#[test]
fn comparisons() {
    each(
        r#"
            struct P {}
        "#,
        &[
            (
                r#"fn f(a: &[i32], b: &[i32]): bool { a == b or a[..2] == b[1..] or [1, 2] < [2, 3] or .{ 1, "a" } == .{ 1, "b" } }"#,
                &[],
            ),
            ("fn f(a: P) { a == a; }", &["there is no `==` for `P` and `P` (a == a)"]),
            (
                "fn f(a: ?P) { a == a; }",
                &["there is no `==` for `?P` and `?P` (a == a)"],
            ),
            (
                "fn f(a: ?i32) { a == null; a == 1; }",
                &["there is no `==` for `?i32` and `<integer>` (a == 1)"],
            ),
            (
                "fn f(a: *i32) { a == a; a < a; }",
                &["there is no `<` for `*i32` and `*i32` (a < a)"],
            ),
            (
                "fn f(a: i32) { a == 1.0; }",
                &["there is no `==` for `i32` and `<float>` (a == 1.0)"],
            ),
            ("fn f(a: simd(f32, 4)): simd(bool, 4) { a < a }", &[]),
            (
                "fn f() { i32 == i32; }",
                &["types are compared only in code that runs at compile time (i32 == i32)"],
            ),
            (
                "fn f(x: i32) { x is type(Copy); }",
                &["types are compared only in code that runs at compile time (x is type(Copy))"],
            ),
            ("fn f(a: ?bool, b: bool): bool { a or b }", &[]),
        ],
    );
}

// rule: 9.5.2, 9.5.6, 9.5.7, 9.5.8, 9.5.9, 9.5.10, 9.5.11, 9.5.12
#[test]
fn casts() {
    each(
        r#"
            union C { red }
            union V { a, b: i32 }
            struct P {}
        "#,
        &[
            (
                "fn f(x: i32, p: P) { x as u8; x as f32; true as i32; 'a' as u8; C::red as i64; x as i32; p as P; }",
                &[],
            ),
            (
                "fn f(x: i32) { x as bool; x as char; x as C; x as *i32; }",
                &[
                    "`i32` cannot be converted to `bool` with `as` (x as bool)",
                    "`i32` cannot be converted to `char` with `as` (x as char)",
                    "`i32` cannot be converted to `C` with `as` (x as C)",
                    "`i32` cannot be converted to `*i32` with `as` (x as *i32)",
                ],
            ),
            (
                "fn f(x: u8, m: &mut i32) { x as char; m as *i32; m as *mut i32; (&x) as *mut u8; }",
                &["`&u8` cannot be converted to `*mut u8` with `as` ((&x) as *mut u8)"],
            ),
            (
                "fn f(x: *i32, y: *mut i32) { x as *u8; y as *u8; x as *mut i32; }",
                &["`*i32` cannot be converted to `*mut i32` with `as` (x as *mut i32)"],
            ),
            (
                "fn f<T>(x: *i32, y: *mut T, z: *[u8], c: C, u: union { a, b }, v: V) { x as usize; y as usize; x as u64; z as usize; u as u8; v as u8; c as u8; }",
                &[
                    "`*i32` cannot be converted to `u64` with `as` (x as u64)",
                    "`*[u8]` cannot be converted to `usize` with `as` (z as usize)",
                    "`union { a, b }` cannot be converted to `u8` with `as` (u as u8)",
                    "`V` cannot be converted to `u8` with `as` (v as u8)",
                ],
            ),
            (
                "fn f(x: simd(f32, 4)) { x as simd(i32, 4); x as simd(i32, 2); }",
                &["`simd(f32, 4)` cannot be converted to `simd(i32, 2)` with `as` (x as simd(i32, 2))"],
            ),
        ],
    );
}

// rule: 9.2.4, 9.7.1, 9.7.2, 10.2.1, 5.8.3, 5.9.8
#[test]
fn places() {
    each(
        r#"
            struct P { x: i32 }
            struct(u8) R { a: u3, b: u5 }
            const K: i32 = 1;
            static Z: i32 = 1;
        "#,
        &[
            (
                "fn f() { x := 1; x = 2; mut y := 1; y = 2; z: i32; z = 1; }",
                &["`x` is not declared `mut` (x)"],
            ),
            (
                "fn f(p: P, mut q: P) { p.x = 1; q.x = 1; r := &mut p; }",
                &["`p` is not declared `mut` (p.x)", "`p` is not declared `mut` (p)"],
            ),
            (
                "fn f(p: &mut P, q: &P) { p.x = 1; r := &mut p.x; *r = 2; q.x = 1; }",
                &["this is behind a `&`, so it cannot be changed (q.x)"],
            ),
            (
                "fn f(p: &&mut P) { p.x = 1; }",
                &["this is behind a `&`, so it cannot be changed (p.x)"],
            ),
            (
                "fn f() { K = 1; Z = 1; p := &mut Z; 1 = 2; p2 := &mut 1; }",
                &[
                    "a constant cannot be changed (K)",
                    "a static cannot be changed (Z)",
                    "a static cannot be changed (Z)",
                    "this is not a place, so it cannot be assigned (1)",
                ],
            ),
            ("fn f(a: &&&P): i32 { a.x }", &[]),
            ("fn f(p: P) { p.y; }", &["`P` has no field `y` (y)"]),
            (
                "fn f(mut r: R) { x: u3 = r.a; r.a = 7; r.a = 9; p := &r.b; }",
                &[
                    "`9` does not fit `u3` (9)",
                    "a field of a packed struct is not a place of its own, so it cannot be borrowed (&r.b)",
                ],
            ),
            (
                "fn f(mut m: simd(i32, 2)) { x: i32 = m[0]; m[1] = 2; p := &m[0]; }",
                &["a lane of a vector is not a place of its own, so it cannot be borrowed (&m[0])"],
            ),
            (
                r#"fn f() { x := *"s"; }"#,
                &["`str` has no fixed size, so it cannot be a value; borrow it (x)"],
            ),
        ],
    );
}

// rule: 9.7.4, 9.7.5, 9.7.6, 9.7.9
#[test]
fn indexing() {
    each(
        r#"
            struct Grid { v: List(i32) }
            struct At { x: usize }
            impl Index(At) for Grid { const Output: type = i32; fn index(g: &Self, i: At): &i32 { &g.v[i.x] } }
            impl IndexMut(At) for Grid { fn index_mut(g: &mut Self, i: At): &mut i32 { &mut g.v[i.x] } }
        "#,
        &[
            ("fn f(a: [i32; 3], i: i32): i32 { a[0] + a[i] }", &[]),
            (
                "fn f(a: [i32; 3], i: u8) { a[i]; }",
                &["there is no `[]` for `[i32]` and `u8` (a[i])"],
            ),
            (
                "fn f<'o>(a: &'o [i32], s: &str): &'o [i32] { b: &str = &s[1..]; &a[1..2] }",
                &[],
            ),
            ("fn f(a: &mut [i32]) { a[0] = 1; a[1] += 2; b := &mut a[..1]; }", &[]),
            ("fn f(a: [i32; 2]) { a[0] = 1; }", &["`a` is not declared `mut` (a[0])"]),
            (
                "fn f(v: &List(i32), mut w: List(i32)): i32 { w[0] = 1; w[1] += 1; v[0] }",
                &[],
            ),
            ("fn f(v: List(i32)) { v[0] = 1; }", &["`v` is not declared `mut` (v)"]),
            (
                "fn f(v: &List(i32)) { v[0] = 1; }",
                &["this is behind a `&`, so it cannot be changed (v)"],
            ),
            ("fn f(mut g: Grid) { g[.{ x: 1 }] = 2; x: i32 = g[.{ x: 2 }]; }", &[]),
            (
                "fn f(g: &Grid) { g[1]; }",
                &["there is no `[]` for `Grid` and `<integer>` (g[1])"],
            ),
            (
                "fn f(t: struct { i32, bool, u8 }) { u: struct { bool, u8 } = t[1..3]; t[2..9]; }",
                &["the bounds must be numbers from 0 to 3, in order (2..9)"],
            ),
            ("fn f(x: i32) { x[0]; }", &["`i32` cannot be indexed (x)"]),
        ],
    );
}

// rule: 7.1.1, 7.2.2, 9.8.1, 9.8.4, 9.8.5, 10.11.9
#[test]
fn calls() {
    each(
        r#"
            fn id<T>(x: T): T { x }
            fn pick<T>(a: T, b: T): T { a }
            fn two(a: i32, b: f32) {}
            fn zeros(comptime n: usize): [i32; n] { [0 ** n] }
            struct H { f: fn(i32): i32 }
        "#,
        &[
            (
                "fn f() { x: i64 = id(5); y := pick(1, 2.0); }",
                &["expected `<integer>`, and this is `<float>` (2.0)"],
            ),
            (
                "fn f() { id<i32>(5); id<i32, i32>(5); id(); }",
                &[
                    "`id` takes 1 explicit arguments, and 2 are given (id<i32, i32>(5))",
                    "this takes 1 arguments, and 0 are given (id())",
                ],
            ),
            (
                "fn f() { g := id<i32>; g(1); g(1, 2); g(true); }",
                &[
                    "this takes 1 arguments, and 2 are given (g(1, 2))",
                    "expected `i32`, and this is `bool` (true)",
                ],
            ),
            ("fn f(h: H): i32 { (h.f)(1) }", &[]),
            (
                "fn f(h: H): i32 { h.f(1) }",
                &["this takes 1 arguments, and 2 are given (h.f(1))"],
            ),
            (
                "fn f(t: struct { i32, f32 }) { two(...t); two(1, ...t); two(...1); }",
                &[
                    "this takes 2 arguments, and 3 are given (two(1, ...t))",
                    "expected `f32`, and this is `i32` (t)",
                    "`...` needs a tuple, and this is `<integer>` (1)",
                ],
            ),
            (
                "fn f() { a: [i32; 3] = zeros(3); b: [i32; 4] = zeros(3); c := zeros; }",
                &[
                    "expected `[i32; 4]`, and this is `[i32; 3]` (zeros(3))",
                    "a function with comptime parameters can only be called (zeros)",
                ],
            ),
            (
                "fn f(n: usize) { zeros(n); }",
                &["`n` is not a value known at compile time (n)"],
            ),
            (
                "fn f() { x := List::new(); }",
                &["cannot infer a type here; write it (x)"],
            ),
            ("fn f() { mut x := List::new(); x.push(1); y: List(i64) = x; }", &[]),
            ("fn f(x: i32) { x(1); }", &["`i32` cannot be called (x)"]),
            (
                "fn f(b: Box(i32)) { Drop::drop(b); }",
                &["only the compiler calls `drop`; use `core::discard` (Drop::drop(b))"],
            ),
        ],
    );
}

// rule: 9.8.2, 9.8.3, 7.2.6, 8.3.5, 8.6.2, 8.6.4
#[test]
fn methods() {
    each(
        r#"
            trait Draw { fn draw(d: &Self); fn twice(d: &Self): Self; }
            struct C { r: f32 }
            impl C { fn grow(c: &mut Self, by: f32) { c.r += by; } fn into(c: Self): f32 { c.r } fn area(c: &Self): f32 { c.r } }
            impl Draw for C { fn draw(d: &Self) { d.area(); } fn twice(d: &Self): Self { .{ r: d.r } } }
            trait A { fn name(x: &Self): i32 { 1 } }
            trait B { fn name(x: &Self): i32 { 2 } }
            impl A for i32 {}
            impl B for i32 {}
            impl A for u8 {}
            fn free(x: &i32, n: i32) {}
            fn total(xs: &[i32]): i32 { 0 }
        "#,
        &[
            ("fn f(mut c: C) { c.grow(2.0); c.area(); (&c).area(); c.into(); }", &[]),
            ("fn f(c: C) { c.grow(2.0); }", &["`c` is not declared `mut` (c)"]),
            (
                "fn f(c: &&C) { c.area(); c.grow(2.0); c.nope(); }",
                &[
                    "this is behind a `&`, so it cannot be changed (c)",
                    "`C` has no method `nope` (nope)",
                ],
            ),
            (
                "fn f(d: &any(Draw)) { d.draw(); d.twice(); }",
                &["`twice` cannot be called on a trait object: its signature names `Self` again (d.twice())"],
            ),
            (
                "fn f(d: &any(Draw)) { x: ?&C = d.cast(C); t: TypeId = d.typeid(); }",
                &[],
            ),
            ("fn f(x: i32, y: u8) { y.name(); A::name(&x); }", &[]),
            (
                "fn f(x: i32) { x.name(); }",
                &["several traits give `i32` a method `name`: `A`, `B` (name)"],
            ),
            ("fn f(x: i32) { x.free(1); }", &[]),
            ("fn f(v: List(i32)) { v.total(); v.count(); v.first(); v.len(); }", &[]),
            ("fn f(v: List(i32)) { v.hidden(); }", &["`hidden` is private (hidden)"]),
            (
                "fn f(b: Box(C)) { b.area(); b.grow(1.0); }",
                &["`b` is not declared `mut` (b)"],
            ),
            ("fn f() { x := 1; x.draw(); }", &["`i32` has no method `draw` (draw)"]),
        ],
    );
}

// rule: 7.2.3, 9.14.3, 9.14.4, 9.6.3, 10.14.4, 10.14.9
#[test]
fn closures() {
    each(
        r#"
            fn apply<A, B, F: type(fn(A): B)>(x: A, f: F): B { f(x) }
            fn double(x: i32): i32 { x * 2 }
        "#,
        &[
            (
                "fn f() { apply(1, |x| x + 1); apply(1, double); y: i64 = apply(1, |x| x * 2); }",
                &[],
            ),
            ("fn f() { d := |x| x * 2; n: i64 = d(21); }", &[]),
            (
                "fn f() { d := |x| double(x); d(1); d(true); }",
                &["expected `<integer>`, and this is `bool` (true)"],
            ),
            (
                "fn f() { d := |x| x.foo; }",
                &["the type of this must be known here; write it where the value is declared (x)"],
            ),
            (
                "fn f() { apply(1, |x, y| x); }",
                &["`<closure>` does not implement `Call(struct { <integer> })` (apply(1, |x, y| x))"],
            ),
            (
                "fn f() { g: fn(i32): i32 = |x| x + 1; n := 2; h: fn(i32): i32 = |x| x + n; }",
                &["only a closure with no captures is a function value (|x| x + n)"],
            ),
            ("fn f() { mut n := 0; mut g := || { n += 1; }; g(); }", &[]),
            (
                "fn f() { mut n := 0; g := || { n += 1; }; g(); }",
                &["`g` is not declared `mut` (g)"],
            ),
            (
                "fn f() { g := |a: i32|: i32 { if a > 0 { return 1; } 2 }; x: i32 = g(1); }",
                &[],
            ),
            (
                "fn f() { xs := [1, 2, 3]; ys: i32 = xs.iter().map(|x| *x * 2).filter(|y| *y > 2).fold(0, |a, b| a + b); }",
                &[],
            ),
            (
                "fn f() { v: List(i32) = (0..10).into_iter().map(|x| x + 1).collect(); }",
                &[],
            ),
            (
                "fn f(g: &any(fn(i32): i32)) { x: i32 = g(1); g(true); }",
                &["expected `i32`, and this is `bool` (true)"],
            ),
        ],
    );
}

// rule: 9.10.1, 9.10.2, 9.10.3, 9.10.5
#[test]
fn optionals() {
    each(
        r#"
            struct A { b: ?B }
            struct B { c: i32 }
            impl B { fn inc(b: &mut Self) { b.c += 1; } fn get(b: &Self): i32 { b.c } }
        "#,
        &[
            ("fn f(a: ?i32): i32 { a! + (a or 0) }", &[]),
            (
                "fn f(a: i32) { a!; a?.x; }",
                &["`i32` is not an optional (a)", "`i32` is not an optional (a)"],
            ),
            ("fn f(a: A): ?i32 { x: ?i32 = a.b?.c; a.b?.get() }", &[]),
            (
                "fn f(a: A, mut m: ?B) { m?.inc(); a.b?.inc(); }",
                &["`a` is not declared `mut` (a.b)"],
            ),
            (
                "fn f(x: ?String) { x?.len(); }",
                &["`String` has no method `len` (len)"],
            ),
        ],
    );
}

// rule: 9.2.6, 9.11.1, 9.11.3, 9.11.4, 9.11.7, 9.11.8, 9.11.9, 10.7.11
#[test]
fn control_flow() {
    each(
        "",
        &[
            ("fn f(): i32 { }", &["expected `i32`, and this is `void` (})"]),
            ("fn f(): i32 { return 1; }", &[]),
            ("fn f(b: bool): i32 { if b { return 1; } else { return 2; } }", &[]),
            (
                "fn f(b: bool): i32 { if b { 1 } }",
                &[
                    "expected `i32`, and this is `void` (if b { 1 })",
                    "expected `void`, and this is `<integer>` (1)",
                ],
            ),
            (
                "fn f(b: bool): i32 { if b { 1 } else { 2.0 } }",
                &["expected `i32`, and this is `<float>` (2.0)"],
            ),
            ("fn f(b: i32) { if b {} }", &["expected `bool`, and this is `i32` (b)"]),
            (
                "fn f() { x := loop { break 5; }; y: i32 = x; z: never = loop {}; }",
                &[],
            ),
            (
                "fn f(b: bool) { x: ?i32 = loop { if b { break null; } break 5; }; while b { break 5; } }",
                &["`break` with a value is only allowed in a `loop` (break 5)"],
            ),
            (
                "fn f(): i32 { return; }",
                &["expected `i32`, and this is `void` (return)"],
            ),
            (
                "fn f() { defer { return; } defer 1; errdefer 2; }",
                &[
                    "`return` cannot leave a deferred statement (return)",
                    "`errdefer` needs a function whose result implements `Try`, and `void` does not (errdefer 2;)",
                ],
            ),
            (
                "fn f(): ?i32 { errdefer |r| { s: &?i32 = r; } defer { 5 } null }",
                &["expected `void`, and this is `<integer>` (5)"],
            ),
            (
                "fn f(x: ?i32) { v! := x else { return; }; u! := x else { v; }; }",
                &["the block after `else` must leave: with `return`, `break`, `continue`, or a trap ({ v; })"],
            ),
            ("const A: i32 = return;", &["`return` outside of a function (return)"]),
            ("const A: ?i32 = try null;", &["`try` outside of a function (try null)"]),
        ],
    );
}

// rule: 9.11.5, 11.7.2
#[test]
fn loops() {
    each(
        r#"
            struct P {}
            fn take(x: i32) {}
        "#,
        &[
            (
                "fn f() { for i in 0..10 { take(i); } for i in 0..10 { s: u8 = i; } }",
                &[],
            ),
            (
                "fn f(v: List(i32), w: &mut List(i32)) { for x in &v { take(*x); } for x in w { *x = 1; } }",
                &[],
            ),
            (
                "fn f(it: RangeIter(i32), jt: &mut RangeIter(i32)) { for x in it { take(x); } for x in jt { take(x); } }",
                &[],
            ),
            ("fn f(p: P) { for x in p {} }", &["`P` cannot be iterated (p)"]),
            (
                "fn f(v: List(i32)) { for x in v {} }",
                &["`List(i32)` cannot be iterated (v)"],
            ),
            (
                "fn f(v: List(struct { i32, bool })) { for .{ a, b } in &v { c: &bool = b; } }",
                &[],
            ),
            (
                "fn f(v: [?i32; 2]) { for x! in &v {} }",
                &["the pattern does not match every value: `null` is missing (x!)"],
            ),
        ],
    );
}

// rule: 9.13.2, 9.13.3, 9.13.4
#[test]
fn errors() {
    each(
        r#"
            union Bad { io, parse: String }
            impl From(String) for Bad { fn from(s: String): Bad { .{ parse: s } } }
        "#,
        &[
            ("fn f(a: ?i32): ?i64 { x: i32 = try a; x as i64 }", &[]),
            (
                "fn f(a: Result(i32, u8)): Result(f32, u8) { x := try a; .{ ok: x as f32 } }",
                &[],
            ),
            ("fn f(a: Result(i32, String)): Result(i32, Bad) { .{ ok: try a } }", &[]),
            (
                "fn f(a: Result(i32, String)): ?i32 { try a }",
                &["`?i32` does not implement `FromResidual(String)` (try a)"],
            ),
            (
                "fn f(a: Result(i32, u8)): i32 { try a }",
                &["`i32` does not implement `FromResidual(u8)` (try a)"],
            ),
            (
                "fn f(a: Result(i32, u8)): i32 { (a catch |e| (e as i32)) + (a catch return 5) }",
                &[],
            ),
            (
                "fn f(a: Result(i32, u8)): i32 { a catch 1.5 }",
                &["expected `i32`, and this is `<float>` (1.5)"],
            ),
            ("fn f(a: i32) { try a; }", &["`i32` does not implement `Try` (a)"]),
        ],
    );
}

// rule: 9.7.7, 11.4.4
#[test]
fn ranges() {
    each(
        "",
        &[
            (
                "fn f() { a := 1..2; b: Range(u8) = 1..2; c: RangeInclusive(i32) = 1..=2; d: RangeFull = ..; e: RangeFrom(i32) = 1..; g: Range(i32) = 1..+2; }",
                &[],
            ),
            (
                "fn f() { 1..2.0; }",
                &["expected `<integer>`, and this is `<float>` (2.0)"],
            ),
        ],
    );
}

// rule: 9.11.2, 9.12.1, 9.12.3, 9.12.4, 9.12.9, 9.12.10
#[test]
fn exhaustive_matches() {
    each(
        r#"
            union C { red, green, blue }
            union S { idle, run: i32, name: String }
            const LIMIT: u8 = 10;
        "#,
        &[
            (
                "fn f(c: C) { match c { .red => {}, .green => {} } }",
                &["the `match` does not cover `.blue` (c)"],
            ),
            ("fn f(c: C) { match c { .red => {}, .green | C::blue => {} } }", &[]),
            ("fn f(s: S) { match s { .idle => {}, .run | S::name => {} } }", &[]),
            (
                "fn f(s: &S): i32 { match s { .{ run } => *run, .name => 1, .idle => 2 } }",
                &[],
            ),
            (
                "fn f(s: S) { match s { .{ idle } => { x: void = idle; }, .run => {} } }",
                &["the `match` does not cover `.name` (s)"],
            ),
            (
                "fn f(s: S) { match s { .stop => {}, C::red => {}, _ => {} } }",
                &[
                    "`S` has no variant `stop` (.stop)",
                    "expected `S`, and this is `C` (C::red)",
                ],
            ),
            (
                "const B: C = .blue; fn f(c: C) { match c { B => {}, .red | .green => {} } }",
                &[],
            ),
            ("fn f(x: u8) { match x { 0..=127 => {}, 128..=255 => {} } }", &[]),
            (
                "fn f(x: u8) { match x { 0..127 => {}, 128..=255 => {} } }",
                &["the `match` does not cover `127` (x)"],
            ),
            (
                "fn f(x: u8) { match x { LIMIT => {}, 300 => {}, _ => {} } }",
                &["`300` does not fit `u8` (300)"],
            ),
            (
                "fn f(x: ?i32) { match x { v! if v > 1 => {}, null => {} } }",
                &["the `match` does not cover `_!` (x)"],
            ),
            (
                "fn f(s: S) { match s { .idle => {}, .{ run: 1 } => {}, .{ run } => {}, S { name } => {} } }",
                &[],
            ),
            (
                "fn f(s: S) { match s { .idle => {}, .{ run: 1 } => {}, .{ name: _ } => {} } }",
                &["the `match` does not cover `.{ run: -2147483648..=0 }` (s)"],
            ),
            (
                "fn f(xs: &[i32]) { match xs { [] => {}, [x] => {}, [x, y] => {}, [x, ..rest, z] => {} } }",
                &[],
            ),
            (
                "fn f(xs: &[i32]) { match xs { [] => {}, [x, _, _, ..] => {} } }",
                &["the `match` does not cover `[_]` (xs)"],
            ),
            (
                "fn f(xs: &[bool]) { match xs { [true, ..] => {}, [.., true] => {}, [] => {} } }",
                &["the `match` does not cover `[false]` (xs)"],
            ),
            (
                "fn f(b: bool, c: bool) { match .{ b, c } { .{ true, _ } => {}, .{ _, true } => {} } }",
                &["the `match` does not cover `.{ false, false }` (.{ b, c })"],
            ),
            (
                r#"fn f(c: char) { match c { '\0'..='\u{D7FF}' => {}, '\u{E000}'..='\u{10FFFF}' => {} } }"#,
                &[],
            ),
            (
                "fn f(c: char) { match c { 'a'..='z' => {} } }",
                &[r#"the `match` does not cover `'\0'..='`'` (c)"#],
            ),
            (
                r#"fn f(s: &str) { match s { "a" => {}, "b" | "c" => {} } }"#,
                &["the `match` does not cover `_` (s)"],
            ),
            ("fn f(r: Result(i32, never)) { match r { .{ ok } => {} } }", &[]),
            ("fn f(n: never) { match n {} }", &[]),
            (
                "fn f(x: u8) { match x { 5..5 => {}, _ => {} } }",
                &["the range is empty (5..5)"],
            ),
        ],
    );
}

// rule: 9.12.16, 9.12.17
#[test]
fn comptime_patterns() {
    each(
        "union C { red, green } union S { idle, run: i32 }",
        &[
            (
                "fn f(c: C, b: bool): i32 { match c { comptime t => 1 } match b { comptime t => 1 } }",
                &[
                    "`comptime t` is not supported yet (comptime t)",
                    "`comptime t` is not supported yet (comptime t)",
                ],
            ),
            (
                "fn f(s: &S) { match s { .idle => {}, .{ comptime t: x } => { *x; } } }",
                &["`.{ comptime t: x }` is not supported yet (.{ comptime t: x })"],
            ),
            (
                "fn f(x: u8) { match x { comptime t => {} } }",
                &[
                    "a `comptime` pattern needs a `bool` or a union, and this is `u8`; match the values that are needed (comptime t)",
                ],
            ),
            (
                "fn f(s: S) { match s { comptime t => {} } }",
                &[
                    "a `comptime` pattern needs a `bool` or a union, and this is `S` with payloads; write `.{ comptime t: x }` (comptime t)",
                ],
            ),
            (
                "fn f(b: bool) { match b { .{ comptime t: x } => {} } }",
                &[
                    "a `comptime` pattern needs a `bool` or a union, and this is `bool`; write `comptime t` (.{ comptime t: x })",
                ],
            ),
        ],
    );
}

// rule: 9.11.10, 9.11.11, 9.11.12
#[test]
fn conditions() {
    each(
        "union S { idle, run: i32 }",
        &[
            (
                "fn f(o: ?i32, p: ?i32) { if a! := o, b := (a + 1), c! := p, c > b { x: i32 = c; } while a! := o, a > 1 {} }",
                &[],
            ),
            (
                "fn f(o: ?i32) { if o! := o, o {} }",
                &["expected `bool`, and this is `i32` (o)"],
            ),
            (
                "fn f(o: ?i32) { if x := o {} }",
                &["this always matches, so the body always runs; write `x!` to test for a value (x)"],
            ),
            (
                "fn f(o: &?i32) { while x := o { break; } }",
                &["this always matches, so the body always runs; write `x!` to test for a value (x)"],
            ),
            (
                "fn f(o: struct { i32, i32 }) { if .{ a, b } := o {} if a := o, true {} }",
                &["this always matches, so the body always runs (.{ a, b })"],
            ),
            (
                "fn f(s: S) { if .{ y } := s {} if .idle := s {} if .{ run } := s {} }",
                &["`S` has no variant `y` (y)"],
            ),
            (
                "fn f(b: bool): i32 { if b { 1 } else { 2 } 3 }",
                &[
                    "expected `void`, and this is `<integer>` (1)",
                    "expected `void`, and this is `<integer>` (2)",
                ],
            ),
        ],
    );
    let mut p = file("fn f(o: ?i32) { if x := o {} y: u8 = true; }");
    let severities: Vec<Severity> = p.db.diagnostics(p.app).iter().map(Diagnostic::severity).collect();
    assert_eq!(severities, [Severity::Warning, Severity::Error]);
}

// rule: 9.2.3, 9.12.5, 9.12.8, 9.12.11, 9.12.12, 9.12.13, 9.12.14, 9.12.15
#[test]
fn patterns() {
    each(
        r#"
            struct P { x: i32, y: f32 }
            struct Q { K: i32 }
            const K: i32 = 1;
        "#,
        &[
            ("fn f(p: P) { P { x, y } := p; .{ x: a, .. } := p; b: i32 = a; }", &[]),
            (
                "fn f(p: P) { P { x } := p; }",
                &["missing in this pattern: `y`; write `..` to leave fields out (P { x })"],
            ),
            ("fn f(p: P) { P { x, z, .. } := p; }", &["`P` has no field `z` (z)"]),
            (
                "fn f(p: P) { .{ x: 1, y } := p; }",
                &["the pattern does not match every value: `.{ x: -2147483648..=0, .. }` is missing (.{ x: 1, y })"],
            ),
            ("fn f(p: &P) { P { x, y } := p; a: &i32 = x; }", &[]),
            ("fn f(p: &mut P) { P { x, .. } := p; *x = 1; }", &[]),
            (
                "fn f(p: & &mut P) { P { x, .. } := *p; }",
                &["this is behind a `&`, so it cannot be changed (*p)"],
            ),
            (
                "fn f(p: & &mut P) { P { x, .. } := p; *x = 1; }",
                &["this is behind a `&`, so it cannot be changed (*x)"],
            ),
            (
                "fn f(mut v: List(&mut P), w: List(&mut P)) { P { x, .. } := v[0]; P { y, .. } := w[0]; }",
                &["`w` is not declared `mut` (w)"],
            ),
            (
                "fn f(p: &P) { P { x, mut y } := p; }",
                &["matching through a reference binds a reference, so `mut` has nothing to apply to (mut y)"],
            ),
            (
                "fn f(q: Q) { Q { K } := q; }",
                &[
                    "`K` is a constant, so this would compare with it; write `K: K` to compare, or another name to bind (K)",
                ],
            ),
            ("fn f(q: Q) { match q { Q { K: K } => {}, _ => {} } }", &[]),
            (
                "fn f(t: struct { i32, bool }) { .{ a, b } := t; .{ c } := t; .{ d, .. } := t; }",
                &["missing in this pattern: `1`; write `..` to leave fields out (.{ c })"],
            ),
            (
                "fn f(xs: [i32; 3]) { [a, b, c] := xs; [d, ..e] := xs; q: [i32; 2] = e; [g, h] := xs; }",
                &["the array has 3 elements, and the pattern lists 2 ([g, h])"],
            ),
            (
                "fn f(xs: &mut [i32]) { if [first, ..rest] := xs { *first = 1; r: &mut [i32] = rest; } }",
                &[],
            ),
            (
                "fn f(x: ?i32) { v! := x; }",
                &["the pattern does not match every value: `null` is missing (v!)"],
            ),
            (
                "fn f(x: ?i32) { if v! := x { w: i32 = v; } while mut v! := x { v = 1; break; } }",
                &[],
            ),
            (
                r#"fn f(x: i32) { match x { "a" => {}, _ => {} } }"#,
                &[r#"this pattern cannot match a `i32` ("a")"#],
            ),
            (
                "fn f(x: &?String) { match x { v! => { s: &String = v; } null => {} } }",
                &[],
            ),
            (
                "fn f(x: struct { ?i32, i32 }) { match x { .{ a!, _ } | .{ null, a } => { b: i32 = a; } } }",
                &[],
            ),
        ],
    );
}

// rule: 7.2.1, 7.4.4, 7.4.5, 6.5.5
#[test]
fn generic_bodies() {
    each(
        "",
        &[
            (
                "fn f<T>(x: T): T { x + x }",
                &["there is no `+` for `T` and `T` (x + x)"],
            ),
            ("fn f<T: type(Add(T, Output = T), Copy)>(x: T): T { x + x }", &[]),
            (
                "fn f<T: type(Add(T), Copy)>(x: T): T { x + x }",
                &["expected `T`, and this is `T::Output` (x + x)"],
            ),
            (
                "fn f<T: type(Ord)>(x: &T, y: &T): bool { *x < *y and (x == y) and T::cmp(x, y) == .less }",
                &[],
            ),
            ("fn f<T: type(Iterator)>(x: T): ?T::Item { mut x := x; x.next() }", &[]),
            (
                "fn f<I: type(Iterator)>(x: I): bool where I::Item: type(Eq) { mut x := x; x.next() == x.next() }",
                &[],
            ),
            (
                "fn f<I: type(Iterator)>(x: I): bool { mut x := x; x.next() == x.next() }",
                &["there is no `==` for `?I::Item` and `?I::Item` (x.next() == x.next())"],
            ),
            (
                "fn f<I: type(Iterator)>(x: I): ?i32 where I::Item == i32 { mut x := x; x.next() }",
                &[],
            ),
            (
                "fn g<I: type(Iterator)>(x: I) where I::Item == i32 {} fn f(a: RangeIter(i32), b: RangeIter(u8)) { g(a); g(b); }",
                &["expected `i32`, and this is `u8` (g(b))"],
            ),
            (
                "fn g<T: type(Copy)>(x: T) {} fn f<T>(x: T) { g(x); g(String::new()); }",
                &[
                    "`T` does not implement `Copy` (g(x))",
                    "`String` does not implement `Copy` (g(String::new()))",
                ],
            ),
        ],
    );
}

// rule: 8.7.1, 8.7.2, 8.7.3
#[test]
fn opaque_results() {
    each(
        "",
        &[
            (
                "fn f(): some(Iterator(Item = i32)) { (0..3).into_iter().map(|x| x + 1) } fn g() { mut it := f(); x: ?i32 = it.next(); it.foo(); }",
                &["`some(...) from f` has no method `foo` (foo)"],
            ),
            (
                "fn f(b: bool): some(Iterator(Item = i32)) { if b { return (0..3).into_iter(); } (0..3).into_iter().map(|x| x + 1) }",
                &[
                    "expected `RangeIter(i32)`, and this is `Mapped(RangeIter(<integer>), <closure>)` ((0..3).into_iter().map(|x| x + 1))",
                ],
            ),
            (
                "fn f(): some(Copy) { String::new() }",
                &["`String` does not implement `Copy` (f)"],
            ),
        ],
    );
}

// rule: 6.1.2, 9.8.2, 4.3.1
#[test]
fn paths() {
    each(
        r#"
            mod m {
             pub struct S { pub a: i32, b: i32 }
             impl S { pub const K: i32 = 3; pub fn new(): S { .{ a: 1, b: 2 } } fn hid(s: &Self) {} fn assoc() {} }
             pub trait T { fn hey(x: &Self) {} }
             impl T for i32 {}
            }
            use m::S;
            trait Z { const N: usize; fn zero(): Self; }
            impl Z for i32 { const N: usize = 4; fn zero(): i32 { 0 } }
        "#,
        &[
            (
                "fn f() { s := S::new(); s.a; s.b; s.hid(); S::assoc(); S::nope(); x: i32 = S::K; }",
                &[
                    "the field `b` of `S` is private (b)",
                    "`hid` is private (hid)",
                    "`assoc` is private (S::assoc)",
                    "`S` has no associated item `nope` (S::nope)",
                ],
            ),
            (
                "fn f() { t := S { a: 1, b: 2 }; u := S { a: 1 }; S { a, .. } := S::new(); S { b, .. } := S::new(); }",
                &[
                    "the field `b` of `S` is private (b)",
                    "the field `b` of `S` is private (S { a: 1 })",
                    "the field `b` of `S` is private (b)",
                ],
            ),
            (
                "fn f(x: i32) { x.hey(); m::T::hey(&x); }",
                &["`i32` has no method `hey` (hey)"],
            ),
            (
                "fn f() { i32::zero(); n: usize = i32::N; y: i32 = Z::zero(); m := (i32 as Z)::N; (u8 as Z)::zero(); Z::nope(); }",
                &[
                    "`u8` does not implement `Z` ((u8 as Z)::zero())",
                    "`Z` has no associated item `nope` (Z::nope)",
                ],
            ),
            ("fn f<T: type(Z)>(): usize { y: T = T::zero(); T::N }", &[]),
            (
                "fn f() { x: List(i32) = List::new(); y: Range(i32) = Range { start: 0, end: 1 }; S; }",
                &["`S` is not a value (S)"],
            ),
        ],
    );
}

// rule: 7.6.6, 7.6.7, 5.6.1, 7.4.3
#[test]
fn constants() {
    each(
        r#"
            const A = 5;
            const B = A + 1;
            const G = "s";
            const Mk(T: type): ?T = null;
            fn even<N: usize>(x: [u8; N]) where N % 2 == 0 {}
        "#,
        &[
            (
                "fn f() { x: i32 = B; y: &str = G; z: u8 = B; }",
                &["expected `u8`, and this is `i32` (B)"],
            ),
            ("const C: u8 = 300;", &["`300` is not a value of `u8` (300)"]),
            ("const C: u8 = A;", &["expected `u8`, and this is `i32` (A)"]),
            ("const E = F; const F = E;", &["`E` depends on itself (E)"]),
            ("static C: [u8; 2] = [1, 400];", &["`400` does not fit `u8` (400)"]),
            ("fn f() { x: ?i32 = Mk(i32); Mk; }", &["`Mk` is not a value (Mk)"]),
            (
                "fn f() { even([1, 2]); } fn g<N: usize>(x: [u8; N]) { even(x); }",
                &["`where N % 2 == 0` is not supported yet (even([1, 2]))"],
            ),
            (
                "fn f() { x := i32; y := type(Copy); comptime if true {} z: i32 = comptime 1 + 2; comptime { return; }; }",
                &[
                    "`i32` is not a value (i32)",
                    "`type(Copy)` is not a value (type(Copy))",
                    "`comptime if` is not supported yet (comptime if true {})",
                    "`return` outside of a function (return)",
                ],
            ),
        ],
    );
}

// rule: 10.21.1, 10.21.2, 10.17.10, 10.17.15
#[test]
fn unsafe_code() {
    each(
        r#"
            unsafe fn d() {}
            extern "C" fn puts(s: *u8): i32;
            raw union W { bits: u32, flag: bool }
            struct P { x: i32 }
        "#,
        &[
            (
                "fn f() { d(); unsafe { d(); } g := d; g(); p: fn() = d; }",
                &[
                    "a call of an `unsafe` function needs an `unsafe` block (d())",
                    "a call of an `unsafe` function needs an `unsafe` block (g())",
                    "expected `fn(): void`, and this is `unsafe fn(): void` (d)",
                ],
            ),
            (
                "fn f(s: *u8) { puts(s); unsafe { puts(s); } }",
                &["a call of an `unsafe` function needs an `unsafe` block (puts(s))"],
            ),
            (
                "fn f(p: *P, q: *mut P) { p.x; (*p).x; unsafe { (*p).x; (*q).x = 1; (*p).x = 1; } }",
                &[
                    "`*P` has no field `x` (x)",
                    "a dereference of a raw pointer needs an `unsafe` block (*p)",
                    "this is behind a `&`, so it cannot be changed ((*p).x)",
                ],
            ),
            (
                "fn f(mut w: W) { w.bits; w.flag; w.flag = true; unsafe { w.flag; } p := &w.bits; q := &w.flag; }",
                &[
                    "reading or borrowing a field of a raw union whose type is not `Bits` needs an `unsafe` block (w.flag)",
                    "reading or borrowing a field of a raw union whose type is not `Bits` needs an `unsafe` block (w.flag)",
                ],
            ),
            (
                "fn f(w: W) { match w { .{ bits } => {} } }",
                &["this pattern cannot match a `W` (.{ bits })"],
            ),
            (
                "fn f() { @bitcast(f32, 1 as u32); @bitcast(bool, 1 as u8); unsafe { @bitcast(bool, 1 as u8); } }",
                &[
                    "`@bitcast` between types that are not both `Bits` needs an `unsafe` block (@bitcast(bool, 1 as u8))",
                ],
            ),
        ],
    );
}

// rule: 10.12.2, 10.12.3
#[test]
fn views() {
    each(
        r#"
            struct Phys { bodies: List(i32), g: f32 }
            struct World { hud: i32, players: List(i32), physics: Phys }
            fn step(w: &mut World::{players, physics.bodies}) { w.players.push(1); w.physics.bodies.push(2); }
        "#,
        &[
            ("fn f(w: &mut World) { step(w); h := &w.hud; }", &[]),
            (
                "fn f(w: &World) { step(w); }",
                &["expected `&mut World::{players, physics.bodies}`, and this is `&World` (w)"],
            ),
            (
                "fn f(w: &mut World::{players}) { w.hud; step(w); }",
                &[
                    "`World::{players}` has no field `hud` (hud)",
                    "expected `&mut World::{players, physics.bodies}`, and this is `&mut World::{players}` (w)",
                ],
            ),
            (
                "fn f(w: &mut World::{physics.bodies}) { w.physics.g; x := w.physics; }",
                &[
                    "`Phys::{bodies}` has no field `g` (g)",
                    "`Phys::{bodies}` has no fixed size, so it cannot be a value; borrow it (x)",
                ],
            ),
            (
                "fn f(w: &World::{hud}): &World { w }",
                &["expected `&World`, and this is `&World::{hud}` (w)"],
            ),
        ],
    );
}

// rule: 7.5.3, 7.7.9, 14.8
#[test]
fn not_supported_yet() {
    each(
        "",
        &[
            (
                "fn f<T>(x: T) { @typeinfo(T); comptime for i in 0..3 {} }",
                &[
                    "`@typeinfo(T)` is not supported yet (@typeinfo(T))",
                    "`comptime for` is not supported yet (comptime for i in 0..3 {})",
                ],
            ),
            (
                "fn f() { asm x86_64 { nop; } }",
                &["`asm` is not supported yet (asm x86_64 { nop; })"],
            ),
        ],
    );
}

// rule: 9.8.1
#[test]
fn mistakes_are_reported_once() {
    each(
        "",
        &[
            (
                "fn f() { x := missing(1).foo + 2; y: i32 = x; x.bar(|a| a.b); z := .{ q: 1 }; }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            (
                "fn f(x: Missing) { x.y; x.z(); x + 1; for a in x {} match x { .red => {} } }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
        ],
    );
}
