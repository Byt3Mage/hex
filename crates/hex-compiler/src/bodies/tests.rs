//! Tests of the types in bodies. A test names the rules it covers in a
//! `// rule: <id>` comment, after the language definition.

use std::path::Path;

use crate::{
    bodies::{
        BodyErrorKind,
        tree::{Body, CaptureMode, Coercion, Kind, Node, Step},
    },
    db::Db,
    diagnostics::{Diagnostic, DiagnosticKind, Severity},
    library,
    mir::lower::tests::check_all,
    resolve::{DefId, DefKind, PackageId},
    samples,
    source::MemoryFileSystem,
    target::{Arch, Os, Target},
    types::{
        closures::CallKind,
        ty::{Arg, TyId, TyKind},
    },
};

/// What the tests use beside `core`, as `base` has it. It is added to the root of
/// `core`, so that every test sees it.
const MORE: &str = r#"
pub struct List(T: type(Sized)) { data: *mut T, room: usize, used: usize }
impl<T> List(T) {
    pub fn new(): List(T) { List { data: ptr::dangling(), room: 0, used: 0 } }
    pub fn push(v: &mut List(T), x: T) {
        if v.used == v.room { v.grow(); }
        unsafe { ptr::write(ptr::offset_mut(v.data, v.used as isize), x); }
        v.used += 1;
    }
    pub fn pop(v: &mut List(T)): ?T {
        if v.used == 0 { return .none; }
        v.used -= 1;
        unsafe { ptr::read(ptr::offset(v.data, v.used as isize)) }
    }
    pub fn count(v: &Self): usize { v.used }
    pub fn into_iter(v: Self): ListIter(T) { ListIter { v } }
    fn hidden(v: &Self) {}
    fn grow(v: &mut Self) {
        room := if v.room == 0 { 4 } else { v.room * 2 };
        if sizeof(T) > 0 {
            old := v.data as *mut u8;
            to := Layout::array<T>(room) catch package::trap::panic_with("no value");
            made := unsafe {
                if v.room == 0 { Global {}.alloc(to) } else { Global {}.resize(old, (Layout::array<T>(v.room) catch package::trap::panic_with("no value")), to) }
            };
            match made {
                block! => v.data = block as *mut T,
                .none => trap::out_of_memory(),
            }
        }
        v.room = room;
    }
}
impl<T: type(Sized)> Drop for List(T) {
    fn drop(x: &mut List(T)) {
        for i in 0..x.used {
            unsafe { discard(ptr::read(ptr::offset(x.data, i as isize))); }
        }
        if x.room > 0 and sizeof(T) > 0 {
            unsafe { Global {}.free(x.data as *mut u8, (Layout::array<T>(x.room) catch package::trap::panic_with("no value"))); }
        }
    }
}
impl<T> Default for List(T) { fn default(): Self { List::new() } }
impl<T> Collect(T) for List(T) { fn add(c: &mut Self, x: T) { c.push(x); } }
impl<T> Deref for List(T) { const Target: type = [T]; fn deref(x: &Self): &[T] { unsafe { &*ptr::slice(x.data, x.used) } } }
impl<T> DerefMut for List(T) { fn deref_mut(x: &mut Self): &mut [T] { unsafe { &mut *ptr::slice_mut(x.data, x.used) } } }
impl<T: type(Clone)> Clone for List(T) {
    fn clone(x: &Self): Self {
        mut out := List::new();
        for item in x.iter() { out.push(T::clone(item)); }
        out
    }
}
pub struct ListIter(T: type) { v: List(T) }
impl<T> Iterator for ListIter(T) { const Item: type = T; fn next(it: &mut Self): ?T { it.v.pop() } }

pub struct String { bytes: List(u8) }
impl Deref for String { const Target: type = str; fn deref(x: &Self): &str { unsafe { bitcast(&str, &x.bytes[..]) } } }
impl String { pub fn new(): String { String { bytes: List::new() } } }
impl Write for String {
    fn write_str(w: &mut Self, s: &str): void!WriteError {
        for byte in s.as_bytes().iter() { w.bytes.push(*byte); }
        .{ ok: {} }
    }
}

/// As `heap` of a C library
pub mod heap {
    use package::ptr;
    pub fn alloc(size: usize, align: usize): ?*mut u8 { Global {}.alloc(Layout::new(size, align) catch package::trap::panic_with("no value")) }
    pub unsafe fn free(block: *mut u8, size: usize, align: usize) {
        unsafe { Global {}.free(block, (Layout::new(size, align) catch package::trap::panic_with("no value"))) }
    }
}
pub use package::cell::UnsafeCell;
impl<T> [T] { pub fn first(s: &[T]): ?&T { match s { [x, ..] => x, [] => .none } } }
pub fn larger<T: type(Ord)>(a: T, b: T): T { if a < b { b } else { a } }

pub struct Rc(T: type) { ptr: *T }
impl<T> Rc(T) { pub fn new(x: T): Rc(T) { Rc { ptr: ptr::into_raw(alloc(x)) } } }
impl<T> Deref for Rc(T) { const Target: type = T; fn deref(x: &Self): &T { unsafe { &*x.ptr } } }

pub fn owned<T>(x: T): *own T { alloc(x) }
#[builtin] pub fn trap(): never { package::trap::panic_with("trap") }
"#;

pub(crate) struct Program {
    pub db: Db,
    pub app: PackageId,
}

pub(crate) fn file(text: &str) -> Program {
    files(&[("app.hxl", text)])
}

pub(crate) fn file_for(target: Target, text: &str) -> Program {
    files_for(target, &[("app.hxl", text)])
}

/// A program of several files, the first of which is its root.
fn files(files: &[(&str, &str)]) -> Program {
    files_for(Target::HOST, files)
}

fn files_for(target: Target, files: &[(&str, &str)]) -> Program {
    let mut fs = MemoryFileSystem::new();
    for &(path, text) in files {
        fs.insert(path, text);
    }
    let mut core = library::CORE.to_vec();
    let root = format!("{}{MORE}", core[0].1);
    core[0].1 = &root;
    let mut db = Db::new(Box::new(fs), &core, target);
    let app = db.add_package("app", "app.hxl").expect("a new name");
    Program { db, app }
}

impl Program {
    /// Every error, as `message (source text)`.
    pub fn errors(&mut self, package: PackageId) -> Vec<String> {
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
        if errors.is_empty() {
            let app = p.app;
            check_all(&mut p, app);
        }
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
                TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => same(db, "deref", to, expr.ty),
                _ => same(db, "deref of", ty(*inner), expr.ty),
            },
            Kind::Assign { place, value } => same(db, "assign", ty(*value), ty(*place)),
            Kind::Local(local) => same(db, "local", body.locals[local.index()].ty, expr.ty),
            Kind::Coerce { how: Coercion::Success, value } | Kind::Failure(value) => {
                let is_failure = matches!(expr.kind, Kind::Failure(_));
                let (whole, part) = match is_failure {
                    true => (ty(*value), expr.ty),
                    false => (expr.ty, ty(*value)),
                };
                let TyKind::Named { args, .. } = db.types.kind(whole) else { panic!("not a `?T` or a `T!E`") };
                if let Arg::Ty(own) = db.types.at(args, usize::from(is_failure)) {
                    same(db, "success or failure", part, own);
                }
            }
            Kind::Try { value, failure } => {
                same(db, "failure", ty(*failure), body.result);
                let TyKind::Named { args, .. } = db.types.kind(ty(*value)) else { panic!("not a `?T` or a `T!E`") };
                if let Arg::Ty(own) = db.types.at(args, 0) {
                    same(db, "try", expr.ty, own);
                }
            }
            Kind::Catch { handler, .. } => same(db, "catch", ty(*handler), expr.ty),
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
                    let TyKind::Named { args, .. } = db.types.kind(expr.ty) else { panic!("not a `?T`") };
                    if let Arg::Ty(is) = db.types.at(args, 0) {
                        same(db, "payload", own, is);
                    }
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
impl Eq for Vec2 { fn eq(a: &Self, b: &Self): bool { a.x == b.x and a.y == b.y } }
struct Entity { pos: Vec2, vel: Vec2, hp: i32, tag: ?i32, state: State }
union State { idle, chase: Vec2, dead: i32 }
struct World { entities: List(Entity), score: i32, time: f32 }
impl World {
    fn new(): Self { World { entities: List::new(), score: 0, time: 0.0 } }
    fn step(w: &mut Self, dt: f32) {
        w.time += dt;
        for e in w.entities.iter_mut() {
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
        for e in w.entities.iter() { if (e.tag catch 0) == tag { return e; } }
        .none
    }
    fn best(w: &Self): ?i32 {
        first := try w.entities.first();
        mut best := first.hp;
        for e in w.entities.iter() { best = larger(best, e.hp); }
        best
    }
}
fn main() {
    mut world := World::new();
    world.entities.push(.{ pos: .{ x: 0.0, y: 1.0 }, vel: .{ x: 1.0, y: 1.0 }, hp: 10, tag: 3, state: .idle });
    world.step(0.16);
    x := world.find(3)?.hp catch 0;
    y: i32 = x + (world.best() catch 1);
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
impl<T: type(Shape)> Drawn for Rc(T) { fn draw(s: &Self, depth: i32) { s.name(); s.area(); } }
fn total<S: type(Shape)>(xs: &[S]): f32 { mut t := 0.0; for x in xs.iter() { t += x.area(); } t }
fn sides<A: type(Shape), B: type(Shape)>(a: &A, b: &B): i32 { A::SIDES + B::SIDES }
fn f() {
    b := Rc::new(Sq { a: 2.0 }); b.draw(1);
    t := total(&[Ci { r: 1.0 }, Ci { r: 2.0 }]) + total<Sq>(&[]);
    n := sides(&Sq { a: 1.0 }, &Ci { r: 1.0 });
    objs: [&any(Drawn); 2] = [&b, &Rc::new(Ci { r: 1.0 })];
    for o in objs.iter() { o.draw(2); }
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
    sorted := |a: &i32| a.cmp(&1);
    k := (|a, b| a + b)(1, 2.0 as i32);
}

//# a list of nodes
struct Node(T: type) { value: T, next: ?*own Node(T) }
impl<T: type(Copy, Ord)> Node(T) {
    fn max(n: &Self): T { match &n.next { rest! => larger(n.value, rest.max()), .none => n.value } }
    fn depth(n: &Self): usize { match &n.next { rest! => 1 + rest.depth(), .none => 1 } }
    fn push(n: &mut Self, x: T) { match &mut n.next { rest! => rest.push(x), .none => {} } n.next = owned(Node { value: x, next: .none }); }
}
fn f(): i32 { mut n := Node { value: 1, next: .none }; n.push(5); n.max() + (n.depth() as i32) }

//# an expression evaluator
union Expr { num: i32, add: struct { *own Expr, *own Expr }, neg: *own Expr }
union Bad { overflow, parse: String }
fn eval(e: &Expr): i32!Bad {
    match e {
        .{ num } => *num,
        .{ add: .{ a, b } } => { x := try eval(&**a); y := try eval(&**b); x + y }
        .{ neg } => -(try eval(&**neg)),
    }
}
fn read(): i32!String { .{ err: String::new() } }
fn both(): i32!Bad { errdefer |r| { s: &(i32!Bad) = r; } b := read() catch |s| return .{ err: .{ parse: s } }; b + try eval(&.{ num: b }) }

//# sorting and grids
fn swap<T: type(Sized)>(a: &mut T, b: &mut T) { t := replace(a, replace(b, loop {})); }
fn bubble<T: type(Ord, Copy)>(xs: &mut [T]) {
    mut done := false;
    while not done {
        done = true;
        for i in 1..xs.len() {
            if xs[i] < xs[i - 1] { t := xs[i]; xs[i] = xs[i - 1]; xs[i - 1] = t; done = false; }
        }
    }
}
fn grid<W: usize, H: usize>(g: &[[u8; W]; H]): usize { mut n := 0; for row in g.iter() { for c in row.iter() { if *c != 0 { n += 1; } } } n }
fn f() { mut a := [3, 1, 2]; bubble(&mut a); mut l: List(u8) = List::new(); bubble(&mut l); grid(&[[1, 2], [3, 4], [0, 0]]); c := [1 as i32 ** 2]; }

//# nested optionals and arrays
fn f(x: ?&mut i32, y: ??i32) { if p! := x { *p = 1; } match y { .none => {}, .none! => {}, v!! => { z: i32 = v; } } a := [[1, 2], [3, 4]]; b: i64 = a[0][1]; }

//# literals with no type expected
fn f() { p := .{ 1, 2.0 }; .{ a, b } := p; q := .{ ...p, "x" }; s: &str = q.2; mut m := .{ x: 1, y: 2 }; m.x += 1; take(m); n: ?P = .{ x: 1, y: 2 }; c := .{}; e(c); }
struct P { x: i64, y: i64 } fn take(p: struct { x: i64, y: i64 }) {} fn e(e: struct {}) {}

//# comparisons
fn f(a: &[i32], b: &[i32]): bool { a == b or a[..2] == b[1..] or [1, 2] < [2, 3] or .{ 1, "a" } == .{ 1, "b" } }

//# associated items and vectors
trait Z { const N: usize; fn zero(): Self; fn name(x: &Self): i32 { 1 } } impl Z for i32 { const N: usize = 4; fn zero(): i32 { 0 } }
fn f(x: i32) { i32::zero(); n: usize = i32::N; y: i32 = Z::zero(); x.name(); Z::name(&x); (i32 as Z)::N; g := i32::zero; h := Z::name; h(&x); }
fn g<T: type(Z)>(x: T): usize { y: T = T::zero(); x.name(); T::N }
struct R(I: type) { it: I } impl<I: type(Iterator)> R(I) where I::Item: type(Ord, Copy) { fn go(r: &mut Self): ?I::Item { a := try r.it.next(); b := try r.it.next(); if a < b { a } else { b } } }
fn k(a: simd(f32, 4), mut m: simd(i32, 2)): core::vector::Mask(f32, 4) { m[1] = 2; m[0] += 1; v: simd(f32, 4) = .{ 1.0, 2.0, 3.0, 4.0 }; c := a as simd(i32, 4); a < v }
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

/// The bodies of the samples of the language definition are right, as far as
/// names that a sample leaves out let that be told.
#[test]
fn the_samples_of_the_definition() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../hex-syntax/conformance");
    // The body of a function that shows its signature alone, or the function
    // around statements.
    let is_left_out = |kind: &BodyErrorKind| match kind {
        BodyErrorKind::Mismatch { found: ty, .. } | BodyErrorKind::TryReturn { ret: ty, .. } => ty == "void",
        _ => false,
    };
    let mut wrong = Vec::new();
    for name in ["definition.md", "core.md"] {
        let document = std::fs::read_to_string(dir.join(name)).expect("a readable document");
        for sample in samples::samples(&document) {
            let is_parsed =
                |error: &Diagnostic| !matches!(error.kind, DiagnosticKind::Lex(_) | DiagnosticKind::Parse(_));
            let mut read = samples::forms(&sample.text).into_iter().map(|form| {
                let mut p = file(&form);
                p.db.diagnostics(p.app)
            });
            let Some(found) = read.find(|errors| errors.iter().all(is_parsed)) else { continue };
            for error in &found {
                // What takes the interpreter is no mistake, nor is what `core`
                // has and the one of these tests does not.
                if let DiagnosticKind::Body(kind) = &error.kind
                    && !matches!(
                        kind,
                        BodyErrorKind::NotYet { .. }
                            | BodyErrorKind::NoMethod { .. }
                            | BodyErrorKind::NoAssocItem { .. }
                    )
                    && !is_left_out(kind)
                {
                    wrong.push(format!("{name}:{} ({}): {kind}", sample.line, sample.section));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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
            struct D { name: String, n: i32 }
            impl Drop for D { fn drop(d: &mut D) {} }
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
                "fn f(w: W) { g := || match w.at { v! => v, .none => 0 }; }",
                &["Call &w.3"],
            ),
            (
                "fn f(x: ?String) { g := || match x { v! => take(v), .none => {} }; }",
                &["CallOnce move x"],
            ),
            (
                "fn f(x: ?String) { g := || match &x { v! => v.len(), .none => 0 }; }",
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
            ("fn f(d: D) { g := move || { d.name.len(); }; }", &["Call move d"]),
            ("fn f(d: D) { g := move || d.n; }", &["Call move d.1"]),
            ("fn f(b: *own W) { g := || b.score; }", &["Call &(*b).1"]),
            (
                "fn f(mut b: *own W) { g := || { b.score = 1; }; }",
                &["CallMut &mut (*b).1"],
            ),
            ("fn f(b: *own W) { g := || take(b.name); }", &["CallOnce move b"]),
            ("fn f(b: *own W) { g := move || b.score; }", &["Call move b"]),
            ("fn f(w: W) { g := || { _ := w; }; }", &["Call &w"]),
            (
                "fn f(a: i32!String, b: i32!String) { g := || a catch 0; h := || (b catch @panic(\"no value\")); }",
                &["CallOnce move a", "CallOnce move b"],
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
                &["`<closure>` does not implement `Call(struct {})` (call(|| { n += 1; }))"],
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
        Kind::Try { value, failure } => format!("(try {} else {})", of(*value), of(*failure)),
        Kind::Catch { value, handler, .. } => format!("({} catch {})", of(*value), of(*handler)),
        Kind::Failure(value) => format!("error({})", of(*value)),
        Kind::Static(def) => db.name_of(*def),
        Kind::Fn(_) => "fn".to_string(),
        Kind::Closure(_) => "closure".to_string(),
        Kind::Union { variant, payload: Some(payload) } => format!(".{{{variant}: {}}}", of(*payload)),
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
            impl Add(P) for P { const Output: type = P; fn add(a: P, b: P): P { a } }
            fn len(xs: &[i32]): usize { 0 }
            fn change(x: &mut i32) {}
        "#,
        &[
            ("fn f(x: i32): ?i32 { x }", "Success(x)"),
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
            ("fn f(mut a: P, b: P) { a += b }", "add(a, b)"),
            ("fn f(mut a: i32) { a += 1 }", "op(a, 1)"),
            ("fn f(v: &List(P)): i32 { v[1].x }", "*Deref::deref(&*v)[1].0"),
            (
                "fn f(mut v: List(P)) { v[1].x = 2 }",
                "*DerefMut::deref_mut(&mut v)[1].0 = 2",
            ),
            ("fn f(v: [i32; 2], i: i32): i32 { v[i] }", "v[slice::position(i)]"),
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
            ("fn f() { a: [?i32; 2] = [1, .none]; b: [i64; 3] = [0 ** 3]; }", &[]),
            (
                "fn f() { a := [String::new() ** 3]; }",
                &["`[x ** N]` copies `x`, and `String` does not implement `Copy` (String::new())"],
            ),
            (
                "fn f(): [List(i32); 3] { [List::new() ** 3] }",
                &[
                    "`[x ** N]` copies `x`, and `List(i32)` does not implement `Copy`; where the type of the array is expected, `.{ ... }` gives each element its default (List::new())",
                ],
            ),
            ("fn f(): [List(i32); 3] { .{ ... } }", &[]),
            // What is expected of a call tells its arguments, through a `?` too.
            ("fn f(): ?*own [?i32; 4] { alloc(.{ ... }) }", &[]),
            ("fn f(): (*own ?i32)!i32 { alloc(.none) }", &[]),
            (
                "fn f() { mut l: List(?*own ?i32) = List::new(); l.push(alloc(.none)); }",
                &[],
            ),
            (
                "fn f(): ?*own i32 { alloc(1.5) }",
                &["expected `?*own i32`, and this is `*own <float>` (alloc(1.5))"],
            ),
            (
                "fn f<T: type(Default), N: usize>(): *own [T; N] { alloc(.{ ... }) }",
                &[],
            ),
        ],
    );
}

// rule: 9.6.10, 9.9.1, 9.9.2, 9.9.3, 9.9.4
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
            ("fn f(): f64 { p := .{ x: 1, y: 2.0 }; p.y }", &[]),
            (
                "fn f() { p := .{ x: 1, y: 2.0 }; g(p); } fn g(p: P) {}",
                &[
                    "expected `P`, and this is `struct { x: <integer>, y: <float> }`, the type that its literal gave `p`; declare it as `p: P = .{ … }` (p)",
                ],
            ),
            (
                "fn f() { mut p := .{ x: 1, y: 2.0 }; g(&mut p); } fn g(p: &mut P) {}",
                &[
                    "expected `&mut P`, and this is `&mut struct { x: <integer>, y: <float> }`, the type that its literal gave `p`; declare it as `p: P = .{ … }` (&mut p)",
                ],
            ),
            // One that could be no `P` is not said to be one.
            (
                "fn f() { p := .{ x: 1, z: 2 }; g(p); } fn g(p: P) {}",
                &["expected `P`, and this is `struct { x: <integer>, z: <integer> }` (p)"],
            ),
            (
                "fn f() { a: struct {} = .{}; b := .{}; c: i32 = b; }",
                &["expected `i32`, and this is `struct {}` (b)"],
            ),
            (
                "fn f(a: i32) { p := .{ a, b: 1, b: 2, 3 }; q: struct { a: i32, b: i32 } = .{ b: 1, a }; }",
                &[
                    "the field `b` is given twice (b)",
                    "this has no name, and other fields of the literal have one (3)",
                ],
            ),
            // The first that has a type sets what is expected of the rest.
            (
                "fn f(c: bool, p: P, q: P, r: P) { a := [p, .{ x: 1, y: 2.0 }]; b := if c { q } else { .{ x: 1, y: 2.0 } }; \
                 d := match c { true => r, _ => .{ x: 1, y: 2.0 } }; }",
                &[],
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
            struct P { x: i32, y: f32 }
            impl Default for P { fn default(): P { .{ x: 0, y: 0.0 } } }
            struct N { x: i32, s: String }
            union S { idle, run: i32 }
            impl Default for S { fn default(): S { .idle } }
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
            (
                "fn f() { p := .{ y: 1.0, ... }; }",
                &["`...` takes fields of the type that is expected, and nothing here says which type that is (...)"],
            ),
            (
                "fn f(a: P) { p := .{ y: 1.0, ...a }; }",
                &["`...` takes fields of the type that is expected, and nothing here says which type that is (...a)"],
            ),
            ("fn f(): G(i32) { a: G(i32) = .{ a: 1, b: 2 }; .{ b: 3, ...a } }", &[]),
            (
                "fn f() { p := .{ ... }; }",
                &["`...` takes fields of the type that is expected, and nothing here says which type that is (...)"],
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
        "struct P { x: i32, y: i32, z: i32 } struct D { x: i32, y: i32 } impl Default for D { fn default(): D { .{ x: 0, y: 0 } } }",
        &[
            ("fn f(p: P): P { .{ z: 1, x: 2, ...p } }", "{2: 1, 0: 2, ...p}"),
            ("fn f(): D { .{ y: 1, ... } }", "{1: 1, ...Default::default()}"),
            ("fn f(): D { .{ ... } }", "Default::default()"),
            ("fn f(): ?D { .{ ... } }", "Default::default()"),
            ("fn f(): ?D { D { ... } }", "Success({, ...Default::default()})"),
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
                "fn f() { a: [?i32; 2] = .{ 1, .none }; b: [[u8; 2]; 1] = .{ .{ 1, 2 } }; }",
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

// rule: 2.3.12
#[test]
fn byte_literals() {
    each(
        "",
        &[
            (
                "fn f(x: u8): i32 { match x { b',' => 1, b'0'..=b'9' => 2, _ => 3 } }",
                &[],
            ),
            ("fn f() { x := b'a'; y: u8 = x; z: char = b'a' as char; }", &[]),
            ("fn f(xs: &[i32]): i32 { xs[b'a'] }", &[]),
            (
                "fn f() { x: char = b'a'; }",
                &["expected `char`, and this is `u8` (b'a')"],
            ),
            (
                "fn f(x: char) { match x { b'a' => {}, _ => {} } }",
                &["this pattern cannot match a `char` (b'a')"],
            ),
            (
                "fn f(x: u8) { match x { b'a' => {}, 97 => {}, _ => {} } }",
                &["the arms before this one match everything that it does, so it never runs (97)"],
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
            (
                "fn f(c: C): bool { c == .red } fn g(s: S): bool { s == .idle }",
                &[
                    "there is no `==` for `C` and `C`; `@tag(x) == .red` compares only the variant (c == .red)",
                    "there is no `==` for `S` and `S`; `@tag(x) == .idle` compares only the variant (s == .idle)",
                ],
            ),
            (
                "impl Eq for C { fn eq(a: &C, b: &C): bool { @tag(a) == @tag(b) } } fn f(c: C): bool { c == .red and C::green == c }",
                &[],
            ),
            ("fn f(s: &S): ?i32 { s.run }", &[]),
            (
                "fn f(s: &S, c: C) { n: union { idle, run, name } = @tag(s); t: &str = @tagname(s); u: &str = @tagname(c); d: union { red, green } = @tag(@tag(c)); @tag(1 as u8); }",
                &["`@tag` needs a union with a tag, and this is `u8` (1 as u8)"],
            ),
            ("fn f(s: &S): bool { @tag(s) == .idle and @tag(s) != .name }", &[]),
            (
                "union T(A: type) { none, some_of: A } impl<A> T(A) { fn some_of(x: A): Self { .{ some_of: x } } } fn f() { a: T(u8) = T::none; b := T::some_of(1 as u8); c: T(u8) = b; }",
                &[],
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
                "fn f(mut s: S) { if n! := &mut s.run { *n = 2; } if p! := &mut s.p { p.x += 1; p.s = String::new(); } }",
                &[],
            ),
            (
                "fn f(mut s: S) { s.run = 2; s.run += 1; }",
                &[
                    "this does not say whether the variant changes: write `= .{ run: value }` for the whole union to change it, or match `&mut s.run` to write the payload of the active one (s.run)",
                    "this does not say whether the variant changes: write `= .{ run: value }` for the whole union to change it, or match `&mut s.run` to write the payload of the active one (s.run)",
                ],
            ),
            (
                "fn f(o: ?P, mut m: ?P) { a: ?&String = &o?.s; b: ?&mut i32 = &mut m?.x; if p! := &o { c: &P = p; } if p! := &mut m { p.x = 3; *p = .{ x: 1, s: String::new() }; } }",
                &[],
            ),
            ("fn f(o: ?P) { &mut o?.x; }", &["`o` is not declared `mut` (o?.x)"]),
            (
                "fn g(): ?i32 { 1 } fn f() { (g() catch 0) = 1; }",
                &["this is not a place, so it cannot be assigned ((g() catch 0))"],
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
            (
                "fn f(mut s: S) { g := || { if n! := &mut s.run { *n = 1; } }; }",
                &["CallMut &mut s"],
            ),
            (
                "fn f(s: S) { g := || take(s.name catch return); }",
                &["CallOnce move s"],
            ),
            (
                "fn f(o: ?P) { g := || match &o { p! => p.x, .none => 0 }; h := || { &o?.s; }; }",
                &["Call &o", "Call &o"],
            ),
            (
                "fn f(o: ?P) { g := || take((o catch return).s); }",
                &["CallOnce move o"],
            ),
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
            ("fn f(b: bool): ?i32 { if b { .none } else { 1 } }", &[]),
            (
                "fn f(b: bool) { x := if b { 1 } else { .none }; }",
                &["`.none` needs a union as the expected type (.none)"],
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
                "fn f(x: &[i32; 3], y: &mut [i32; 3], z: &mut [i32; 3]) { a: &[i32] = x; b: &[i32] = y; c: &mut [i32] = z; }",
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
                "fn f(v: &Rc(List(i32)), w: &mut List(i32)) { a: &[i32] = v; b: &[i32] = w; c: &str = v; }",
                &["expected `&str`, and this is `&Rc(List(i32))` (v)"],
            ),
            (
                "fn f(x: union { a: i32, b }) { y: union { b, c: u8, a: i32 } = x; z: union { a: i64, b } = x; }",
                &["this does not become a `union { a: i64, b }`: its variant `a` holds a `i32`, and not a `i64` (x)"],
            ),
            (
                "fn f(x: &i32, y: &mut i32) { a: *i32 = x; b: *mut i32 = y; c: *mut i32 = x; }",
                &["expected `*mut i32`, and this is `&i32` (x)"],
            ),
            ("fn f(x: ?i32): i32 { x catch return 0 }", &[]),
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
                "fn f(mut a: V, b: V, mut n: i32) { a *= 2.0; a += b; a *= b; a -= b; n += 1; n <<= 2 as u8; n +%= 1; n += 1.0; }",
                &[
                    "`+=` and its like store what the operator gives: here `*` gives a `f32`, and the place holds a `V` (a *= b)",
                    "there is no `-` for `V` and `V` (a -= b)",
                    "there is no `+` for `i32` and `<float>` (n += 1.0)",
                ],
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
                "fn f(a: ?P, b: ?i32, c: &?i32) { a == .none; b != .some; c == .none; b == .none; b == .{ some: 1 }; }",
                &[
                    "there is no `==` for `?P` and `?P`; `@tag(x) == .none` compares only the variant (a == .none)",
                    "the variant `some` holds a `i32`, so it is written `.{ some: value }`; `@tag(x) != .some` compares only the variant (.some)",
                    "`.none` needs a union as the expected type; `@tag(x) == .none` compares only the variant (.none)",
                ],
            ),
            (
                "fn f(a: ?P) { a == a; }",
                &["there is no `==` for `?P` and `?P` (a == a)"],
            ),
            (
                "fn f(a: ?i32) { a == .none; a == 1; }",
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
            ("fn f(a: simd(f32, 4)): core::vector::Mask(f32, 4) { a < a }", &[]),
            (
                "fn f() { i32 == i32; }",
                &["types are compared only in code that runs at compile time (i32 == i32)"],
            ),
            ("fn f(a: &[type]): bool { a[0] == a[1] or a[0] != a[1] }", &[]),
            (
                "fn f() { comptime a := [i32, u8]; a[0] == a[1]; }",
                &["types are compared only in code that runs at compile time (a[0] == a[1])"],
            ),
            (
                "fn f(a: &[type]) { a[0] < a[1]; a[0] == 1; }",
                &[
                    "there is no `<` for `type` and `type` (a[0] < a[1])",
                    "there is no `==` for `type` and `<integer>` (a[0] == 1)",
                ],
            ),
            (
                "fn f(x: i32) { x is type(Copy); }",
                &["types are compared only in code that runs at compile time (x is type(Copy))"],
            ),
            (
                "fn f(a: ?bool, b: bool): bool { a or b }",
                &["expected `bool`, and this is `?bool` (a)"],
            ),
        ],
    );
}

// rule: 5.10.7, 5.10.8, 5.10.9, 5.10.10, 5.10.11, 5.10.12, 5.10.13, 5.10.16
#[test]
fn pattern_types() {
    each(
        r#"
            use core::num::{narrow, Pattern};
            const Low: type = u8 is ..10;
            const Percent: type = u8 is ..=100;
            const Index(N: usize): type = usize is ..N;
            struct Pair(T: type(Sized)) { x: T, y: T }
            struct Cell { n: u8 }
        "#,
        &[
            (
                "fn f(x: Low): u8 { x } fn g(x: &mut Low): &u8 { x } fn h(x: *mut Low): *u8 { x } fn w(x: Low): Percent { x }",
                &[],
            ),
            (
                "fn f(x: Percent): Low { x }",
                &["expected `u8 is 0..10`, and this is `u8 is 0..101` (x)"],
            ),
            (
                "fn f(x: u8): Low { x }",
                &["expected `u8 is 0..10`, and this is `u8` (x)"],
            ),
            (
                "fn f(x: Low): u16 { x }",
                &["expected `u16`, and this is `u8 is 0..10` (x)"],
            ),
            ("fn f(x: Low): ?u8 { x as u8 }", &[]),
            (
                "fn f(x: Low): ?u8 { x }",
                &["expected `?u8`, and this is `u8 is 0..10` (x)"],
            ),
            (
                "fn f(x: &mut Low): &mut u8 { x }",
                &["expected `&mut u8`, and this is `&mut (u8 is 0..10)` (x)"],
            ),
            (
                "fn f(x: *mut Low): *mut u8 { x }",
                &["expected `*mut u8`, and this is `*mut (u8 is 0..10)` (x)"],
            ),
            (
                "fn f(x: Pair(Low)): Pair(u8) { x }",
                &["expected `Pair(u8)`, and this is `Pair(u8 is 0..10)` (x)"],
            ),
            (
                "fn f(x: &[Low]): &[u8] { x }",
                &["expected `&[u8]`, and this is `&[u8 is 0..10]` (x)"],
            ),
            ("fn f(): Low { 10 }", &["`10` does not fit `u8 is 0..10` (10)"]),
            ("fn f(): ?Low { 10 }", &["`10` does not fit `u8 is 0..10` (10)"]),
            (
                "fn f(): (char is 'a'..='c') { 'd' }",
                &["`'d'` does not fit `char is 'a'..='c'` ('d')"],
            ),
            (
                "fn f<N: usize>(): Index(N) { 0 }",
                &["`0` is not known to be one of `usize is 0..N`, which depends on a parameter (0)"],
            ),
            ("fn f<N: usize>(): (usize is 5 | 9..N) { 5 }", &[]),
            (
                "fn f(mut x: Low, y: u8) { x = y; x = 3; x = x; x = x + 1; }",
                &[
                    "expected `u8 is 0..10`, and this is `u8` (y)",
                    "expected `u8 is 0..10`, and this is `u8` (x + 1)",
                ],
            ),
            (
                "fn f(mut x: Low) { x += 1; }",
                &["`+` gives a `u8`, which is no `u8 is 0..10` by itself; assign what `num::narrow` gives (x += 1)"],
            ),
            (
                "fn f(x: u32) { x as Low; x as u8; }",
                &[
                    "`as` does not look at the value, so it makes no `u8 is 0..10`; `num::narrow` gives a `?(u8 is 0..10)` (x as Low)",
                ],
            ),
            (
                "fn f(x: Low, y: u16) { x == y; x + y; x + 1; x == 200; }",
                &[
                    "there is no `==` for `u8` and `u16` (x == y)",
                    "there is no `+` for `u8` and `u16` (x + y)",
                ],
            ),
            (
                "trait Bump { fn bump(x: &mut Self); } impl Bump for u8 { fn bump(x: &mut u8) { *x += 1; } } fn f(mut x: Low) { x.bump(); }",
                &["`bump` changes a `u8` behind a `&mut`, and this is a `u8 is 0..10`, which not every `u8` is (bump)"],
            ),
            (
                "fn f(x: Low) { Low::default(); }",
                &["`u8 is 0..10` has no associated item `default` (Low::default)"],
            ),
            (
                "fn g<T: type(Default)>(x: T) {} fn f(x: Low) { g(x); }",
                &["`u8 is 0..10` does not implement `Default` (g(x))"],
            ),
            (
                "fn f(x: u8) { _ := narrow<u8>(x); }",
                &[
                    "`u8` does not implement `Pattern` (narrow<u8>(x))",
                    "expected `u8::Base`, and this is `u8` (x)",
                ],
            ),
            (
                "fn f() { comptime { mut n: usize = 3; n += 1; _ := usize is ..n; } }",
                &[
                    "a local of code that runs is not known where a set is written; a constant with a parameter takes it, as in \
                 `Below(n)` for `const Below(N: usize): type = usize is 0..N;` (usize is ..n)",
                ],
            ),
        ],
    );
}

// rule: 5.10.3, 5.10.14, 9.11.13, 9.12.4
#[test]
fn pattern_types_in_matches() {
    each(
        "const Low: type = u8 is ..10; const Index(N: usize): type = usize is ..N;",
        &[
            ("fn f(x: Low): u8 { match x { 0..5 => 1, 5.. => 2 } }", &[]),
            (
                "fn f(x: Low): u8 { match x { 0..5 => 1, 7.. => 2 } }",
                &["the `match` does not cover `5..=6` (x)"],
            ),
            ("fn f(x: Index(0)): u8 { match x {} }", &[]),
            (
                "fn f(x: Index(1)): u8 { match x {} }",
                &["the `match` does not cover `_` (x)"],
            ),
            ("fn f<N: usize>(x: Index(N)): u8 { match x { 0 => 1, 1.. => 2 } }", &[]),
            ("fn f(x: i8): u8 { match x { ..0 => 1, 0.. => 2 } }", &[]),
            (
                "fn f(x: u8): u8 { match x { ..0 => 1, 0.. => 2 } }",
                &["the range is empty (..0)"],
            ),
            (
                "fn f(x: u8): u8 { match x { ..=5 => 1, 7.. => 2 } }",
                &["the `match` does not cover `6` (x)"],
            ),
            (
                "fn f(x: Low): u8 { match x { 0.. => 1, 20 => 2 } }",
                &["the arms before this one match everything that it does, so it never runs (20)"],
            ),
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
                "fn f<T: type(Int), U: type(Int), V>(x: T, v: V) { x as u8; 1u8 as T; x as U; x as T; x as f32; v as u8; y: U = core::num::cast(x); }",
                &[
                    "`as` cannot convert `T` to `u8`, since they are not both known here; `core::num::cast` converts any two integers (x as u8)",
                    "`as` cannot convert `u8` to `T`, since they are not both known here; `core::num::cast` converts any two integers (1u8 as T)",
                    "`as` cannot convert `T` to `U`, since they are not both known here; `core::num::cast` converts any two integers (x as U)",
                    "`T` cannot be converted to `f32` with `as` (x as f32)",
                    "`V` cannot be converted to `u8` with `as` (v as u8)",
                ],
            ),
            (
                "fn f(x: *i32, y: *mut i32, z: *[u8]) { x as *u8; y as *u8; x as *mut i32; z as *u8; z as *mut [i8]; x as *[u8]; x as *void; }",
                &["`*i32` cannot be converted to `*[u8]` with `as` (x as *[u8])"],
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
            // Any integer is an index, and one that nothing else gives a type is a `usize`.
            (
                "fn f(a: [i32; 3], i: u8, j: isize, k: u5): i32 { a[i] + a[j] + a[k] }",
                &[],
            ),
            ("fn f(a: [i32; 3]): usize { i := 0; a[i]; i }", &[]),
            (
                "fn f<I: type(Int)>(a: &[i32], i: I): &[i32] { x: &i32 = &a[i]; &a[i..] }",
                &[],
            ),
            (
                "fn f(mut v: List(i32), i: u32) { v[i] = 1; v[i] += 1; b := &mut v[i..=9]; }",
                &[],
            ),
            (
                "fn f(a: &[i32], s: &str, i: u32) { &a[..i]; &a[0..i]; &a[i..+2]; b: &str = &s[i..]; }",
                &[],
            ),
            (
                "fn f(a: &[i32], i: u32, n: usize) { &a[i..n]; }",
                &["expected `u32`, and this is `usize` (n)"],
            ),
            (
                "struct P {} fn f(a: &[i32]) { a[P {}]; &a[..true]; a[1.5]; a[missing]; }",
                &[
                    "cannot find `missing` in this scope (missing)",
                    "an index is an integer, or a range that is written in the brackets, and this is `P` (P {})",
                    "an index is an integer, or a range that is written in the brackets, and this is `bool` (true)",
                    "an index is an integer, or a range that is written in the brackets, and this is `<float>` (1.5)",
                ],
            ),
            (
                "fn f(a: &[i32]) { r := 1..2; &a[r]; a.slice(r); }",
                &[
                    "an index is an integer, or a range that is written in the brackets, and this is `Range(<integer>)`; `.slice(r)` takes a range `r` that is a value (r)",
                ],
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
                &["`H` has no method `f`; the field is called as `(x.f)(...)` (f)"],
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
                &[
                    "`n` has its value only when the code runs, and this is computed before; a parameter written `comptime n` is known then (n)",
                ],
            ),
            (
                "fn f() { x := List::new(); }",
                &["cannot infer a type here; write it (x)"],
            ),
            ("fn f() { mut x := List::new(); x.push(1); y: List(i64) = x; }", &[]),
            ("fn f(x: i32) { x(1); }", &["`i32` cannot be called (x)"]),
            (
                "fn f(mut b: List(i32)) { Drop::drop(&mut b); b.drop(); g := List::drop; h := Drop::drop; discard(b); }",
                &[
                    "only the compiler calls `drop`; `discard(x)` drops a value early (Drop::drop(&mut b))",
                    "only the compiler calls `drop`; `discard(x)` drops a value early (b.drop())",
                    "only the compiler calls `drop`; `discard(x)` drops a value early (List::drop)",
                    "only the compiler calls `drop`; `discard(x)` drops a value early (Drop::drop)",
                ],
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
                "trait W is type(Sized) { fn all(x: &Self): [u8; sizeof(Self)]; } fn f(w: &any(W)) { x := w.all(); }",
                &["`all` cannot be called on a trait object: its signature names `Self` again (w.all())"],
            ),
            (
                "fn Opt(T: type): type(Sized) { ?*T } trait W { fn all(x: &Self): Opt(Self); } fn f(w: &any(W)) { x := \
                 w.all(); }",
                &["`all` cannot be called on a trait object: its signature names `Self` again (w.all())"],
            ),
            (
                "fn f<T: type(Sized)>(): &str { typename([u8; sizeof(T)]) }",
                &["`[u8; sizeof(T)]` does not implement `Reflect` (typename([u8; sizeof(T)]))"],
            ),
            (
                "fn f(d: &any(Draw, Reflect, 'static)) { x: ?&C = d.cast(C); t: TypeId = d.typeid(); }",
                &[],
            ),
            ("fn f(x: i32, y: u8) { y.name(); A::name(&x); }", &[]),
            (
                "fn f(x: i32) { x.name(); }",
                &["several traits give `i32` a method `name`: `A`, `B` (name)"],
            ),
            (
                "fn f(x: i32) { x.free(1); }",
                &["`i32` has no method `free`; the function `free` takes it as an argument, as in `free(x)` (free)"],
            ),
            (
                "fn f(v: List(i32), a: [u8; 2]) { v.count(); v.first(); v.len(); a.len(); }",
                &[],
            ),
            ("fn f(v: List(i32)) { v.hidden(); }", &["`hidden` is private (hidden)"]),
            (
                "fn f(b: Rc(C), o: *own C, mut m: *own C) { b.area(); b.grow(1.0); o.area(); o.grow(1.0); m.grow(1.0); m.into(); }",
                &[
                    "`Rc(C)` does not implement `DerefMut`, so what it gives cannot be changed (b)",
                    "`o` is not declared `mut` (o)",
                ],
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
            ("fn f() { v: List(i32) = (0..10).map(|x| x + 1).collect(); }", &[]),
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
            ("fn f(a: ?i32): i32 { (a catch 1) + (a catch 0) }", &[]),
            (
                "fn f(a: ?i32, p: &i32): i32 { a! * *p }",
                &[
                    "`a` is not a type, so `!` makes no result type here; to take the value of an optional or a result, write `x catch @panic(\"why\")` (a)",
                ],
            ),
            (
                "const T: type = comptime { n := 3; i32!n };",
                &[
                    "`n` is not a type, so `!` makes no result type here; to take the value of an optional or a result, write `x catch @panic(\"why\")` (n)",
                ],
            ),
            (
                "fn f(a: i32, r: B!u8) { a?.x; r?.c; }",
                &[
                    "`?.` needs a `?T`, and this is `i32` (a)",
                    "`?.` needs a `?T`, and this is `B!u8` (r)",
                ],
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
                "fn f(b: bool) { x: ?i32 = loop { if b { break .none; } break 5; }; while b { break 5; } }",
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
                    "`errdefer` runs when a function returns a failure, so it needs one that returns a `?T` or a `T!E`, and this one returns `void` (errdefer 2;)",
                ],
            ),
            (
                "fn f(): ?i32 { errdefer |r| { s: &?i32 = r; } defer { 5 } .none }",
                &["expected `void`, and this is `<integer>` (5)"],
            ),
            (
                "fn f(x: ?i32) { v! := x else { return; }; u! := x else { v; }; }",
                &["the block after `else` must leave: with `return`, `break`, `continue`, or a trap ({ v; })"],
            ),
            ("const A: i32 = return;", &["`return` outside of a function (return)"]),
            (
                "const B: ?i32 = .none; const A: i32 = try B;",
                &["`try` outside of a function (try B)"],
            ),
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
                "fn f(v: List(i32), w: &mut List(i32)) { for x in v.iter() { take(*x); } for x in w.iter_mut() { *x = 1; } for x in v.into_iter() { take(x); } }",
                &[],
            ),
            (
                "fn f(it: Range(i32), jt: &mut Range(i32)) { for x in it { take(x); } for x in jt { take(x); } }",
                &[],
            ),
            (
                "fn f(p: P) { for x in p {} }",
                &["`for` needs an iterator, and this is `P` (p)"],
            ),
            (
                "fn f(v: List(i32), a: [i32; 2]) { for x in v {} for x in &v {} for x in a {} }",
                &[
                    "`for` needs an iterator, and this is `List(i32)`; `.iter()` or `.iter_mut()` or `.into_iter()` gives one (v)",
                    "`for` needs an iterator, and this is `&List(i32)`; `.iter()` gives one (&v)",
                    "`for` needs an iterator, and this is `[i32; 2]`; `.iter()` or `.iter_mut()` or `.into_iter()` gives one (a)",
                ],
            ),
            (
                "fn f(v: List(struct { i32, bool })) { for .{ a, b } in v.iter() { c: &bool = b; } }",
                &[],
            ),
            (
                "fn f(v: [?i32; 2]) { for x! in v.iter() {} }",
                &["the pattern does not match every value: `.none` is missing (x!)"],
            ),
        ],
    );
}

// rule: 5.7.4, 9.13.2, 9.13.3, 9.13.4
#[test]
fn errors() {
    each(
        r#"
            union Bad { io, parse: String }
            fn read(): i32!String { 1 }
        "#,
        &[
            ("fn f(a: ?i32): ?i64 { x: i32 = try a; x as i64 }", &[]),
            ("fn f(a: i32!u8): f32!u8 { x := try a; x as f32 }", &[]),
            (
                "fn f(): i32!Bad { try read() }",
                &["expected `Bad`, and this is `String` (try read())"],
            ),
            (
                "fn f(): i32!Bad { read() catch |s| return .{ err: .{ parse: s } } }",
                &[],
            ),
            (
                "fn f(a: i32!union { io }): i32!union { parse: u8, io } { x := try a; x }",
                &[],
            ),
            (
                "fn f(a: i32!union { io, x }): i32!union { io } { try a }",
                &["expected `union { io }`, and this is `union { io, x }` (try a)"],
            ),
            (
                "fn f(): ?i32 { try read() }",
                &[
                    "`try` on a `i32!String` returns its failure, so the function returns a `T!E`, and this one returns `?i32` (try read())",
                ],
            ),
            (
                "fn f(a: ?i32): i32!String { try a }",
                &[
                    "`try` on a `?i32` returns its failure, so the function returns a `?T`, and this one returns `i32!String` (try a)",
                ],
            ),
            (
                "fn f(a: i32!u8): i32 { try a }",
                &[
                    "`try` on a `i32!u8` returns its failure, so the function returns a `T!E`, and this one returns `i32` (try a)",
                ],
            ),
            (
                "fn f(a: i32!u8): i32 { (a catch |e| (e as i32)) + (a catch return 5) }",
                &[],
            ),
            ("fn f(a: ?i32, b: ?i32): i32 { a catch (b catch 0) }", &[]),
            (
                "fn f(a: i32!u8): i32 { a catch 1.5 }",
                &["expected `i32`, and this is `<float>` (1.5)"],
            ),
            (
                "fn f(a: ?i32): i32 { a catch |e| 0 }",
                &["a `?i32` holds no error, so there is nothing to bind (e)"],
            ),
            (
                "fn f(a: i32): i32 { try a; a catch 0 }",
                &[
                    "this needs a `?T` or a `T!E`, and is `i32` (a)",
                    "this needs a `?T` or a `T!E`, and is `i32` (a)",
                ],
            ),
            (
                "fn f(a: i32!u8, b: ?i32) { g := || { x := try a; x }; r: i32!u8 = g(); h := |c: bool| { if c { return try b; } 5 }; s: ?i32 = h(true); }",
                &[],
            ),
            (
                "fn f(a: i32!u8): i32 { (a catch 0) + (match a { x! => x, .{ err } => err as i32 }) }",
                &[],
            ),
            ("fn get<T>(): ?T { .none } fn f(): i64 { get() catch 5 }", &[]),
            (
                "fn get<T>(): T!u8 { .{ err: 1 } } fn f(): i64!u8 { x: i64 = try get(); x + (get() catch 0) }",
                &[],
            ),
        ],
    );
    trees(
        "union E { a, b: u8 }",
        &[
            (
                "fn f(a: i32!u8): i32!u8 { try a }",
                "Success((try a else .{1: error(a)}))",
            ),
            ("fn f(a: ?i32): ?i32 { try a }", "Success((try a else .0))"),
            ("fn f(a: ?i32): i32 { a catch 3 }", "(a catch 3)"),
            (
                "fn f(a: i32!union { x }): i32!union { y, x } { try a }",
                "Success((try a else .{1: Widen(error(a))}))",
            ),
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
                "struct Day { n: i32 } impl Copy for Day {} fn f(d: Day) { d..+Day { n: 1 }; }",
                &["there is no `+` for `Day` and `Day` (d..+Day { n: 1 })"],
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
                "fn f(x: ?i32) { match x { v! if v > 1 => {}, .none => {} } }",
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
                "fn f(c: C, b: bool): i32 { _ := match c { comptime t => 1 }; match b { comptime t => 1 } }",
                &[],
            ),
            (
                "fn f(s: &S) { match s { .idle => {}, .{ comptime t: x } => { *x; } } }",
                &[],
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

// rule: 7.5.10
#[test]
fn comptime_declarations() {
    let late = "and this is computed before";
    each(
        "struct P { x: i32 } fn count(T: type(Sized)): usize { sizeof(T) } fn below(T: type(Sized)): i32 { 3 - (sizeof(T) as i32) } \
         fn fields_of(T: type(Reflect)): &'static [Field] { (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields }",
        &[
            (
                "fn f(n: i32) { m: i32 = 2; comptime T := @typeof(m); x: T = n; comptime .{ a, b } := .{ 1, 2 }; y: [u8; a + b] = [0 ** 3]; }",
                &[],
            ),
            // The same as what a type may hold
            (
                "fn f<T: type(Sized)>(): [u8; count(T)] { comptime n := count(T); [0 ** n] }",
                &[],
            ),
            (
                "fn f<N: usize>(x: [u8; N + 1]) { comptime n := N + 1; y: [u8; n] = x; }",
                &[],
            ),
            ("fn f<T: type(Sized)>(x: ?T) { comptime U := ?T; y: U = x; }", &[]),
            // And any other only as itself
            (
                "fn f<T: type(Sized)>(x: [u8; count(T)]) { comptime n := { m := count(T); m }; y: [u8; n] = x; }",
                &["expected `[u8; n]`, and this is `[u8; count(T)]` (x)"],
            ),
            (
                "fn f<T: type(Reflect)>() { comptime F := fields_of(T)[0].ty; x: *F = null; }",
                &["cannot find `null` in this scope (null)"],
            ),
            (
                "fn f<T: type(Reflect)>(): usize { comptime F := fields_of(T)[0].ty; sizeof(F) }",
                &["`F` does not implement `Sized` (sizeof(F))"],
            ),
            (
                "fn f<T: type(Reflect)>(): usize { comptime F: type(Sized) = fields_of(T)[0].ty; sizeof(F) }",
                &[],
            ),
            // What the program computes is not known, and nothing more is said of the name.
            (
                "fn f(n: i32) { comptime a := n; b: [u8; a] = [0 ** a]; c: a = 1; a(2); }",
                &[&format!(
                    "`n` has its value only when the code runs, {late}; a parameter written `comptime n` is known then (n)"
                )],
            ),
            (
                "fn f() { m := 2; comptime a := m; }",
                &[&format!(
                    "`m` has its value only when the code runs, {late}; one declared by `comptime m := ...` is known then (m)"
                )],
            ),
            (
                "fn f(): type { t := i32; comptime u := t; u }",
                &[&format!(
                    "`t` has its value only when the code runs, {late}; one declared by `comptime t := ...` is known then (t)"
                )],
            ),
            // It never changes.
            (
                "fn f() { comptime a := 1; a = 2; }",
                &["a constant cannot be changed (a)"],
            ),
            (
                "fn f() { comptime 1 := 1; }",
                &["the pattern does not match every value: `-2147483648..=0` is missing (1)"],
            ),
            // Each is computed, whether anything uses it or not.
            (
                "fn f() { comptime a := @panic(\"stop\"); }",
                &["panic: stop (@panic(\"stop\"))"],
            ),
            (
                "fn f() { comptime a := alloc(3); }",
                &[
                    "this value holds a pointer into a heap block that ends when it is computed; `ptr::make_static` keeps one (a)",
                ],
            ),
            (
                "fn f<T: type(Reflect)>(x: T) { comptime a := fields_of(T); } pub fn main() { f(P { x: 1 }); f(3); }",
                &[
                    "panic: no struct, while computing `a` in `app::f` (@panic(\"no struct\"))",
                    "this is computed here (a)",
                    "this is for `a` in `app::f`, which this leads to (f(3))",
                ],
            ),
            // A length out of range is told of where the code is.
            (
                "fn f<T: type(Sized)>(x: T) { comptime n := below(T); y := [0 ** n]; } pub fn main() { f(1i64); }",
                &["`-5` is not a value of `usize` (f)"],
            ),
            (
                "fn f() { comptime n := true; y := [0 ** n]; }",
                &["`n` is not a value of `usize` (n)"],
            ),
            // A copy of a loop has its own.
            (
                "fn f() { comptime for i in 0..2 { comptime j := i; } _ := [0 ** j]; }",
                &["cannot find `j` in this scope (j)"],
            ),
        ],
    );
}

// rule: 7.5.9, 7.6.4, 7.6.10
#[test]
fn computed_arguments() {
    let late = "and this is computed before; one declared by";
    let unknown =
        "that has its value only when the code runs, and it has to be known before; one that `comptime` declares is";
    each(
        "struct Wrap(T: type(Sized)) { x: T } struct Hold(T: type) { x: T } struct Small(N: u8) {} \
         fn bytes(T: type(Sized)): [u8; sizeof(T)] { [0 ** sizeof(T)] } fn same(T: type(Sized), x: T) {} \
         fn dep(T: type, comptime x: *T): usize { 1 } fn copies(T: type(Copy)): bool { true } \
         fn at(comptime x: &i32): i32 { *x }",
        &[
            (
                "fn f(ts: &[type]): type { t := ts[0]; if t is type(Copy) { Wrap(?t) } else { Hold(*t) } }",
                &[],
            ),
            // Each expression has a type before the code runs.
            (
                "fn f(ts: &[type]) { t := ts[0]; _ := bytes(t); }",
                &[&format!(
                    "the type of this depends on an argument of `bytes` {unknown} (bytes(t))"
                )],
            ),
            (
                "fn f(ts: &[type]) { t := ts[0]; same(t, 3); }",
                &[&format!(
                    "the type of this depends on an argument of `same` {unknown} (3)"
                )],
            ),
            (
                "fn f(ts: &[type], p: *i32) { dep(ts[0], p); }",
                &[&format!(
                    "the type of this depends on an argument of `dep` {unknown} (p)"
                )],
            ),
            (
                "fn f(ts: &[type]) { t := ts[0]; x: t = 1; }",
                &[&format!(
                    "`t` has its value only when the code runs, {late} `comptime t := ...` is known then (t)"
                )],
            ),
            (
                "fn f(ts: &[type]) { n := ts.len(); x: [u8; n]; }",
                &[&format!(
                    "`n` has its value only when the code runs, {late} `comptime n := ...` is known then (n)"
                )],
            ),
            // `comptime` says the same in code that runs only at compile time.
            (
                "fn f(ts: &[type]): usize { t := ts[0]; comptime (sizeof(t)) }",
                &[&format!(
                    "`t` has its value only when the code runs, {late} `comptime t := ...` is known then (t)"
                )],
            ),
            (
                "fn f(ts: &[type]): type { n := 3; Wrap(n) }",
                &["a type is needed here, and `n` is a value of `<integer>` (n)"],
            ),
            (
                "fn f(ts: &[type]): type { Wrap(ts[0], ts[1]) }",
                &["`Wrap` takes 1 arguments, and 2 are given (Wrap(ts[0], ts[1]))"],
            ),
            (
                "fn f(ts: &[type], n: i32): type { Small(n) }",
                &["expected `u8`, and this is `i32` (n)"],
            ),
            // What the parameters ask for is asked when the call runs.
            (
                "fn f(ts: &[type]): bool { copies(ts[1]) } comptime { f(&[i32, *own i32]); }",
                &[
                    "`copies` cannot take these arguments: `*own i32` does not implement `Copy`, while computing `app::comptime` (copies(ts[1]))",
                ],
            ),
            (
                "fn f(ts: &[type]): type { Wrap(ts[1]) } comptime { f(&[i32, str]); }",
                &[
                    "`Wrap` cannot take these arguments: `str` does not implement `Sized`, while computing `app::comptime` (Wrap(ts[1]))",
                ],
            ),
            (
                "fn f(ts: &[type]): type { Hold(ts[1]) } comptime { f(&[i32, str]); }",
                &[
                    "`Hold` cannot take these arguments: it holds a `str`, which has no fixed size, while computing `app::comptime` (Hold(ts[1]))",
                ],
            ),
            (
                "fn f(ts: &[type]): i32 { x := 5; at(&x) } comptime { f(&[i32, i32]); }",
                &[
                    "this value holds a pointer to a local, which ends when it is computed, while computing `app::comptime` (at(&x))",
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
                    "`K` is the name of something known at compile time, so this would compare with it; write `K: K` to compare, or `K: x` to bind (K)",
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
                &["the pattern does not match every value: `.none` is missing (v!)"],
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
                "fn f(a: &List(i32), b: i32) { if [x, ..] := a {} if [x, ..] := &a[..] {} if [x] := b {} }",
                &[
                    "this pattern cannot match a `List(i32)`, but it can match its slice, as in `x[..]` ([x, ..])",
                    "this pattern cannot match a `i32` ([x])",
                ],
            ),
            (
                "fn f(x: &?String) { match x { v! => { s: &String = v; } .none => {} } }",
                &[],
            ),
            (
                "fn f(x: struct { ?i32, i32 }) { match x { .{ a!, _ } | .{ .none, a } => { b: i32 = a; } } }",
                &[],
            ),
        ],
    );
}

// rule: 7.2.1, 7.4.2, 7.4.3, 6.5.5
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
                "fn g<I: type(Iterator)>(x: I) where I::Item == i32 {} fn f(a: Range(i32), b: Range(u8)) { g(a); g(b); }",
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

// rule: 5.2.15, 5.2.16
#[test]
fn which_types_have_a_size() {
    let held = |part: &str, at: &str| {
        format!(
            "a value of `{part}` is held here, and it may have no fixed size; ask for one with `type(Sized)` ({at})"
        )
    };
    let none = |ty: &str, at: &str| format!("`{ty}` does not implement `Sized` ({at})");
    let needs = |owner: &str, param: &str, ty: &str, at: &str| {
        format!("`{owner}` needs the size of its `{param}`, and `{ty}` has none ({at})")
    };
    let value = |ty: &str, at: &str| format!("`{ty}` has no fixed size, so it cannot be a value; borrow it ({at})");
    let cases: &[(&str, Vec<String>)] = &[
        // A value in the signature, a field, or a bound says so.
        ("fn f<T>(x: T): ?T { y: ?T = x; y }", vec![]),
        ("fn f<T>(x: &[T]) { y: ?T = .none; }", vec![]),
        (
            "struct S(T: type) { p: *T, q: ?T } fn f<T>(x: &S(T)) { y: ?T = .none; }",
            vec![],
        ),
        (
            "struct S(T: type(Sized)) { p: *T } fn f<T>(x: &S(T)) { sizeof(T); }",
            vec![],
        ),
        (
            "struct S(T: type(Sized)) { p: *T } impl<T> S(T) { fn f() { sizeof(T); } }",
            vec![],
        ),
        (
            "fn f<A, B, F: type(fn(A): B)>(f: &F) { a: ?A = .none; b: ?B = .none; }",
            vec![],
        ),
        ("fn f<T, I: type(Iterator(Item = T))>(i: &I) { x: ?T = .none; }", vec![]),
        ("fn f<I: type(Iterator)>(i: &I) { x: ?I::Item = .none; }", vec![]),
        ("fn f<T: type(Clone)>(x: &T) { y := x.clone(); }", vec![]),
        (
            "const Two(T: type): type = struct { T, T }; fn f<T>(x: *Two(T)) { y: ?T = .none; }",
            vec![],
        ),
        (
            "trait Make { fn make(): Self; } fn f<T: type(Make)>() { x := T::make(); }",
            vec![],
        ),
        // Nothing does.
        ("fn f<T>(x: &T) { sizeof(T); }", vec![none("T", "sizeof(T)")]),
        ("fn f<T>(x: &T) { y := loop {} as T; }", vec![held("T", "y")]),
        (
            "fn f<T>(x: *T) { y := unsafe { core::ptr::read(x) }; }",
            vec![held("T", "y")],
        ),
        (
            "fn f<T: type(Ord)>(x: &T) { y := core::ptr::slice(x, 1); }",
            vec![held("T", "y")],
        ),
        (
            "fn f<T: type(Index(i32))>(x: &T) { sizeof(T::Output); }",
            vec![none("T::Output", "sizeof(T::Output)")],
        ),
        // What has none is behind a pointer.
        (
            "fn f<T>(x: &T): usize { sizeof(&T) } fn g() { f<str>(\"a\"); f(&[1][..]); }",
            vec![],
        ),
        ("fn f() { sizeof(str); }", vec![none("str", "sizeof(str)")]),
        (
            "fn f() { _ := Layout::array<[u8]>(1); }",
            vec![none("[u8]", "Layout::array<[u8]>(1)")],
        ),
        (
            "fn f(p: *str) { unsafe { core::ptr::offset(p, 1); } }",
            vec![none("str", "core::ptr::offset(p, 1)")],
        ),
        (
            "fn f(p: *str) { x := unsafe { core::ptr::read(p) }; }",
            vec![
                value("str", "x"),
                needs("read", "T", "str", "core::ptr::read(p)"),
                value("str", "core::ptr::read(p)"),
            ],
        ),
        (
            "fn f<T>(p: *T): ?T { .none } fn g(p: *str) { f(p); }",
            vec![value("str", "f(p)")],
        ),
        (
            "fn f<T>(p: *T, q: fn(T): i32) {} fn g(p: *str) { f(p, loop {}); }",
            vec![value("str", "loop {}")],
        ),
        (
            "struct S(T: type) { p: *T } impl<T> S(T) { fn n(): ?T { .none } } fn g() { x := S(str)::n; }",
            vec![needs("n", "T", "str", "S(str)::n")],
        ),
        (
            "trait Two { fn two(x: &Self) {} fn both(x: Self) {} } impl Two for str {}
            fn f(x: &str) { x.two(); y := str::both; }",
            vec![needs("both", "Self", "str", "str::both")],
        ),
    ];
    let mut wrong = String::new();
    for (text, errors) in cases {
        let mut p = file(text);
        let app = p.app;
        let found = p.errors(app);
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

// rule: 8.7.1, 8.7.2, 8.7.3
#[test]
fn opaque_results() {
    each(
        "",
        &[
            (
                "fn f(): some(Iterator(Item = i32)) { (0..3).map(|x| x + 1) } fn g() { mut it := f(); x: ?i32 = it.next(); it.foo(); }",
                &["`some(...) from f` has no method `foo` (foo)"],
            ),
            (
                "fn f(b: bool): some(Iterator(Item = i32)) { if b { return (0..3); } (0..3).map(|x| x + 1) }",
                &["expected `Range(i32)`, and this is `Mapped(Range(<integer>), <closure>)` ((0..3).map(|x| x + 1))"],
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
                &["`i32` has no method `hey`; it is in the trait `T`, which has to be named with `use` (hey)"],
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

// rule: 7.6.6, 7.6.7, 5.6.1
#[test]
fn constants() {
    each(
        r#"
            const A = 5;
            const B = A + 1;
            const G = "s";
            const Mk(T: type): ?T = .none;
            fn even<N: usize>(x: [u8; N]) { comptime if N % 2 != 0 { @error("odd"); } }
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
                "fn f() { even([1, 2]); even([1]); } fn g<N: usize>(x: [u8; N]) { even(x); }",
                &[
                    "odd (@error(\"odd\"))",
                    "this is for `app::even(1)`, which is used here (even([1]))",
                ],
            ),
            (
                "fn f() { x := i32; y := type(Copy); comptime if true {} z: i32 = comptime 1 + 2; comptime { return; }; }",
                &[
                    "`i32` is not a value (i32)",
                    "`type(Copy)` is not a value (type(Copy))",
                    "`return` outside of a function (return)",
                ],
            ),
            // rule: 7.5.2
            (
                "fn f(a: i32) { b := 1; comptime (a + b); comptime { c := 1; comptime c; g := || comptime c; g() + c }; }",
                &[
                    "`a` has its value only when the code runs, and this is computed before; a parameter written `comptime a` is known then (a)",
                    "`b` has its value only when the code runs, and this is computed before; one declared by `comptime b := ...` is known then (b)",
                ],
            ),
            (
                "fn f(): i32 { comptime { c := 1; comptime c; g := || comptime c; g() + c } }",
                &[],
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
            extern "C" {
                fn puts(s: *u8): i32;
                static errno: i32;
                fn printf(format: &core::c::CStr, ...): i32;
            }
            extern "C" fn mine(x: i32): i32 { x }
            struct M { x: u32 }
            impl Bits for M {}
            raw union W { bits: u32, flag: bool }
            raw union B { bits: u32, x: f32, m: M }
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
                "fn f(mut w: W, mut b: B) { w.bits; w.flag = true; unsafe { w.flag; } q := &w.flag; b.bits; p := &mut b.x; b.m.x = b.m.x; r := @raw(w.flag); }",
                &[
                    "reading or borrowing a field of a raw union whose fields are not all `Bits` needs an `unsafe` block (w.bits)",
                    "reading or borrowing a field of a raw union whose fields are not all `Bits` needs an `unsafe` block (w.flag)",
                ],
            ),
            (
                "fn f(b: B, c: B): M { m := &c.m; b.m }",
                &["moving a value out of a raw union needs an `unsafe` block (b.m)"],
            ),
            (
                "fn f(p: *mut W, q: *struct { i32, i32 }) { a := @raw((*p).bits); b := @raw_mut(*p); c := @raw(q); d := @raw((*q).1); e := &(*q).1; }",
                &["a dereference of a raw pointer needs an `unsafe` block (*q)"],
            ),
            (
                "fn f() { errno; errno = 1; p := @raw_mut(errno); unsafe { errno = errno + 1; q := &mut errno; } }",
                &[
                    "a foreign variable needs an `unsafe` block (errno)",
                    "a foreign variable needs an `unsafe` block (errno)",
                ],
            ),
            (
                r#"fn f(g: extern "C" fn(i32): i32) { mine(1); g(1); h := mine; h(1); unsafe { g(1); } k: extern "C" fn(i32): i32 = |x| x; }"#,
                &["a call of a value of an `extern` function type needs an `unsafe` block (g(1))"],
            ),
            (
                r#"fn f(s: &str, x: f32, p: &i32, o: ?*void) { unsafe { printf(c"%d", 1, x, true, p, o, 'a' as u8); printf(c"", s, .{ 1 }); printf(); } g := printf; }"#,
                &[
                    "a variadic function takes numbers, `bool`, and pointers that C has for its `...`, and this is `&str` (s)",
                    "a variadic function takes numbers, `bool`, and pointers that C has for its `...`, and this is `struct { i32 }` (.{ 1 })",
                    "this takes at least 1 arguments, and 0 are given (printf())",
                    "a variadic function can only be called (printf)",
                ],
            ),
            (
                "fn f(w: W) { match w { .{ bits } => {} } }",
                &["this pattern cannot match a `W` (.{ bits })"],
            ),
            (
                "fn f() { bitcast(f32, 1 as u32); bitcast(bool, 1 as u8); unsafe { bitcast(bool, 1 as u8); } }",
                &["`bitcast` between types that are not both `Bits` needs an `unsafe` block (bitcast(bool, 1 as u8))"],
            ),
        ],
    );
}

// rule: 9.6.3, 9.6.4, 9.6.5, 9.6.6, 9.6.7
#[test]
fn coercions_of_pointers() {
    each(
        r#"
            trait Draw { fn draw(d: &Self); }
            struct D {}
            impl Draw for D { fn draw(d: &Self) {} }
            extern struct F;
        "#,
        &[
            (
                "fn f(x: &i32, y: &mut i32, z: *mut i32, n: ?*mut i32, w: &mut i32) { a: *i32 = z; b: ?*i32 = x; c: ?*mut i32 = y; d: ?*i32 = z; e: ?*i32 = n; g: ?*i32 = w; }",
                &[],
            ),
            (
                "fn f(x: &i32, y: &mut i32, z: *i32, n: ?*i32, o: &F) { a: ?*void = x; b: *mut void = y; c: *void = z; d: ?*void = n; e: ?*void = o; g: ?*void = z; }",
                &[],
            ),
            (
                "fn f(x: &i32, z: *i32, n: ?*i32) { a: ?*mut i32 = x; b: *mut i32 = z; c: *i32 = n; }",
                &[
                    "expected `?*mut i32`, and this is `&i32` (x)",
                    "expected `*mut i32`, and this is `*i32` (z)",
                    "expected `*i32`, and this is `?*i32` (n)",
                ],
            ),
            (
                "fn f(x: &[i32], y: &i32) { a: *void = x; b: *u8 = y; c: &void = y; }",
                &[
                    "expected `*void`, and this is `&[i32]` (x)",
                    "expected `*u8`, and this is `&i32` (y)",
                    "expected `&void`, and this is `&i32` (y)",
                ],
            ),
            (
                "fn f(x: *own D, y: *own [i32; 3], z: *own any(Draw, Send)) { a: *own any(Draw) = x; b: *own [i32] = y; c: *own any(Draw) = z; }",
                &[],
            ),
            (
                "fn f(x: *own i32, y: *own List(i32)) { a: *own any(Draw) = x; b: *own [i32] = y; c: &i32 = &x; d: &i32 = &*x; }",
                &[
                    "`i32` does not implement `Draw` (x)",
                    "expected `*own [i32]`, and this is `*own List(i32)` (y)",
                    "expected `&i32`, and this is `&*own i32` (&x)",
                ],
            ),
            (
                "fn f(x: i32!u8, y: u8) { a: i32!u8 = 5; b: u8!u8 = y; c: ?(i32!u8) = x; d: ?i32!u8 = a catch 1; e: i32!u8 = .{ err: y }; }",
                &["expected `?i32!u8`, and this is `i32` (a catch 1)"],
            ),
            (
                "fn f(s: &String) { a: ?&str = s; b: ?*i32 = &1; c: *any(Draw) = &D {}; }",
                &[
                    "expected `?&str`, and this is `&String` (s)",
                    "expected `*any(Draw)`, and this is `&D` (&D {})",
                ],
            ),
        ],
    );
    trees(
        "struct D {}",
        &[
            ("fn f(x: &mut i32): ?*void { x }", "Raw(x)"),
            ("fn f(x: *i32): ?*i32 { x }", "Success(x)"),
            ("fn f(x: *own [i32; 2]): *own [i32] { x }", "Slice(x)"),
            (
                "fn f(x: &Rc(List(i32))): &[i32] { x }",
                "Deref::deref(&*Deref::deref(&*x))",
            ),
            ("fn f(x: &*own D): &D { &**x }", "&**x"),
        ],
    );
}

// rule: 9.7.2, 9.7.10, 9.8.1, 9.8.2, 10.14.4, 10.20.7
#[test]
fn looking_through() {
    each(
        r#"
            struct P { x: i32, inner: Q, f: fn(i32): i32 }
            struct Q { y: f32 }
            impl P { fn get(p: &Self): i32 { p.x } fn into(p: Self): i32 { p.x } fn boxed(p: *own Self): i32 { p.x } }
            impl Clone for P { fn clone(x: &Self): Self { @trap() } }
        "#,
        &[
            (
                "fn f(a: *own P, b: &*own P, c: Rc(P), d: &Rc(*own P), mut e: *own P) { a.x + b.x + c.x + d.x; z: f32 = d.inner.y; e.inner.y = 1.0; (*c).x; p := &mut e.inner; }",
                &[],
            ),
            (
                "fn f(a: *own P, c: Rc(P)) { a.x = 1; c.x = 2; }",
                &[
                    "`a` is not declared `mut` (a.x)",
                    "`Rc(P)` does not implement `DerefMut`, so what it gives cannot be changed (c.x)",
                ],
            ),
            (
                "fn f(a: *own P, b: *own P, c: Rc(P)) { a.get(); a.into(); b.boxed(); c.get(); x: *own P = b.clone(); (a.f)(1); a.nope; a.nope(); }",
                &[
                    "`*own P` has no field `nope` (nope)",
                    "`*own P` has no method `nope` (nope)",
                ],
            ),
            (
                "fn f(a: *own any(fn(i32): i32), b: *own any(move fn(): u8), c: &*own fn(i32): i32, mut d: *own any(mut fn(): i32), e: *own any(mut fn(): i32)) { x: i32 = a(1); y: u8 = b(); c(1); d(); e(); }",
                &["`e` is not declared `mut` (e)"],
            ),
            (
                "fn f(a: *own [i32], b: *own [u8; 4], c: Rc(List(i32))) { a[0] + c[1]; &b[1..]; for x in a.iter() {} a.len() + b.len(); }",
                &[],
            ),
            ("fn f(x: i32) { *x; }", &["`i32` cannot be dereferenced (x)"]),
            (
                "fn f(o: ?*own P, q: ?Rc(P)) { o?.x; o?.get(); q?.x; q?.get(); }",
                &["`Rc(P)` has no method `get` (get)"],
            ),
        ],
    );
}

// rule: 9.9.2, 9.9.3, 9.9.6
#[test]
fn literals_of_optionals_and_results() {
    each(
        r#"
            struct P { x: i32 }
            struct E { err: i32 }
            union S { none, on: i32 }
            impl Default for P { fn default(): P { .{ x: 0 } } }
        "#,
        &[
            (
                "fn f(): ?P { .{ x: 1 } } fn g(): P!u8 { .{ x: 1 } } fn h(): P!u8 { .{ err: 1 } } fn i(): P!u8 { .{ ok: .{ x: 1 } } }",
                &[],
            ),
            (
                "fn f(): ?P { .none } fn g(): ?P { .{ some: .{ x: 1 } } } fn h(ok: P): P!u8 { .{ ok } }",
                &[],
            ),
            ("fn f(): ??P { .{ x: 1 } }", &["`?P` has no variant `x` (x)"]),
            // `err` names the variant, and never the field of `E`.
            (
                "fn f(): E!bool { .{ err: 1 } }",
                &["expected `bool`, and this is `<integer>` (1)"],
            ),
            (
                "fn f(): ?S { .on } fn g(): ?S { .{ on: 1 } } fn h(): S!u8 { .none }",
                &["the variant `on` holds a `i32`, so it is written `.{ on: value }` (.on)"],
            ),
            ("fn f(): ?P { .{ ... } } fn g(): P!u8 { P { ... } }", &[]),
            (
                "fn f(): P!u8 { .{ ... } }",
                &["`P!u8` does not implement `Default` (...)"],
            ),
            (
                "fn f(): ?[i32; 2] { [1, 2] } fn g(): ?&[i32] { &[1] } fn h(): ?[u8; 2] { [0 ** 2] }",
                &["expected `?&[i32]`, and this is `&[i32; 1]` (&[1])"],
            ),
            (
                "fn take(p: ?P) {} fn f() { p: ?P = .{ x: 1 }; take(p); take(.{ some: .{ x: 1 } }); q := .{ x: 1 }; take(q); }",
                &[
                    "expected `?P`, and this is `struct { x: <integer> }`, the type that its literal gave `q`; declare it as `q: P = .{ … }` (q)",
                ],
            ),
            ("fn f(): ?fn(i32): i32 { |x| x }", &[]),
        ],
    );
    trees(
        "struct P { x: i32 }",
        &[
            ("fn f(): ?i32 { .none }", ".0"),
            ("fn f(x: u8): i32!u8 { .{ err: x } }", ".{1: x}"),
        ],
    );
}

/// The elements say how long an array is, and the parameter what they are.
// rule: 7.2.2, 7.2.4
#[test]
fn an_array_for_a_comptime_parameter() {
    let text = "fn last<N: usize>(comptime of: [usize; N]): usize { of[N - 1] }
        const RIGHT: void = if last([1, 2, 3]) != 3 { @panic(\"another\") };";
    let mut p = file(text);
    assert_eq!(p.errors(p.app), [""; 0]);
}

/// What a `comptime match` chooses is a `usize` of the program, which has 4 bytes here.
// rule: 7.5.3
#[test]
fn a_comptime_match_for_32_bits() {
    let text = "union Kind { a, b, c }
        fn number(comptime k: Kind): u32 { comptime match k { .c => 3, .b => 2, .a => 1 } }
        const RIGHT: void = if [number(.a), number(.b), number(.c)] != [1, 2, 3] { @panic(\"another\") };";
    let target = Target::new(Arch::Riscv32, Os::Freestanding);
    let mut p = file_for(target, text);
    assert_eq!(p.errors(p.app), [""; 0]);
}

// rule: 7.5.3, 7.5.4, 7.5.7, 9.12.16
#[test]
fn what_is_computed_on_its_own_may_declare_names() {
    each(
        "",
        &[
            (
                "fn a<N: usize>(): i32 { comptime if ({ mut n := 0; comptime if N == 3 { n = 7; } n == 7 }) { 1 } else { 2 } } fn f() { a<3>(); }",
                &[],
            ),
            (
                "fn a<N: usize>(): i32 { comptime match { mut n := 0; comptime if N == 3 { n = 7; } n } { 7 => 1, _ => 2 } } fn f() { a<3>(); }",
                &[],
            ),
            (
                "fn a<N: usize>(): i32 { mut s := 0; comptime for x in ({ mut n := 0; comptime if N == 3 { n = 7; } [n, n] }) { s += x; } s } fn f() { a<3>(); }",
                &[],
            ),
            (
                "fn f(x: [u8; ({ mut n := 1; n += 1; n })]): usize { x.len() } fn g(): usize { f([1, 2]) }",
                &[],
            ),
            (
                "struct S { x: [u8; ({ mut n := 1; n += 1; n })] } fn g(s: S): usize { s.x.len() }",
                &[],
            ),
            (
                "const T: type = [u8; ({ mut n := 1; n += 1; n })]; static W: [u8; ({ mut n := 1; n += 1; n })] = [1, 2];",
                &[],
            ),
        ],
    );
}

// rule: 12.5.6
#[test]
fn a_drop_that_never_ends() {
    each(
        "",
        &[(
            "struct A(N: usize) { next: ?*own A(N + 1) } fn f(a: A(0)) {}",
            &[
                "the drop of a `A(0)` leads to itself with ever larger arguments: more than 512 times, or in types more than 64 deeper than here (})",
            ],
        )],
    );
}

// rule: 7.2.5, 9.7.9, 9.8.5
#[test]
fn a_tuple_of_a_type_that_is_a_parameter() {
    let used = |of: &str, at: &str| format!("this is for `app::{of}`, which is used here ({at})");
    let gives = |ty: &str, at: &str| {
        format!(
            "this gives a `{ty}` here, and may give another type for other arguments, so its type must be known from \
             around it; write the type where the value goes ({at})"
        )
    };
    let operand = "this may give another type for other arguments, so its type must be known from around it; put it in \
                   a local that has a type (add(...t))";
    let look = |at: &str| format!("`T` needs `Reflect` among its bounds, since this depends on what `T` is ({at})");
    each(
        "fn add(a: i32, b: i32): i32 { a + b } fn eat(a: *own i32, b: i32) {}",
        &[
            ("fn f<T>(t: T): i32 { add(...t) }", &[&look("add(...t)")]),
            ("fn f<T>(t: T) { t[1..]; }", &[&look("t[1..]")]),
            (
                "fn f<T: type(Reflect)>(t: T): i32 { add(...t) } fn g() { f(.{ 1, 2 }); f(.{ 1 }); f(5); }",
                &[
                    "this takes 2 arguments, and 1 are given (add(...t))",
                    &used("f(struct { i32 })", "f(.{ 1 })"),
                    "`...` needs a tuple, and this is `i32` (t)",
                    &used("f(i32)", "f(5)"),
                ],
            ),
            (
                "fn f<T: type(Reflect)>(t: &T) { eat(...t); } fn g(q: struct { *own i32, i32 }) { f(&q); }",
                &[
                    "`t` cannot be moved out of what a reference points at; borrow it, or exchange it with `take` or \
                     `replace` (t)",
                    &used("f(struct { *own i32, i32 })", "f(&q)"),
                ],
            ),
            (
                "fn f<T: type(Reflect)>(t: T) { add(...t[0..9]); } fn g() { f(.{ 1, 2 }); }",
                &[
                    "the bounds must be numbers from 0 to 2, in order (0..9)",
                    &used("f(struct { i32, i32 })", "f(.{ 1, 2 })"),
                ],
            ),
            // Its type comes from around it, but a statement needs none.
            (
                "fn f<T: type(Reflect)>(t: T) { add(...t); x: i32 = add(...t); } fn g() { f(.{ 1, 2 }); }",
                &[],
            ),
            (
                "fn f<T: type(Reflect)>(t: T) { loop { break add(...t); }; } fn g() { f(.{ 1, 2 }); }",
                &[
                    &gives("i32", "add(...t)"),
                    &used("f(struct { i32, i32 })", "f(.{ 1, 2 })"),
                ],
            ),
            (
                "fn f<T: type(Reflect)>(t: T) { loop { break t[1..]; }; } fn g() { f(.{ 1, 2 }); }",
                &[
                    &gives("struct { i32 }", "t[1..]"),
                    &used("f(struct { i32, i32 })", "f(.{ 1, 2 })"),
                ],
            ),
            ("fn f<T: type(Reflect)>(t: T) { x := add(...t); }", &[operand]),
            ("fn f<T: type(Reflect)>(t: T): i32 { 1 + add(...t) }", &[operand]),
            ("fn f<T: type(Reflect)>(t: T): i32 { add(...t) * 2 }", &[operand]),
            ("fn f<T: type(Reflect)>(t: T): bool { add(...t) == 2 }", &[operand]),
            // A type that has slices of its own is no tuple.
            (
                "fn f<T: type(Index(Range(usize), Output = i32))>(t: &T): i32 { t[1..2] }",
                &[],
            ),
        ],
    );
}

// rule: 5.3.8, 7.7.13, 9.5.14, 9.11.2, 10.17.9
#[test]
fn open_unions() {
    each(
        "union(i32) R { ok = 0, busy = 1, _ }",
        &[
            (
                "fn f(r: R): i32 { match r { .ok => 0, .busy => 1 } }",
                &["the `match` does not cover `_` (r)"],
            ),
            (
                "fn f(r: R): i32 { match r { .ok => 0, _ => 1 } } fn g(r: R): i32 { match r { .ok | .busy => 0, x => x as i32 } }",
                &[],
            ),
            ("fn f(x: i64) { r := x as R; s := 5 as R; y := r as u8; }", &[]),
            (
                "fn f(x: f32) { x as R; }",
                &["`f32` cannot be converted to `R` with `as` (x as R)"],
            ),
            (
                "fn f(r: R) { @tag(r); @destruct(r); }",
                &[
                    "`@tag` needs a union with a tag, and this is `R`, whose value may be no variant; `as` gives its number (r)",
                    "`@destruct` takes a struct, a tuple, or a union that is not raw or open, and this is `R` (r)",
                ],
            ),
        ],
    );
}

// rule: 7.7.11, 7.7.41, 10.5.9
#[test]
fn special_builtins() {
    each(
        r#"
            struct P { a: String, b: i32 }
            impl Drop for P { fn drop(p: &mut P) {} }
            union U { x: String, y }
            raw union R { a: i32 }
            mod m { pub struct H { pub a: i32, b: i32 } pub fn h(): H { .{ a: 1, b: 2 } } }
        "#,
        &[
            (
                "fn f(p: P, u: U, t: struct { i32, bool }) { .{ a, b } := @destruct(p); s: String = a; n: i32 = b; v: union { x: String, y } = @destruct(u); w: struct { i32, bool } = @destruct(t); }",
                &[],
            ),
            (
                "fn f(p: &P, r: R) { @destruct(p); @destruct(r); @destruct(1); @destruct(m::h()); @destruct(); }",
                &[
                    "`@destruct` takes a struct, a tuple, or a union that is not raw or open, and this is `&P` (p)",
                    "`@destruct` takes a struct, a tuple, or a union that is not raw or open, and this is `R` (r)",
                    "`@destruct` takes a struct, a tuple, or a union that is not raw or open, and this is `<integer>` (1)",
                    "the field `b` of `H` is private (m::h())",
                    "this takes 1 arguments, and 0 are given (@destruct())",
                ],
            ),
            (
                r#"fn f(mut p: P, u: U, t: struct { i32, bool }) { x: i32 = @field(p, "b"); @field(p, "b") = 2; y: ?&String = &@field(u, "x"); z: bool = @field(t, "1"); @field(p, "c"); }"#,
                &[r#"`P` has no field `c` ("c")"#],
            ),
        ],
    );
}

// rule: 4.6.22, 14.1.7, 14.1.8
#[test]
fn calls_of_functions_for_some_processors() {
    let needs = |name: &str, features: &str, call: &str| {
        format!(
            "`{name}` is for processors with {features}, which this function is not marked with: \
             ask `std::cpu::has`, and call it in an `unsafe` block ({call})"
        )
    };
    let (wide, other) = (
        needs("wide", "`fma` and `avx2`", "wide()"),
        needs("wide", "`fma`", "wide()"),
    );
    each(
        "#[target_feature(avx2, fma)] fn wide() {} #[target_feature(avx)] fn older() {}\n\
         struct S {} impl S { #[target_feature(avx2)] fn m(x: &Self) {} }\n\
         unsafe trait T { #[target_feature(avx2)] unsafe fn t(x: &Self); }",
        &[
            ("fn f() { wide(); unsafe { wide(); } }", &[&wide]),
            // Those with a feature have what it implies.
            (
                "#[target_feature(avx2)] fn f(s: S) { older(); s.m(); g := || s.m(); g(); wide(); }",
                &[&other],
            ),
            ("fn f(s: S) { s.m(); }", &[&needs("m", "`avx2`", "s.m()")]),
            // As a value it is `unsafe`, and its own type still says which it is.
            ("fn f() { p: unsafe fn() = wide; unsafe { p(); } }", &[]),
            (
                "fn f() { p: fn() = wide; }",
                &["expected `fn(): void`, and this is `unsafe fn(): void` (wide)"],
            ),
            ("fn f() { p := older; p(); }", &[&needs("older", "`avx`", "p()")]),
            ("#[target_feature(avx2)] fn f() { p := older; p(); }", &[]),
            // The impl may be for more.
            (
                "#[target_feature(avx2)] fn f<X: type(T)>(x: &X) { x.t(); }",
                &["a call of an `unsafe` function needs an `unsafe` block (x.t())"],
            ),
        ],
    );
}

// rule: 10.24.7
#[test]
fn thread_local_statics() {
    each(
        "struct Cell { x: i32 } impl Cell { fn get(c: &Self): i32 { c.x } }\n#[thread_local] static C: Cell = .{ x: 0 };",
        &[
            ("fn f(): i32 { C.with(|c| c.get()) }", &[]),
            (
                "fn g(c: &Cell): bool { true } fn f() { b: bool = C.with(g); mut n := 0; C.with(|c| { n += c.x; }); }",
                &[],
            ),
            (
                "fn f() { x := &C; C.get(); C.with(1); C.with(); }",
                &[
                    "each thread has its own `C`, which only `C.with(|v| ...)` reaches (C)",
                    "each thread has its own `C`, which only `C.with(|v| ...)` reaches (C)",
                    "`i32` does not implement `CallOnce(struct { &Cell })` (1)",
                    "this takes 1 arguments, and 0 are given (C.with())",
                ],
            ),
        ],
    );
}

// rule: 14.8.4, 14.8.5, 14.8.7, 14.8.8
#[test]
fn assembly() {
    each(
        "",
        &[
            (
                "fn f(fd: i32, data: &[u8]): isize { mut ret: isize = 1; late: u32; unsafe { asm x86_64 [rax: mut ret, rdi: fd, rsi: &data[0], rdx: data.len(), rbx: mut late, rcx: _, r11: _] { syscall; } } ret }",
                &[],
            ),
            (
                "fn f(x: i32, s: &str, t: struct { i32 }) { asm x86_64 { nop; } unsafe { asm x86_64 [rax: mut x, rbx: s, rcx: t, rdx: mut 1] { nop; } } }",
                &[
                    "an assembly block needs an `unsafe` block (x86_64)",
                    "`x` is not declared `mut` (x)",
                    "a register holds a number, a `bool`, a `char`, a union that is only a tag, or a thin pointer, and this is `&str` (s)",
                    "a register holds a number, a `bool`, a `char`, a union that is only a tag, or a thin pointer, and this is `struct { i32 }` (t)",
                    "this is not a place, so it cannot be assigned (1)",
                ],
            ),
            (
                r#"#[naked] extern "C" fn f(x: i32): i32 { unsafe { asm x86_64 { ret; } } } fn g() { f(1); }"#,
                &[],
            ),
            (
                r#"#[naked] extern "C" fn f(x: i32): i32 { x } #[naked] fn g() { unsafe { asm x86_64 [rax: _] { ret; } } }"#,
                &[
                    "the body of a naked function is one `unsafe` block with one assembly block in it, which binds nothing (f)",
                    "a naked function is an `extern \"C\"` function with no parameters known at compile time (g)",
                    "the body of a naked function is one `unsafe` block with one assembly block in it, which binds nothing (g)",
                ],
            ),
        ],
    );
}

// rule: 14.8.4, 14.8.5
#[test]
fn registers_that_blocks_bind() {
    each(
        "",
        &[
            (
                "fn f(x: u64, y: u8, z: f64) { unsafe { asm x86_64 [rax: x, eax: x] {} asm x86_64 [r: x, r: _] {} } }",
                &["`eax` is bound already, as `rax` (eax)", "`r` is bound already (r)"],
            ),
            (
                "fn f(x: u64, y: u8) { unsafe { asm x86_64 [rsp: x, rbp: _, ah: y, k1: x] {} asm riscv64 [zero: x, tp: _] {} } }",
                &[
                    "`rsp` cannot be bound: it is the stack pointer, which a block leaves as it was (rsp)",
                    "`rbp` cannot be bound: the compiler reaches the locals of a function through it (rbp)",
                    "`ah` cannot be bound: a value is in the low part of a register; bind `rax` (ah)",
                    "`k1` cannot be bound: only general registers and those of single floats hold a value of Hexlang (k1)",
                    "`zero` cannot be bound: it is always 0 (zero)",
                    "`tp` cannot be bound: the platform keeps it for itself (tp)",
                ],
            ),
            (
                "fn f(x: u64, z: f64, w: u32, p: &u64) { unsafe { asm arm [r0: x, d3: z, s1: z, d5: w, r1: p, a: x] {} } }",
                &[
                    "this register of `arm` holds 4 bytes, and a `u64` has 8 (x)",
                    "this register of `arm` holds 4 bytes, and a `f64` has 8 (z)",
                    "this register of `arm` holds 8 bytes, and a `u32` has 4 (w)",
                    "this register of `arm` holds 4 bytes, and a `u64` has 8 (x)",
                ],
            ),
        ],
    );
}

// rule: 14.8.3, 14.8.4
#[test]
fn names_in_instructions() {
    let items = "static N: u32 = 1; const K: u32 = 4; fn g<T: type>() {} fn h() {} trait C { const X: usize; }\n";
    each(
        items,
        &[
            (
                "fn f<T: type(C, Sized)>(x: u64) { unsafe { asm x86_64 [r: x, t: _] {
                     top: mov r, K; mov t, (T::X * sizeof(T)); lea t, [rip + N + 4]; call h; jmp top; mov [r + t*K], (K << 3); } } }",
                &[],
            ),
            // Those that it does not know are for the assembler, but for `x86_64`, where it knows all.
            (
                "fn f() { unsafe { asm aarch64 { mrs x0, midr_el1; csel x0, x1, x2, eq; } asm x86_64 { mov rax, midr_el1; } } }",
                &["`midr_el1` is no register of `x86_64`, and nothing in this scope (midr_el1)"],
            ),
            (
                "fn f(x: u64) { unsafe { asm x86_64 { mov rax, x; mov rax, rbp; mov rax, N; call g; mov rax, rdi + 8; } } }",
                &[
                    "a block uses the local `x` only through a register; bind it before the block, as in `r: x` (x)",
                    "a block in a function cannot use `rbp`: the compiler reaches the locals of a function through it (rbp)",
                    "this would read what is at `N`; write `[rip + N]` for that, and `lea` for its address (N)",
                    "`g` has no symbol, which a function with a body and without parameters known at compile time has (g)",
                    "a number goes here, and `rdi + 8` has a register or a symbol in it, which only an address in `[...]` may add to (rdi + 8)",
                ],
            ),
            (
                "fn f() { unsafe { asm x86_64 { rax: nop; a: nop; a: nop; mov rax, \"a\"; mov rax, (K as f32); mov rax, sizeof(nope); } } }",
                &[
                    "cannot find `nope` in this scope (nope)",
                    "`rax` is a register, so a label has another name (rax)",
                    "the label `a` is in this block already (a)",
                    "a number in an instruction is an integer, and this is `&str` (\"a\")",
                    "a number in an instruction is an integer, and this is `f32` (K as f32)",
                ],
            ),
            (
                "fn f() { unsafe { asm x86_64 { mov rax, [rdi - rcx]; } asm arm { ldr r0, [r1 + r2 + 4]; ldr r0, [r1]: u32; } asm riscv64 { lw a0, [a1 + a2]; } } }",
                &[
                    "`x86_64` has no address of this form (rdi - rcx)",
                    "`arm` has no address of this form (r1 + r2 + 4)",
                    "an instruction of `arm` says itself how much it reads or writes, so an address has no type (u32)",
                    "`riscv64` has no address of this form (a1 + a2)",
                ],
            ),
            (
                r#"#[naked] extern "C" fn f(x: u64) { unsafe { asm x86_64 { mov rax, x; push rbp; } } }
                   #[naked] extern "C" fn e() { unsafe { asm arm { pop {r4, pc}; } } }
                   #[naked] extern "C" fn d() { unsafe { asm riscv64 { jal zero, top; top: } } }"#,
                &[
                    "a naked function has `x` where C passes it, in a register that the block names itself (x)",
                    "a naked function ends with an instruction that leaves it, such as a return or a jump (push rbp;)",
                    "a naked function ends with an instruction that leaves it, such as a return or a jump (top)",
                ],
            ),
        ],
    );
}

// rule: 14.8.6
#[test]
fn what_instructions_change_and_do_not_name() {
    each(
        "",
        &[
            (
                "fn f(y: u8, z: u64) { unsafe {
                    asm x86_64 { syscall; } asm x86_64 { cpuid; mov esi, ebx; }
                    asm x86_64 { rep movsb; } asm x86_64 { movsd xmm0, xmm1; }
                    asm x86_64 { div bl; } asm x86_64 [y: y] { mul y; } asm x86_64 [z: z] { mul z; } asm x86_64 { imul rcx, rbx; }
                    asm aarch64 { bl 4; } asm arm { bl 4; } asm riscv64 { jal 4; jal t0, 4; }
                 } }",
                &[
                    "`syscall` changes `rcx` and `r11`, which this block does not bind; add `rcx: _, r11: _` (syscall;)",
                    "`cpuid` changes `rax`, `rcx`, and `rdx`, which this block does not bind; add `rax: _, rcx: _, rdx: _` (cpuid;)",
                    "`movsb` changes `rcx`, `rsi`, and `rdi`, which this block does not bind; add `rcx: _, rsi: _, rdi: _` (rep movsb;)",
                    "`div` changes `rax`, which this block does not bind; add `rax: _` (div bl;)",
                    "`mul` changes `rax`, which this block does not bind; add `rax: _` (mul y;)",
                    "`mul` changes `rax` and `rdx`, which this block does not bind; add `rax: _, rdx: _` (mul z;)",
                    "`bl` changes `x30`, which this block does not bind; add `x30: _` (bl 4;)",
                    "`bl` changes `lr`, which this block does not bind; add `lr: _` (bl 4;)",
                    "`jal` changes `ra`, which this block does not bind; add `ra: _` (jal 4;)",
                ],
            ),
            ("fn f() { unsafe { asm x86_64 [ecx: _, r11: _] { syscall; } } }", &[]),
        ],
    );
}

// rule: 4.6.25
#[test]
fn values_thrown_away() {
    each(
        "fn r(): i32!u8 { 1 } #[must_use] struct M {} fn m(): M { .{} }",
        &[(
            "fn f() { r(); m(); _ := r(); x := r(); r() catch 0; defer r(); }",
            &[
                "this throws away a `i32!u8`, which must be used; `_ := ...;` says that it is meant (r())",
                "this throws away a `M`, which must be used; `_ := ...;` says that it is meant (m())",
                "this throws away a `i32!u8`, which must be used; `_ := ...;` says that it is meant (r())",
            ],
        )],
    );
}

// rule: 4.4.5, 9.12.11, 9.12.20
#[test]
fn a_name_of_a_type_is_no_new_name() {
    let is_type = |name: &str, ty: &str| {
        format!(
            "`{name}` is a type, and this matches a value of the type `{ty}`; a new name must be another one ({name})"
        )
    };
    let has_args = |name: &str| {
        format!(
            "`{name}` takes arguments, so its name alone is no type to match; match any type `t`, and compare it in a \
             guard, as in `t if t == {name}(...)` ({name})"
        )
    };
    let short = |name: &str| {
        format!(
            "`{name}` is the name of something known at compile time, so this would compare with it; write \
             `{name}: {name}` to compare, or `{name}: x` to bind ({name})"
        )
    };
    each(
        "struct Player { hp: i32 } struct Of(T: type) { t: T } struct S { str: i32, u8: bool } union J { bool: bool, n: i32 }",
        &[
            (
                "fn f(x: i32) { match x { u8 => {}, _ => {} } }",
                &[&is_type("u8", "i32")],
            ),
            ("fn f(str: i32) {}", &[&is_type("str", "i32")]),
            ("fn f(x: ?i32) { if Player! := x {} }", &[&is_type("Player", "i32")]),
            ("fn f() { mut str := 1; str = 2; }", &[]),
            ("fn f(s: S) { S { str, u8: b } := s; }", &[&short("str")]),
            ("fn f(s: S) { S { str: a, u8: b } := s; }", &[]),
            (
                "fn f(j: J) { match j { .{ bool } => {}, .n => {} } }",
                &[&short("bool")],
            ),
            ("fn f(j: J) { match j { .bool => {}, .{ n } => {} } }", &[]),
            (
                "fn f<T: type(Reflect)>() { comptime match T { Of => {}, _ => {} } }",
                &[&has_args("Of")],
            ),
            (
                "fn f<T: type(Reflect)>() { comptime match T { simd => {}, _ => {} } }",
                &[&has_args("simd")],
            ),
            (
                "fn f<T: type(Reflect)>() { comptime match T { u8 => {} } }",
                &["the `match` does not cover `_` (T)"],
            ),
            (
                "fn f<T, U: type(Reflect)>() { comptime match U { T => {}, _ => {} } }",
                &["`T` does not implement `Reflect` (T)"],
            ),
            (
                "fn f<N: i32>(x: i32) { match x { N => {}, _ => {} } }",
                &[
                    "`N` is a parameter, whose value no pattern can be written for; match any value `x`, and compare it \
                   in a guard, as in `x if x == N` (N)",
                ],
            ),
            // A name that is declared in the function hides the other one.
            ("fn f(x: i32) { mut u8 := 1; u8 = 2; match x { u8 => {} } }", &[]),
        ],
    );
}

// rule: 9.11.13
#[test]
fn arms_that_never_run() {
    let never = |arm: &str| format!("the arms before this one match everything that it does, so it never runs ({arm})");
    each(
        "struct P { a: i32, b: bool } union U { x: i32, y: bool, z } const A: i32 = 5;",
        &[
            ("fn f(n: i32) { match n { other => {}, 5 => {} } }", &[&never("5")]),
            // The parser has said what is wrong with it.
            (
                "fn f(n: i32) { match n { own => {}, 5 => {} } }",
                &["expected pattern, found `own` (own)"],
            ),
            (
                "fn f(n: u8) { match n { 0..=100 => {}, 50 => {}, 101..=255 => {}, _ => {} } }",
                &[&never("50"), &never("_")],
            ),
            // An arm with a guard may leave what it matches to those after it.
            (
                "fn f(n: i32) { match n { 5 | 6 => {}, A => {}, 7 if n > 1 => {}, 7 => {}, _ => {} } }",
                &[&never("A")],
            ),
            (
                "fn f(u: U) { match u { .{ x: 1 } => {}, .x => {}, .{ x: 2 } => {}, .y => {}, .z => {} } }",
                &[&never(".{ x: 2 }")],
            ),
            (
                "fn f(p: &P) { match p { P { a: 1, .. } => {}, P { a: 1, b: true } => {}, P { b, .. } => {} } }",
                &[&never("P { a: 1, b: true }")],
            ),
            (
                r#"fn f(s: &str) { match s { "a" => {}, "b" => {}, "a" => {}, _ => {}, "c" => {} } }"#,
                &[&never(r#""a""#), &never(r#""c""#)],
            ),
            (
                "fn f(s: &[i32]) { match s { [] => {}, [1, ..] => {}, [1, 2] => {}, [_, ..] => {}, [.., 3] => {} } }",
                &[&never("[1, 2]"), &never("[.., 3]")],
            ),
            (
                "fn f(b: bool, c: bool) { match .{ b, c } { .{ true, _ } => {}, .{ _, true } => {}, .{ true, c } => {}, _ => {} } }",
                &[&never(".{ true, c }")],
            ),
            // The name of a trait is a new name.
            (
                "fn f<T: type(Reflect)>() { comptime match T { u8 => {}, Copy => {}, _ => {} } }",
                &[&never("_")],
            ),
            (
                "fn f<T: type(Reflect)>(b: bool) { comptime if T == u8 { match b { true => {}, false => {}, _ => {} } } } fn g() { f<u8>(true); }",
                &[],
            ),
            // Nothing is said of arms that have an error.
            (
                "fn f(n: i32) { match n { true => {}, 5 => {}, _ => {} } }",
                &["this pattern cannot match a `i32` (true)"],
            ),
        ],
    );
}

// rule: 9.12.7, 9.12.19
#[test]
fn constants_in_patterns() {
    each(
        r#"
            struct P { x: i32, y: f32 }
            union U { a, b: u8 }
            const NAME: &str = "x";
            const HALF: f32 = 0.5;
            const ORIGIN: P = .{ x: 0, y: 0.0 };
            const TWO: U = .{ b: 2 };
            const PAIR: struct { i32, bool } = .{ 1, true };
            const LIST: [u8; 2] = [1, 2];
            const SOME: ?i32 = 4;
            const SUM: f32 = 1.0 + 2.0;
            const REF: &[u8] = &LIST;
        "#,
        &[
            (
                "fn f(a: &str, b: f32, c: P, d: U, e: struct { i32, bool }, g: [u8; 2], h: ?i32) { match a { NAME => {}, _ => {} } match b { HALF => {}, _ => {} } match c { ORIGIN => {}, _ => {} } match d { TWO => {}, _ => {} } match e { PAIR => {}, _ => {} } match g { LIST => {}, _ => {} } match h { SOME => {}, _ => {} } match &c { ORIGIN => {}, _ => {} } }",
                &[],
            ),
            (
                "const I: P = J; const J: P = I; fn f(c: P) { match c { I => {}, _ => {} } }",
                &["the value of `app::I` depends on itself (I)"],
            ),
            // They count toward covering every case.
            (
                "const T: bool = true; const N: ?bool = .none; fn f(x: ?bool) { match x { N => {}, T! => {}, false! => {} } match x { N => {}, T! => {} } }",
                &["the `match` does not cover `false!` (x)"],
            ),
            (
                "fn f(b: f32, r: &[u8]) { match b { SUM => {}, _ => {} } match r { REF => {}, _ => {} } }",
                &["the value of `REF` cannot be written as a pattern (REF)"],
            ),
            // What code gives counts as well.
            (
                "fn two(): u8 { 2 } const LOW: u8 = two(); const ALL: ?bool = pick(true); fn pick(b: bool): ?bool { b } \
                 fn f(n: u8, o: ?bool) { match n { 0..LOW => {}, LOW..=255 => {} } match o { ALL => {}, false! => {}, .none => {} } }",
                &[],
            ),
            (
                "struct(u8) B { a: u3, b: bool, c: i4 } const BITS: B = .{ a: 5, b: true, c: -3 }; \
                 fn f(b: B) { match b { BITS => {}, .{ a: 5, b: true, c: -3 } => {}, _ => {} } }",
                &[
                    "the arms before this one match everything that it does, so it never runs (.{ a: 5, b: true, c: -3 })",
                ],
            ),
            (
                "mod m { pub struct S { a: i32 } pub const C: S = .{ a: 1 }; } fn f(s: m::S) { match s { m::C => {}, _ => {} } }",
                &["the value of `m::C` cannot be written as a pattern (m::C)"],
            ),
        ],
    );
}

// rule: 5.9.5, 5.9.6, 5.9.7, 5.9.9
#[test]
fn vectors() {
    each(
        "",
        &[
            (
                "fn f(a: simd(f32, 4), b: simd(i32, 4), mut c: simd(u8, 2), m: core::vector::Mask(i32, 4)) { a + a * a; -a; b << b; ~b; b +% b; c +%= c; c += c; m & m; ~m; x: simd(i32, 4) = a as simd(i32, 4); y: core::vector::Mask(f32, 4) = a < a; }",
                &[],
            ),
            (
                "fn f(a: simd(f32, 4), b: simd(i32, 4), c: simd(u8, 4), d: simd(i32, 2)) { a * 2.0; b + d; b << d; -c; a +% a; b << 1; }",
                &[
                    "there is no `*` for `simd(f32, 4)` and `<float>` (a * 2.0)",
                    "there is no `+` for `simd(i32, 4)` and `simd(i32, 2)` (b + d)",
                    "there is no `<<` for `simd(i32, 4)` and `simd(i32, 2)` (b << d)",
                    "there is no `-` for `simd(u8, 4)` (-c)",
                    "there is no `+%` for `simd(f32, 4)` and `simd(f32, 4)` (a +% a)",
                    "there is no `<<` for `simd(i32, 4)` and `<integer>` (b << 1)",
                ],
            ),
        ],
    );
}

// rule: 2.3.11, 10.14.7, 10.14.9
#[test]
fn c_strings_and_function_types() {
    each(
        "struct N { v: i32 } fn value(n: &N): &i32 { &n.v } fn apply(f: fn(x: &N): &'x i32, n: &N): &'n i32 { f(n) }",
        &[
            ("fn f(): &'static core::c::CStr { c\"main\" }", &[]),
            ("fn f(n: &N): i32 { *apply(value, n) + *apply(|x| &x.v, n) }", &[]),
            ("fn f(n: &N) { g := value; h: fn(x: &N): &'x i32 = g; *h(n) + 1; }", &[]),
        ],
    );
}

// rule: 9.6.3, 10.10.3, 10.14.11
#[test]
fn declared_functions() {
    each(
        "fn double(x: i32): i32 { x * 2 } fn half(x: i32): i32 { x / 2 } unsafe fn bad(x: i32): i32 { x }\n\
         fn apply<F: type(fn(i32): i32)>(f: F, x: i32): i32 { f(x) }",
        &[
            (
                "fn f(b: bool) { g: fn(i32): i32 = if b { double } else { half }; mut h: fn(i32): i32 = double; h = half; }",
                &[],
            ),
            (
                "fn f(b: bool) { g := if b { double } else { half }; mut h := double; h = half; }",
                &[
                    "expected `fn double`, and this is `fn half` ({ half })",
                    "expected `fn double`, and this is `fn half` (half)",
                ],
            ),
            (
                "fn f(): ?fn(i32): i32 { apply(double, 1); fs: [fn(i32): i32; 2] = [double, half]; half }",
                &[],
            ),
            (
                "fn f() { apply(bad, 1); g := bad; g(1); h: fn(i64): i32 = double; k: unsafe fn(i32): i32 = bad; }",
                &[
                    "`fn bad` does not implement `Call(struct { i32 })` (apply(bad, 1))",
                    "a call of an `unsafe` function needs an `unsafe` block (g(1))",
                    "expected `fn(i64): i32`, and this is `fn(i32): i32` (double)",
                ],
            ),
        ],
    );
}

// rule: 11.3.3, 11.3.12, 11.3.17, 11.3.19
#[test]
fn format_strings() {
    each(
        "struct P { hp: i32, name: &'static str }",
        &[
            (
                r#"fn f(p: &P, mut s: String): void!WriteError { try write(&mut s, @fmt("{p.name} has {(p.hp * 100) / 7:>5}% {p.hp:#x}")); write(&mut s, "x") }"#,
                &[],
            ),
            (
                r#"fn f(p: &P) { x := @fmt("{*p} {p.name:x} {p.hq}"); }"#,
                &[
                    "`P` has no field `hq` (hq)",
                    "`P` does not implement `Format` ({*p})",
                    "`&str` does not implement `Int` ({p.name:x})",
                ],
            ),
        ],
    );
}

// rule: 5.6.6, 7.5.3, 7.8.10, 7.8.13
#[test]
fn declarations_that_are_listed() {
    let nothing = |what: &str| {
        format!(
            "`@decls` lists what a module, a declared type, or a `type(...)` of one trait declares, and this is {what}"
        )
    };
    let [number, plain, bare, two] = [
        nothing("a value of the type `i32`") + " (5)",
        nothing("`i32`") + " (i32)",
        nothing("`type`") + " (type)",
        nothing("`type(Eq, Ord)`") + " (type(Eq, Ord))",
    ];
    each(
        "mod m { pub fn f() {} pub const N: i32 = 1; pub struct Q(T: type) { x: *T } pub trait K {} pub mod inner {} }
         mod o { pub fn f() {} }
         const D: &'static [Decl] = @decls(m);
         fn renamed(): Decl { mut d := D[0]; d.name = \"g\"; d }
         fn retyped(): Decl { mut d := D[1]; d.kind = .{ constant: some(u8) }; d }
         fn some(x: type): ?type { x }",
        &[
            (
                "fn g() { @decl(m, D[0])(); x: i32 = @decl(m, D[1]); y: @decl(m, D[2])(i32); }",
                &[],
            ),
            ("fn g(x: i32) { @decls(5); }", &[number.as_str()]),
            ("fn g(x: i32) { @decls(i32); }", &[plain.as_str()]),
            ("fn g(x: i32) { @decls(type); }", &[bare.as_str()]),
            ("fn g(x: i32) { @decls(type(Eq, Ord)); }", &[two.as_str()]),
            (
                "fn g() { @decl(m)(); }",
                &["this takes 2 arguments, and 1 are given (@decl(m))"],
            ),
            (
                "fn g() { @decl(m, 5)(); }",
                &["expected `Decl`, and this is `<integer>` (5)"],
            ),
            (
                "fn g(d: Decl) { @decl(m, d)(); }",
                &[
                    "`d` has its value only when the code runs, and this is computed before; a parameter written `comptime d` is known then (d)",
                ],
            ),
            (
                "fn g() { @decl(m, @decls(o)[0])(); }",
                &["the `Decl` `f` was not listed from `m` (@decls(o)[0])"],
            ),
            (
                "fn g() { @decl(m, renamed())(); }",
                &["this `Decl` was changed after it was listed from `m` (renamed())"],
            ),
            (
                "fn g() { @decl(m, retyped()); }",
                &["this `Decl` was changed after it was listed from `m` (retyped())"],
            ),
            (
                "fn g() { @decl(m, D[0])(3); }",
                &["this takes 0 arguments, and 1 are given (@decl(m, D[0])(3))"],
            ),
            (
                "fn g() { x := @decl(m, D[2]); }",
                &["`Q` takes arguments, so it is no value without them (@decl(m, D[2]))"],
            ),
            (
                "fn g() { x := @decl(m, D[3]); }",
                &["`K` is not a value (@decl(m, D[3]))"],
            ),
            // What is listed exists only at compile time, and so does a module.
            ("fn g() { x := m; }", &["`m` is not a value (m)"]),
            (
                "fn g() { x := @decls(m); }",
                &[
                    "a value of the type `&[Decl]` exists only at compile time; give it a name by `comptime name := ...` (@decls(m))",
                ],
            ),
            // Listing looks at what a type is.
            (
                "fn g<T>(): usize { @decls(T).len() }",
                &["`T` needs `Reflect` among its bounds, since this depends on what `T` is (@decls(T))"],
            ),
            (
                "fn g<T: type(Reflect)>(): usize { @decls(T).len() } fn h() { g<i32>(); }",
                &[
                    &(nothing("`i32`") + " (T)"),
                    "this is for `app::g(i32)`, which is used here (g<i32>())",
                ],
            ),
            // The type of a constant may take its value to know.
            ("const N = @decls(package).len();", &["`N` depends on itself (N)"]),
            (
                "const N: usize = @decls(package).len(); comptime { if N != 7 { @panic(\"no\"); } }",
                &[],
            ),
        ],
    );
}

// rule: 7.8.10
#[test]
fn modules_of_their_own_files_come_last() {
    let mut p = files(&[
        (
            "app.hxl",
            "comptime { comptime for d in @decls(package) { note(d.name); } }
             pub fn first() {} mod inside {} use physics::step; extern \"C\" { fn abs(x: i32): i32; } struct Last {}",
        ),
        ("app/physics.hxl", "pub fn step() {}"),
        ("app/audio.hxl", ""),
    ]);
    let app = p.app;
    let found = p.errors(app);
    let names = ["first", "inside", "abs", "Last", "audio", "physics"];
    assert_eq!(found, names.map(|name| format!("{name} (note(d.name))")));
}

// rule: 5.4.2, 7.5.9, 7.8.14
#[test]
fn parts_that_no_type_has() {
    let no = |what: &str, at: &str| format!("this makes no type: {what} ({at})");
    let [twice, keyword, of_field, of_tuple] = [
        no("two fields have the name `a`", "struct_of(&F0)"),
        no("`fn` is not a name that a field may have", "struct_of(&F1)"),
        no("the field `a` is held by value, and `str` has no size", "union_of(&F2)"),
        no("the field `0` is held by value, and `str` has no size", "tuple_of(&T)"),
    ];
    let [wide, none, optional, element] = [
        no("an integer has 1 to 64 bits, and not 65", "int_of(true, 65)"),
        no("an integer has 1 to 64 bits, and not 0", "int_of(true, 0)"),
        no(
            "the value of an optional is held by value, and `str` has no size, while computing `f(<&[type]>)`",
            "?t[0]",
        ),
        no(
            "an element of an array is held by value, and `str` has no size, while computing `f(<&[type]>)`",
            "[t[0]; 2]",
        ),
    ];
    each(
        "const F0: [Field; 2] = [Field::def(\"a\", i32), Field::def(\"a\", u8)];
         const F1: [Field; 1] = [Field::def(\"fn\", i32)];
         const F2: [Field; 1] = [Field::def(\"a\", str)];
         const T: [type; 1] = [str];",
        &[
            ("const A: type = struct_of(&F0);", &[twice.as_str()]),
            ("const A: type = struct_of(&F1);", &[keyword.as_str()]),
            ("const A: type = union_of(&F2);", &[of_field.as_str()]),
            ("const A: type = tuple_of(&T);", &[of_tuple.as_str()]),
            ("const A: type = int_of(true, 65);", &[wide.as_str()]),
            ("const A: type = int_of(true, 0);", &[none.as_str()]),
            (
                "fn f(t: &[type]): type { ?t[0] } const A: type = f(&T);",
                &[optional.as_str(), "this is computed here (f(&T))"],
            ),
            (
                "fn f(t: &[type]): type { [t[0]; 2] } const A: type = f(&T);",
                &[element.as_str(), "this is computed here (f(&T))"],
            ),
            // Only a type is made one, and only at compile time.
            (
                "comptime { n := 5; x := ?n; y := [n; 3]; z := *n; w := [0; 3]; }",
                &[
                    "`?n` is not a value (?n)",
                    "`[n; 3]` is a type; an array of `3` copies is `[n ** 3]` ([n; 3])",
                    "`<integer>` cannot be dereferenced (n)",
                    "`[0; 3]` is a type; an array of `3` copies is `[0 ** 3]` ([0; 3])",
                ],
            ),
            (
                "fn f(n: i32) { x := ?n; y := [n; 3]; z := ?i32; w := int_of(true, 8); }",
                &[
                    "`?n` is not a value (?n)",
                    "`[n; 3]` is a type; an array of `3` copies is `[n ** 3]` ([n; 3])",
                    "`?i32` is not a value (?i32)",
                    "a value of the type `type(Int)` exists only at compile time; give it a name by `comptime name := ...` (int_of(true, 8))",
                ],
            ),
            // The width may be a parameter.
            (
                "fn f<N: u32>(x: int_of(false, N)): int_of(false, N) { x + x } fn g(): u8 { f<8>(1) }",
                &[],
            ),
            (
                "fn f<N: u32>(x: int_of(false, N)) { y: bool = x; }",
                &["expected `bool`, and this is `int_of(false, N)` (x)"],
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
            // The type that is missing would tell what a `.name` in the value is.
            (
                "fn f() { x: Missing = [.none ** 3]; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = [.none, .none]; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = [.none] ++ [.none]; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = &.none; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = alloc(.none); }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = |a: i32| .none; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { x: Missing = .{ a: [.none], b: .{ ... } }; }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "impl<T> Default for Missing { fn default(): Self { Self { a: alloc([.none ** 4]) } } }",
                &["cannot find `Missing` in this scope (Missing)"],
            ),
            (
                "fn f() { missing = .none; }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            (
                "fn f() { missing += .none; }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            (
                "fn f() { missing[.none]; }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            (
                "fn f() { missing * .none; }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            (
                "fn f() { @raw(missing); }",
                &["cannot find `missing` in this scope (missing)"],
            ),
            ("fn f(x: bool) { x[.none]; }", &["`bool` cannot be indexed (x)"]),
            (
                "fn g(x: i32) {} fn f() { g(1, .none); }",
                &["this takes 1 arguments, and 2 are given (g(1, .none))"],
            ),
            (
                "fn f() { while true { break .none; } }",
                &["`break` with a value is only allowed in a `loop` (break .none)"],
            ),
        ],
    );
}

// rule: 7.2.5, 7.2.7, 7.3.1, 7.5.3, 7.5.6, 7.7.24, 9.4.2
#[test]
fn what_is_decided_at_compile_time() {
    let with = "
        struct Two { a: i32 }
        fn same<T: type(Reflect)>(x: &T): bool { comptime (T == i32) }
    ";
    each(
        with,
        &[
            // What is not taken is not checked.
            ("fn f(): i32 { comptime if 1 == 1 { 1 } else { same() } }", &[]),
            ("fn f(): i32 { comptime if 1 == 2 { same() } else if true { 1 } else { \"a\" } }", &[]),
            ("fn f() { x: i32 = comptime if 1 == 2 { 1 }; }", &["expected `i32`, and this is `void` (comptime if 1 == 2 { 1 })"]),
            ("fn f() { comptime if false { x := .none; |y| y; } }", &[]),
            ("fn f() { comptime if true { x := .none; } }", &["`.none` needs a union as the expected type (.none)"]),
            (
                "fn f(): i32 { comptime match 2 { 1 => \"a\", n if n > 1 => n, _ => \"b\" } }",
                &[],
            ),
            ("fn f(): bool { comptime if (Two is type(Copy)) or (Two == i32) { 1 } else { Two != i32 } }", &["types are compared only in code that runs at compile time (Two != i32)"]),
            // What decides.
            (
                "fn f(x: i32) { comptime if x == 1 {} }",
                &["`x` has its value only when the code runs, and this is computed before; a parameter written `comptime x` is known then (x)"],
            ),
            ("fn f() { comptime if 1 {} }", &["expected `bool`, and this is `<integer>` (1)"]),
            (
                "fn f(x: ?i32) { comptime if v! := x {} }",
                &["a `comptime if` has one condition, a `bool`, and binds nothing; `comptime match` takes a value apart (comptime if v! := x {})"],
            ),
            ("fn f() { comptime if 1 / 0 == 1 {} }", &["division by zero (1 / 0)"]),
            ("fn f() { comptime match 3 { 1 => {} } }", &["the `match` does not cover `-2147483648..=0` (3)"]),
            (
                "fn f() { comptime match 3 { mut x => {} } }",
                &["a name in a `comptime match` stands for a value computed at compile time, so it cannot be `mut` (x)"],
            ),
            ("fn f() { comptime match 3 { x => { x = 4; } } }", &["a constant cannot be changed (x)"]),
            (
                "fn f(): i32 { comptime if f() == 1 { 1 } else { 2 } }",
                &["`f` depends on itself (f)"],
            ),
            // What looks at a parameter needs `Reflect`.
            ("fn f<T>(x: T) { comptime if T == i32 {} }", &["`T` does not implement `Reflect` (T)"]),
            ("fn f<T>(x: T) { comptime if i32 is type(Add(T)) {} }", &["`T` does not implement `Reflect` (type(Add(T)))"]),
            ("fn f<T>(x: &T) { comptime if ?&T is type(Copy) {} }", &["`?&T` does not implement `Reflect` (?&T)"]),
            (
                "fn f<T: type(Reflect)>(x: T) { comptime if T is type('static) {} }",
                &["no origin is known at compile time, so nothing can ask for one (type('static))"],
            ),
            // So does what asks a trait object what it hides.
            (
                "fn f<T: type('static)>(x: &T): bool { a: &any('static) = x; a.typeid() == typeid(i32) }",
                &["`any` does not tell what it hides; that needs `Reflect` among its traits, as in `any(Reflect)` (a.typeid())"],
            ),
            (
                "fn f(a: &any(Send, 'static)): bool { a.cast(i32) != .none }",
                &["`any(Send)` does not tell what it hides; that needs `Reflect` among its traits, as in `any(Reflect)` (a.cast(i32))"],
            ),
            (
                "fn f<T: type('static)>(x: &T) { a: &any(Reflect, 'static) = x; }",
                &["`T` does not implement `Reflect` (x)"],
            ),
            (
                "fn f<T: type('static)>(): bool { n: i32 = 1; a: &any(Reflect) = &n; if t! := a.cast(T) { true } else { false } }",
                &["`T` does not implement `Reflect` (T)"],
            ),
            ("fn f(a: &any(Reflect, 'static), b: &any(Debug, Reflect, 'static)): bool { a.typeid() == b.typeid() }", &[]),
            // Nothing is said of a branch until it is taken, and then of each.
            ("fn f<T: type(Reflect)>(x: T): i32 { comptime if T == i32 { x } else { 1 } }", &[]),
            (
                "fn f<T: type(Reflect)>(x: T): i32 { comptime if T == i32 { x } else { \"a\" } } fn g() { f(1); f(true); f('a'); }",
                &[
                    "expected `i32`, and this is `&str` (\"a\")",
                    "this is for `app::f(bool)`, which is used here (f(true))",
                ],
            ),
            (
                "fn f<T: type(Reflect)>(x: T): i32 { y: i32 = \"a\"; comptime if sizeof(T) == 4 { 1 } else { 2 } } fn g() { f(1); }",
                &["expected `i32`, and this is `&str` (\"a\")"],
            ),
            (
                "fn f<N: i32>(): i32 { comptime if 1 / N == 1 { 1 } else { 2 } } fn g() { f<0>(); }",
                &["division by zero (1 / N)", "this is for `app::f(0)`, which is used here (f<0>())"],
            ),
            // Its type is what is expected of it.
            (
                "fn f<T: type(Reflect)>(x: T) { y := comptime if T == i32 { 1 } else { 'a' }; }",
                &[
                    "this may give another type for other arguments, so its type must be known from around it; put it in a \
                     local that has a type (comptime if T == i32 { 1 } else { 'a' })",
                ],
            ),
            (
                "fn f<T: type(Reflect)>(x: T) { loop { break comptime if T == i32 { 1 } else { 'a' }; }; } fn g() { f(true); }",
                &[
                    "this gives a `char` here, and may give another type for other arguments, so its type must be \
                     known from around it; write the type where the value goes (comptime if T == i32 { 1 } else { 'a' })",
                    "this is for `app::f(bool)`, which is used here (f(true))",
                ],
            ),
            // `@error`
            ("fn f() { @error(\"no\"); }", &["no (@error(\"no\"))"]),
            ("fn f() { comptime if false { @error(\"no\"); } }", &[]),
            (
                "fn f<T: type(Reflect)>(x: T) { comptime if T != i32 { @error(typename(T)); } } fn g() { f(1); f(true); }",
                &["bool (@error(typename(T)))", "this is for `app::f(bool)`, which is used here (f(true))"],
            ),
            (
                "fn f<T: type(Reflect)>(x: T) { @error(typename(T)); }",
                &["this message depends on a parameter of the declaration it is in, and the call is reached for every \
                   one; put it in a `comptime if` (typename(T))"],
            ),
            // A closure is what its branch makes it.
            (
                "fn call<F: type(fn(): i32)>(f: F): i32 { f() }
                 fn f<T: type(Reflect)>(x: T): i32 { call(|| { comptime if T == i32 { y := x; 1 } else { y := x; 2 } }) }
                 fn g() { f(1); f(alloc(1)); }",
                &[
                    "`<closure>` does not implement `Call(struct {})` (call(|| { comptime if T == i32 { y := x; 1 } \
                     else { y := x; 2 } }))",
                    "this is for `app::f(*own i32)`, which is used here (f(alloc(1)))",
                ],
            ),
            // A method that only a vtable names, a drop, and a function value
            (
                "trait Speak { fn speak(x: &Self); }
                 impl<T: type(Reflect)> Speak for ?T { fn speak(x: &Self) { comptime if T == bool { @error(\"no\"); } } }
                 fn f(x: ?i32, y: ?bool) { a: &any(Speak) = &x; b: &any(Speak) = &y; }",
                &[
                    "no (@error(\"no\"))",
                    "this is for `<impl Speak for ?T>::speak(bool)`, which is used here (&y)",
                ],
            ),
            (
                "struct D(T: type(Reflect)) { x: T }
                 impl<T: type(Reflect)> Drop for D(T) { fn drop(x: &mut Self) { comptime if T == bool { @error(\"no\"); } } }
                 fn f(x: D(i32), y: D(bool)) {}",
                &["no (@error(\"no\"))", "this is for `<impl Drop for D(T)>::drop(bool)`, which is used here (})"],
            ),
            (
                "fn f<T: type(Reflect)>() { comptime if T == bool { @error(\"no\"); } } fn g() { x: fn() = f<bool>; }",
                &["no (@error(\"no\"))", "this is for `app::f(bool)`, which is used here (f<bool>)"],
            ),
        ],
    );
}

// rule: 4.6.9, 4.6.12, 7.0.5
#[test]
fn user_attributes() {
    let depends = |at: &str| {
        format!(
            "this attribute depends on a parameter; only those of a struct or a union, and of its fields, are computed \
             for each set of arguments ({at})"
        )
    };
    let drops = |ty: &str, at: &str| {
        format!(
            "an attribute is static data that nothing drops or changes, and a `{ty}` may have a `Drop` impl or an \
             `UnsafeCell` in it ({at})"
        )
    };
    each(
        "
            struct Name { to: &'static str }
            impl<T> Attribute(T) for Name {}
            struct Min(T: type) { value: T }
            impl<T: type(Copy, Sync, Reflect)> Attribute(T) for Min(T) {}
            struct Table {}
            impl Attribute(void) for Table {}
        ",
        &[
            (
                "[[Table {}]] struct S { [[Table {}]] x: i32, [[Min { value: 1.5 }]] y: i32, [[Min { value: 300 }]] z: u8 }",
                &[
                    "`Table` does not implement `Attribute(i32)` (Table {})",
                    "`Min(<float>)` does not implement `Attribute(i32)` (Min { value: 1.5 })",
                    "`300` does not fit `u8` (300)",
                ],
            ),
            (
                "[[5]] fn f([[Table]] x: i32) {}",
                &[
                    "`i32` does not implement `Attribute(void)` (5)",
                    "`type` does not implement `Attribute(i32)` (Table)",
                ],
            ),
            (
                "struct C { p: *i32 } impl<T> Attribute(T) for C {}",
                &["`C` must also implement `Sync`, which `Attribute` requires (Attribute(T))"],
            ),
            // It sees what is around the declaration, and the parameters known at compile time.
            (
                "fn f(a: i32, [[Min { value: a }]] b: i32) {}",
                &["cannot find `a` in this scope (a)"],
            ),
            (
                "[[Name { to: typename(T) }]] fn f<T: type(Reflect)>(x: T) {}",
                &[&depends("Name { to: typename(T) }")],
            ),
            (
                "struct L(N: usize) { x: i32 } impl<N: usize> L(N) { fn a([[Min { value: N }]] n: usize) {} [[Table {}]] fn b(x: &Self) {} }",
                &[&depends("Min { value: N }")],
            ),
            // One is static data.
            (
                "struct D {} impl Drop for D { fn drop(d: &mut D) {} } impl<T> Attribute(T) for D {} struct S { [[D {}]] x: i32 } fn f() { comptime { _ := @typeinfo(S); } }",
                &[&drops("D", "D {}")],
            ),
            (
                "use core::atomic::Atomic; struct A { a: Atomic(i32) } impl<T> Attribute(T) for A {} struct S { [[A { a: Atomic::new(1) }]] x: i32 }",
                &[&drops("A", "A { a: Atomic::new(1) }")],
            ),
            // Each is computed, read or not, and those of a generic type for each description.
            (
                "struct S { [[Min { value: 1 / 0 }]] x: i32 } fn f<T>([[Min { value: 2 / 0 }]] a: i32, x: T) {}",
                &["division by zero (1 / 0)", "division by zero (2 / 0)"],
            ),
            (
                "struct S(N: usize) { [[Min { value: 10 / N }]] x: usize } fn f() { comptime { _ := @typeinfo(S(2)); } }",
                &[],
            ),
            (
                "struct S(N: usize) { [[Min { value: 10 / N }]] x: usize } fn f() { comptime { _ := @typeinfo(S(0)); } }",
                &[
                    "division by zero (10 / N)",
                    "this is for `S(0)` (Min { value: 10 / N })",
                ],
            ),
            (
                "struct P { a: i32 } struct S(T: type) { [[{ p := P { a: 1 }; q := p; Min { value: p.a } }]] x: i32, y: T }",
                &["`p` was moved on line 9 (Min { value: p.a })"],
            ),
            (
                "struct S { [[Min { value: (@typeinfo(S).struct_type catch @panic(\"\")).fields.len() }]] x: usize }",
                &[
                    "the value of a value computed in `app::S` depends on itself (Min { value: (@typeinfo(S).struct_type catch @panic(\"\")).fields.len() })",
                ],
            ),
            // A reference to an object may be in data that is promoted.
            (
                "trait Id { fn id(x: &Self): i32; } struct A { n: i32 } impl Id for A { fn id(x: &Self): i32 { x.n } } const ALL: &[&any(Id, Sync)] = &[&A { n: 1 }, &A { n: 2 }]; comptime { if ALL[1].id() != 2 { @panic(\"\"); } }",
                &[],
            ),
        ],
    );
}

// rule: 7.0.5, 7.5.8
#[test]
fn comptime_blocks_on_their_own() {
    let small = "panic: a ring needs two slots (@panic(\"a ring needs two slots\"))";
    each(
        "struct Ring(T: type(Sized), N: usize) {
             items: [T; N],
             comptime { if N < 2 { @panic(\"a ring needs two slots\"); } }
         }
         trait Speak { fn speak(x: &Self); }
         impl<T: type(Sized), N: usize> Speak for Ring(T, N) { fn speak(x: &Self) {} }",
        &[
            // One in a module runs once, whatever uses it.
            (
                "struct H { a: u64, b: u32 } comptime { if sizeof(H) != 16 { @panic(\"no\"); } }",
                &[],
            ),
            (
                "struct H { a: u64, b: u32 } comptime { if sizeof(H) != 12 { @panic(\"no\"); } }",
                &["panic: no (@panic(\"no\"))"],
            ),
            (
                "mod m { comptime { @panic(\"no\"); } }",
                &["panic: no (@panic(\"no\"))"],
            ),
            // One in a type runs for each set of arguments, and once when it has no parameters.
            (
                "struct A { a: u8, comptime { @panic(\"no\"); } }",
                &["panic: no (@panic(\"no\"))"],
            ),
            (
                "fn f() { struct A { a: u8, comptime { @panic(\"no\"); } } }",
                &["panic: no (@panic(\"no\"))"],
            ),
            ("fn f(x: Ring(u8, 2), y: Ring(u16, 3)) {}", &[]),
            (
                "fn f(x: Ring(u8, 1)) {}",
                &[small, "this is for `Ring(u8, 1)`, which is used here (x)"],
            ),
            (
                "fn f(x: Ring(u8, 1), y: Ring(u8, 1)) {}",
                &[small, "this is for `Ring(u8, 1)`, which is used here (x)"],
            ),
            (
                "struct Two(N: usize) { r: [?Ring(u8, N); 3] }
                 fn size<N: usize>(): usize { sizeof(Two(N)) }
                 fn f(): usize { size<2>() + size<1>() }",
                &[small, "this is for `Ring(u8, 1)`, which this leads to (size<1>())"],
            ),
            // It does so when a layout is needed, and nothing needs one behind a pointer.
            (
                "fn f(x: *Ring(u8, 1), y: fn(Ring(u8, 1)), z: *[Ring(u8, 1)]): &'static str { typename(Ring(u8, 1)) }",
                &[],
            ),
            (
                "fn f(x: *own Ring(u8, 1)) {}",
                &[small, "this is for `Ring(u8, 1)`, which is used here (})"],
            ),
            (
                "fn f(x: *own [Ring(u8, 1)]) {}",
                &[small, "this is for `Ring(u8, 1)`, which is used here (})"],
            ),
            (
                "fn f(x: &[Ring(u8, 1)]) { y := &x[0]; }",
                &[small, "this is for `Ring(u8, 1)`, which is used here (f)"],
            ),
            (
                "fn f(x: &Ring(u8, 1)) { y: &any(Speak) = x; }",
                &[small, "this is for `Ring(u8, 1)`, which is used here (x)"],
            ),
            (
                "fn f(x: *Ring(u8, 1)): *Ring(u8, 1) { unsafe { core::ptr::offset(x, 1) } }",
                &[
                    small,
                    "this is for `Ring(u8, 1)`, which is used here (core::ptr::offset(x, 1))",
                ],
            ),
            // The layout is known in it.
            (
                "struct A(T: type(Sized)) { a: T, comptime { x: Self; if sizeof(Self) != 2 { @panic(\"no\"); } } } fn f(x: A(u16)) {}",
                &[],
            ),
            (
                "struct A(N: usize) { a: [u8; N], comptime { _ := sizeof(B(N)); } }
                 struct B(N: usize) { a: [u8; N], comptime { _ := sizeof(A(N)); } }
                 fn f(x: A(3)) {}",
                &[],
            ),
            (
                "struct A(N: usize) { a: u8, comptime { _ := sizeof(A(N + 1)); } } fn f(): usize { sizeof(A(1)) }",
                &[
                    "a `comptime` block of `A(1)` leads to itself with ever larger arguments: more than 512 times, or in types \
                   more than 64 deeper than here (sizeof(A(1)))",
                ],
            ),
            // It is checked once, for all arguments.
            (
                "struct A(T: type(Sized)) { a: T, comptime { x: i32 = true; } } fn f(x: A(u8), y: A(u16)) {}",
                &["expected `i32`, and this is `bool` (true)"],
            ),
            (
                "struct A(T: type) { a: *T, comptime { comptime if T == i32 {} } }",
                &["`T` does not implement `Reflect` (T)"],
            ),
            (
                "struct A(T: type(Sized, Reflect)) { a: T, comptime { comptime if T == i32 { @error(\"no\"); } } }
                 fn f(x: A(u8), y: A(i32)) {}",
                &[
                    "no (@error(\"no\"))",
                    "this is for `app::A(i32)`, which is used here (y)",
                ],
            ),
            // It gives nothing, and is no part of a function.
            ("comptime { 1 == 1 }", &["expected `void`, and this is `bool` (1 == 1)"]),
            (
                "struct A { a: u8, comptime { 1 == 1 } }",
                &["expected `void`, and this is `bool` (1 == 1)"],
            ),
            ("comptime { return; }", &["`return` outside of a function (return)"]),
            (
                "fn f(n: usize) { struct A { a: u8, comptime { if n == 1 {} } } }",
                &["`n` is from the function around this item, and an item in a function sees only other items (n)"],
            ),
        ],
    );
}

// rule: 7.0.5, 12.5.1
#[test]
fn constants_that_have_no_value_for_some_arguments() {
    each(
        "struct V(N: usize) { a: [u8; N] }
         impl<N: usize> V(N) {
             const OK: void = if N < 2 { @panic(\"two\"); };
             fn new(): Self { Self::OK; .{ a: [0 ** N] } }
         }
         trait Counted { const N: usize; const OK: void = if Self::N == 0 { @panic(\"none\"); }; fn go() { Self::OK; } }
         impl Counted for u8 { const N: usize = 0; }
         impl Counted for u16 { const N: usize = 1; }",
        &[
            (
                "fn f<N: usize>() { comptime { if N < 2 { @panic(\"two\"); } } } fn g() { f<2>(); f<1>(); }",
                &[
                    "panic: two (@panic(\"two\"))",
                    "this is for `app::f(1)`, which is used here (f<1>())",
                ],
            ),
            (
                "fn f<N: usize>(): usize { c := || { comptime { if N < 2 { @panic(\"two\"); } } 1 }; c() }
                 fn g(): usize { f<2>() + f<1>() }",
                &[
                    "panic: two (@panic(\"two\"))",
                    "this is for `app::f(1)`, which is used here (f<1>())",
                ],
            ),
            (
                "fn g() { x := V(2)::new(); y := V(1)::new(); }",
                &[
                    "panic: two (@panic(\"two\"))",
                    "this is for `<impl V(N)>::OK(1)`, which this leads to (V(1)::new())",
                ],
            ),
            (
                "fn g() { u16::go(); u8::go(); }",
                &[
                    "panic: none (@panic(\"none\"))",
                    "this is for `<u8 as Counted>::OK`, which this leads to (u8::go())",
                ],
            ),
        ],
    );
}

// rule: 7.2.5, 7.2.7, 10.16.4
#[test]
fn only_what_decides_is_filled_in() {
    let needs = |at: &str| format!("`T` needs `Reflect` among its bounds, since this depends on what `T` is ({at})");
    let hidden = "`T` does not implement `Reflect`";
    let with = "
        struct Keep(T: type, N: usize) { v: T }
        struct Hold(T: type) { v: T }
        fn is_i32<T: type(Reflect)>(x: &T): bool { comptime (T == i32) }
        const FIRST: Field = (@typeinfo(struct { &*own i32 }).struct_type catch @panic(\"no struct\")).fields[0];
    ";
    each(
        with,
        &[
            // A `drop` with a plain `T` never reads one, whatever else is known there.
            (
                "impl<T, N: usize> Drop for Keep(T, N) {
                     fn drop(k: &mut Self) { comptime if N == 0 { comptime if T == &*own i32 { x := **k.v; } } }
                 }
                 fn f(s: &*own i32) { k: Keep(&*own i32, 0) = Keep { v: s }; }",
                &[
                    &format!("{hidden} (T)"),
                    "this is for `<impl Drop for Keep(T, N)>::drop(&*own i32, 0)`, which is used here (})",
                ],
            ),
            (
                "impl<T> Drop for Hold(T) { fn drop(k: &mut Self) { r: &*own i32 = @field(k.v, FIRST); } }",
                &[&needs("@field(k.v, FIRST)")],
            ),
            (
                "impl<T> Drop for Hold(T) { fn drop(k: &mut Self) { r: &*own i32 = @field(k.v, \"0\"); } }",
                &[&needs("@field(k.v, \"0\")")],
            ),
            (
                "fn f<T, N: usize>(x: &T): bool { comptime if N == 0 { is_i32(x) } else { false } } fn g() { f<u8, 0>(&1); }",
                &[
                    &format!("{hidden} (is_i32(x))"),
                    "this is for `app::f(u8, 0)`, which is used here (f<u8, 0>(&1))",
                ],
            ),
            // It stays a parameter, so nothing is known of it but its bounds.
            (
                "fn f<T, N: usize>(x: &T): T { comptime if N == 0 { *x } else { loop {} } } fn g() { f<i32, 0>(&1); }",
                &[
                    "`*x` cannot be moved out of what a reference points at; borrow it, or exchange it with `take` or \
                     `replace` (*x)",
                    "this is for `app::f(i32, 0)`, which is used here (f<i32, 0>(&1))",
                ],
            ),
            // Whatever depends on it, and in any way
            ("fn f<T>(x: T) { @destruct(x); }", &[&needs("@destruct(x)")]),
            ("fn f<T>(): usize { @offsetof(T, \"a\") }", &[&needs("@offsetof(T, \"a\")")]),
            ("fn f<T>(): usize { @tagoffset(T) }", &[&needs("@tagoffset(T)")]),
            ("fn f<T>(): T { @construct(T, .{ \"a\" }, .{ 1 }) }", &[&needs("@construct(T, .{ \"a\" }, .{ 1 })")]),
            ("fn f<T>(x: T): i32 { match x { comptime t => 1 } }", &[&needs("match x { comptime t => 1 }")]),
            (
                "fn f<T: type(Sized)>(): i32 { comptime if sizeof(T) == 4 { 1 } else { 2 } }",
                &[&needs("sizeof(T) == 4")],
            ),
            (
                "fn f<T: type(Sized)>(): i32 { comptime match alignof(T) { 4 => 1, _ => 2 } }",
                &[&needs("alignof(T)")],
            ),
            ("fn f<T: type(Sized)>() { comptime for i in 0..sizeof(T) {} }", &[&needs("0..sizeof(T)")]),
            (
                "fn size<T: type(Sized)>(): usize { sizeof(T) }
                 fn f<T: type(Sized)>(): i32 { comptime if size<T>() == 4 { 1 } else { 2 } }",
                &[&needs("size<T>() == 4")],
            ),
            (
                "fn f<I: type(Iterator)>(x: I::Item): i32 { match x { comptime t => 1 } }",
                &["`I` needs `Reflect` among its bounds, since this depends on what `I` is (match x { comptime t => 1 })"],
            ),
            // What decides may depend on more once some of it is known.
            (
                "fn f<T: type(Sized), N: usize>(): i32 { comptime if { comptime if N == 0 { true } else { sizeof(T) == 4 } } { 1 } else { 2 } }
                 fn g() { f<u8, 0>(); f<u8, 1>(); }",
                &[
                    &needs("{ comptime if N == 0 { true } else { sizeof(T) == 4 } }"),
                    "this is for `app::f(u8, 1)`, which is used here (f<u8, 1>())",
                ],
            ),
            // The variants of a `?T` are those of any other.
            ("fn f<T>(x: ?T): i32 { match x { .{ comptime t: v } => 1 } } fn g() { f(1); f(\"a\"); }", &[]),
            ("fn f<T, N: usize>(x: [T; N]): i32 { comptime if N == 0 { 1 } else { 2 } } fn g() { f([1]); f([\"a\"]); }", &[]),
            // Its error is the same for each `T`.
            (
                "fn f<T, N: usize>(x: T): i32 { comptime if N == 0 { \"a\" } else { 2 } } fn g() { f<i32, 0>(1); f<u8, 0>(1); }",
                &[
                    "expected `i32`, and this is `&str` (\"a\")",
                    "this is for `app::f(i32, 0)`, which is used here (f<i32, 0>(1))",
                ],
            ),
        ],
    );
}

// rule: 5.8.3
#[test]
fn a_field_of_a_packed_struct_has_no_address() {
    let by_ref = |name: &str| {
        format!(
            "a field of a packed struct is not a place of its own, so nothing refers to it; match the struct itself, as \
             `*p` ({name})"
        )
    };
    let borrowed =
        |what: &str| format!("a field of a packed struct is not a place of its own, so it cannot be borrowed ({what})");
    let with = "
        struct(u8) P { m: u3, n: u5 }
        trait Up { fn up(x: &mut Self); fn seen(x: &Self) {} }
        impl Up for u3 { fn up(x: &mut Self) { *x += 1; } }
    ";
    each(
        with,
        &[
            ("fn f(p: &P) { P { m, n } := p; }", &[&by_ref("m"), &by_ref("n")]),
            (
                "fn f(p: &mut P) { match p { P { m: x | x, .. } => {} } }",
                &[&by_ref("m")],
            ),
            ("fn f(p: P) { P { m, n } := p; }", &[]),
            (
                "fn f(p: &P): u3 { match *p { P { m, .. } if m == 2 => m, _ => p.m } }",
                &[],
            ),
            ("fn f(p: &P) { &p.m; }", &[&borrowed("&p.m")]),
            ("fn f(p: &P) { @raw(p.m); }", &[&borrowed("@raw(p.m)")]),
            ("fn f(mut p: P) { p.m.up(); }", &[&borrowed("p.m")]),
            // Code that nobody writes the `&` of gets a copy.
            ("fn f(p: &P) { p.m.seen(); }", &[]),
        ],
    );
}

// rule: 7.7.28, 10.17.15
#[test]
fn a_bitcast_keeps_every_byte() {
    let open = |ty: &str, at: &str| {
        format!(
            "the size of `{ty}` is not known here, so nothing tells that `bitcast` keeps every byte; a `comptime if` \
             on it fills in what it depends on ({at})"
        )
    };
    each(
        "",
        &[
            (
                "fn f(): u64 { bitcast(u64, 1u8) }",
                &["`bitcast` is between types of one size, and `u8` has 1 bytes and `u64` has 8 (bitcast(u64, 1u8))"],
            ),
            (
                "fn f(s: &str): &i32 { unsafe { bitcast(&i32, s) } }",
                &[
                    "`bitcast` is between types of one size, and `&str` has 16 bytes and `&i32` has 8 (bitcast(&i32, s))",
                ],
            ),
            (
                "fn f<T: type(Bits), U: type(Bits)>(x: T): U { bitcast(U, x) }",
                &[&open("T", "bitcast(U, x)")],
            ),
            (
                "fn f<T>(p: *T): *u8 { unsafe { bitcast(*u8, p) } }",
                &[&open("*T", "bitcast(*u8, p)")],
            ),
            (
                "fn mk(): some(fn()) { || {} } fn f() { unsafe { bitcast(void, mk()); } }",
                &[&open("some(...) from mk", "bitcast(void, mk())")],
            ),
            ("fn f<T: type(Sized)>(p: *T): *u8 { unsafe { bitcast(*u8, p) } }", &[]),
            ("fn f<T>(p: *T): *mut T { unsafe { bitcast(*mut T, p) } }", &[]),
            ("fn f<T>(p: ?*own T): *T { unsafe { bitcast(*T, p) } }", &[]),
            ("fn f<T: type(Bits)>(x: T): T { bitcast(T, x) }", &[]),
            (
                "fn f<T: type(Bits, Reflect)>(x: T): u32 { comptime if sizeof(T) == 4 { bitcast(u32, x) } else { 0 } }",
                &[],
            ),
            (
                "fn f(): u32 { bitcast(u32, 1) } fn g(): f64 { bitcast(f64, 1u64) }",
                &[],
            ),
        ],
    );
}

// rule: 6.1.6
#[test]
fn a_fixed_constant_has_its_value() {
    let not =
        |ty: &str, value: &str, at: &str| format!("the `N` of `{ty}` is not `{value}`, which is asked for here ({at})");
    let open = |ty: &str, value: &str, at: &str| {
        format!("nothing tells here whether the `N` of `{ty}` is `{value}`, which is asked for ({at})")
    };
    let with = "
        trait Has { const N: i32 = 4; }
        struct S(K: i32) {}
        impl Has for i32 { const N: i32 = 3; }
        impl Has for u8 {}
        impl Has for bool { const N: i32 = code(); }
        impl Has for char { const N: i32 = code() + 1; }
        impl<K: i32> Has for S(K) { const N: i32 = K; }
        fn code(): i32 { 3 }
        fn three<T: type(Has(N = 3))>(x: T) {}
        fn same<K: i32, T: type(Has(N = K))>(x: T) {}
    ";
    each(
        with,
        &[
            (
                "fn f(x: S(3)) { three(1); three(x); same<4, u8>(1); y: &any(Has(N = 3)) = &1; }",
                &[],
            ),
            (
                "fn f<T: type(Has(N = 3))>(x: T, y: T) { three(x); same<3, T>(y); }",
                &[],
            ),
            ("fn f() { three(1u8); }", &[&not("u8", "3", "three(1u8)")]),
            ("fn f(x: S(2)) { three(x); }", &[&not("S(2)", "3", "three(x)")]),
            ("fn f(x: &i32): &any(Has(N = 5)) { x }", &[&not("i32", "5", "x")]),
            ("fn f(): some(Has(N = 5)) { 1 }", &[&not("i32", "5", "f")]),
            (
                "fn f<T: type(Has(N = 3))>(x: T) { same<4, T>(x); }",
                &[&not("T", "4", "same<4, T>(x)")],
            ),
            ("fn f<T: type(Has)>(x: T) { three(x); }", &[&open("T", "3", "three(x)")]),
            ("fn f<K: i32>(x: S(K)) { three(x); }", &[&open("S(K)", "3", "three(x)")]),
            // Code gives it.
            ("fn f() { three(true); }", &[]),
            ("fn f() { three('a'); }", &[&not("char", "3", "three('a')")]),
        ],
    );
}

// rule: 7.2.3, 7.5.12
#[test]
fn a_closure_known_early_takes_what_its_parameter_says() {
    each(
        "
            struct Held(T: type(Sized)) { x: T }
            fn run<R: type(Sized)>(comptime f: fn(&Held(u8), i64): R): R { f(&Held(u8) { x: 4 }, 5) }
        ",
        &[
            (
                "fn f() { a: u8 = run(|h, _| h.x); b: i64 = run(|h, n| n + (h.x as i64)); }",
                &[],
            ),
            ("fn f() { a: i64 = run(|_, n| if n == 0 { 1 } else { n }); }", &[]),
            (
                "fn f() { a: i64 = run(|h, _| h.x); }",
                &["expected `i64`, and this is `u8` (run(|h, _| h.x))"],
            ),
            (
                "fn f() { run(|h| h); }",
                &["expected `fn(&Held(u8), i64): _`, and this is `<closure>` (|h| h)"],
            ),
        ],
    );
}

// rule: 5.2.14, 7.2.3
#[test]
fn what_is_inferred_late_meets_its_bounds() {
    let with = "
        struct Two(T: type(Copy)) { x: T }
        fn any_value<T>(): T { loop {} }
    ";
    let not = |ty: &str, at: &str| {
        format!("`{ty}` does not implement `Copy`, which the parameter `T` of `Two` asks for ({at})")
    };
    each(
        with,
        &[
            (
                "fn f() { y := any_value(); z: ?Two(@typeof(y)) = .none; q: *own i32 = y; }",
                &[&not("*own i32", "Two(@typeof(y))")],
            ),
            (
                "fn f() { y := any_value(); z: ?Two(@typeof(y)) = .none; q: i32 = y; }",
                &[],
            ),
            (
                "fn f() { mut n := 1; c := || { n += 1; }; z: ?Two(@typeof(c)) = .none; }",
                &[&not("<closure>", "Two(@typeof(c))")],
            ),
            ("fn f() { n := 1; c := || n; z: ?Two(@typeof(c)) = .none; }", &[]),
        ],
    );
}

// rule: 6.2.6, 7.4.4
#[test]
fn what_an_impl_gives_needs_its_bounds() {
    let with = "
        struct K(T: type) { t: T }
        trait Has { const X: type; }
        fn dup<T: type(Copy)>(x: &T): T { *x }
        impl<T: type(Copy)> K(T) { const F: fn(&T): T = dup<T>; const N: i32 = 1; }
        const Bad = K(*own i32);
        const Good = K(i32);
        impl Has for i32 { const X: type = u8; }
        struct L(T: type) { t: T }
        impl<T: type(Has)> L(T) where T::X == i32 { const N: i32 = 1; }
    ";
    let not = |at: &str| format!("`*own i32` does not implement `Copy` ({at})");
    each(
        with,
        &[
            (
                "fn f(a: *own i32): *own i32 { K(*own i32)::F(&a) }",
                &[&not("K(*own i32)::F")],
            ),
            ("fn f(a: i32): i32 { K(i32)::F(&a) }", &[]),
            ("fn f(a: i32) { match a { Bad::N => {} _ => {} } }", &[&not("Bad::N")]),
            ("fn f(a: i32) { match a { Good::N => {} _ => {} } }", &[]),
            (
                "fn f(): i32 { L(i32)::N }",
                &["expected `i32`, and this is `u8` (L(i32)::N)"],
            ),
        ],
    );
}

// rule: 5.6.4, 7.7.1, 12.5.7
#[test]
fn what_no_code_can_be_made_for() {
    let large = "a value of the type `[u64; 4611686018427387904]` takes more bytes than an `isize` can count";
    let only = "a value of the type `type` exists only at compile time (x)";
    each(
        "const MANY: usize = 4611686018427387904;",
        &[
            ("fn f() { mut x: [u64; MANY]; }", &[&format!("{large} (x)")]),
            ("fn f(x: [u64; MANY]) {}", &[&format!("{large} (x)")]),
            (
                "fn f<T: type(Sized)>(): usize { mut x: [T; MANY]; 1 } fn g() { f<u8>(); f<u64>(); }",
                &[
                    &format!("{large} (x)"),
                    "this is for `app::f(u64)`, which is used here (f<u64>())",
                ],
            ),
            ("fn f() { mut x: type; }", &[only]),
            (
                "fn f() { x := comptime { mut t: type; t = i32; if t == i32 { 1 } else { 2 } }; }",
                &[],
            ),
        ],
    );
}

// rule: 7.2.5, 8.7.3, 9.14.3, 10.14.4
#[test]
fn what_a_branch_in_a_closure_changes_is_asked_again() {
    let with = "
        fn eat(x: *own i32) {}
        fn twice<F: type(fn())>(f: F) { f(); f(); }
        fn nothing<T>() {}
        struct W(F: type(fn())) { f: F }
        struct V(F: type) { f: F }
        impl<F: type(fn())> Iterator for V(F) {
            const Item: type = i32;
            fn next(w: &mut Self): ?i32 { (w.f)(); .none }
        }
        impl<F: type(fn())> Add(i32) for V(F) {
            const Output: type = i32;
            fn add(a: Self, b: i32): i32 { (a.f)(); b }
        }
        impl<F: type(fn())> V(F) { const N: i32 = 1; }
    ";
    let call = "`<closure>` does not implement `Call(struct {})`";
    let here = "this is for `app::f(0)`, which is used here (f(0))";
    // `USE` is what is done with `c`, a closure that takes `x` when `N` is 0.
    let cases = [
        ("twice(c);", call, "twice(c)"),
        ("d: *own any(fn()) = alloc(c);", call, "alloc(c)"),
        ("d: &any(fn()) = &c;", call, "&c"),
        (
            "d: fn() = c;",
            "only a closure with no captures is a function value",
            "c",
        ),
        ("w := W { f: c };", call, "W"),
        ("d := twice<@typeof(c)>;", call, "twice<@typeof(c)>"),
        ("n := V(@typeof(c))::N;", call, "V(@typeof(c))::N"),
        ("for i in (V { f: c }) {}", call, "(V { f: c })"),
        ("n := V { f: c } + 1;", call, "V { f: c } + 1"),
        ("a := [c ** 2];", "`<closure>` does not implement `Copy`", "c"),
        (
            "twice(|| c());",
            "`c` cannot be moved out of what a reference points at; borrow it, or exchange it with `take` or `replace`",
            "c",
        ),
        ("c(); c();", "`c` was moved on line 16", "c()"),
        (
            "nothing<W(@typeof(c))>();",
            "`<closure>` does not implement `Call(struct {}, Output = void)`, which the parameter `F` of `W` asks for",
            "W(@typeof(c))",
        ),
        (
            "mut w: ?W(@typeof(c));",
            "`<closure>` does not implement `Call(struct {}, Output = void)`, which the parameter `F` of `W` asks for",
            "W(@typeof(c))",
        ),
    ];
    let mut wrong = String::new();
    for (code, error, at) in cases {
        let text = format!(
            "{with}fn f(comptime N: i32) {{ x := alloc(1); c := || {{ comptime if N == 0 {{ eat(x); }} }}; {code} }}\n\
             fn g() {{ f(1); f(0); }}"
        );
        let mut p = file(&text);
        let found = p.errors(p.app);
        let wanted = [format!("{error} ({at})"), here.to_string()];
        if found != wanted {
            wrong.push_str(&format!("{code}\n  is\n    {}\n", found.join("\n    ")));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
    each(
        with,
        &[
            // A caller knows only what `some(...)` says.
            (
                "fn f(comptime N: i32): some(fn()) { x := alloc(1); move || { comptime if N == 0 { eat(x); } } }\n\
                 fn g() { f(1); f(0); }",
                &[&format!("{call} (f)"), "this is for `app::f(0)` (f)"],
            ),
            (
                "fn f(comptime N: i32): some(Copy) { x := alloc(1); move || { comptime if N == 0 { y := &x; } } }\n\
                 fn g() { f(1); f(0); }",
                &[
                    "`<closure>` does not implement `Copy` (f)",
                    "this is for `app::f(0)` (f)",
                ],
            ),
            // The second parameter is filled in after the first.
            (
                "fn f(comptime N: i32, comptime M: i32) {\n\
                     x := alloc(1);\n\
                     comptime if M == 1 { twice(|| { comptime if N == 0 { eat(x); } }); }\n\
                 }\n\
                 fn g() { f(1, 1); f(0, 2); f(0, 1); }",
                &[
                    &format!("{call} (twice(|| {{ comptime if N == 0 {{ eat(x); }} }}))"),
                    "this is for `app::f(0, 1)`, which is used here (f(0, 1))",
                ],
            ),
        ],
    );
}

// rule: 6.2.6, 7.2.3, 9.7.7, 10.14.4
#[test]
fn bounds_of_what_is_found_later() {
    let with = "
        trait Tr { fn m(x: &Self); }
        struct S(T: type) { t: ?T }
        impl<T: type(Copy)> Tr for S(T) { fn m(x: &Self) {} }
        fn wants<X: type(Tr)>(x: &X) {}
        fn dup<T: type(Copy)>(x: &T): T { *x }
        struct P { x: *own i32 }
        impl Add(P) for P { const Output: type = P; fn add(a: P, b: P): P { a } }
        const A(T: type(Copy)): type = ?T;
        struct At(T: type) { t: T }
        impl<T> Index(usize) for At(T) { const Output: type = T; fn index(x: &Self, i: usize): &T { &x.t } }
        impl<T: type(Copy)> IndexMut(usize) for At(T) { fn index_mut(x: &mut Self, i: usize): &mut T { &mut x.t } }
        union U { n: i32, none }
        struct One { u: U }
        impl Index(usize) for One { const Output: type = U; fn index(x: &Self, i: usize): &U { &x.u } }
        trait Has { const X: type; }
        impl Has for i32 { const X: type = *own i32; }
        impl Has for u8 { const X: type = u8; }
        fn gives<T: type(Has)>(x: T) where T::X: type(Copy) {}
    ";
    let not = |ty: &str, name: &str, at: &str| format!("`{ty}` does not implement `{name}` ({at})");
    each(
        with,
        &[
            // The only impl that can fit has a bound of its own.
            (
                "fn f() { mut s := S { t: .none }; wants(&s); s.t = alloc(1 as i32); }",
                &[&not("*own i32", "Copy", "wants(&s)")],
            ),
            ("fn f() { mut s := S { t: .none }; wants(&s); s.t = 1 as i32; }", &[]),
            (
                "fn f() { g := dup<*own i32>; }",
                &[&not("*own i32", "Copy", "dup<*own i32>")],
            ),
            (
                "fn f() { g: fn(&*own i32): *own i32 = dup; }",
                &[&not("*own i32", "Copy", "dup")],
            ),
            ("fn f(a: P, b: P) { r := a..+b; }", &[&not("P", "Copy", "a")]),
            (
                "fn f() { y := A(*own i32); }",
                &[
                    "`*own i32` does not implement `Copy`, which the parameter `T` of `A` asks for (A)",
                    "`A(*own i32)` is not a value (A(*own i32))",
                ],
            ),
            (
                "fn f(mut a: At(i32), mut b: At(*own i32)) { a[0] = 1; b[0] = alloc(1); }",
                &["`At(*own i32)` does not implement `IndexMut`, so what it gives cannot be changed (b[0])"],
            ),
            (
                "fn f(mut a: One) { r := &a[0].n; s := &mut a[0].n; }",
                &["`One` does not implement `IndexMut`, so what it gives cannot be changed (&mut a[0].n)"],
            ),
            (
                "fn f() { gives(1 as u8); gives(1 as i32); }",
                &[&not("*own i32", "Copy", "gives(1 as i32)")],
            ),
            (
                "fn f<T: type(Has, Reflect)>() { comptime if T::X == u8 {} x := u8::X; comptime if u8::Y == u8 {} }",
                &[
                    "`T::X` does not implement `Reflect` (T::X)",
                    "`u8::X` is not a value (u8::X)",
                    "`u8` has no associated item `Y` (u8::Y)",
                ],
            ),
            (
                "fn f<F: type(CallMut(struct {}, Output = void))>(f: F) { f(); }",
                &["`f` is not declared `mut` (f)"],
            ),
            (
                "fn f(g: &any(CallMut(struct {}, Output = void))) { g(); }",
                &["this is behind a `&`, so it cannot be changed (g)"],
            ),
        ],
    );
}

// rule: 10.15.2, 10.15.4
#[test]
fn borrows_in_what_is_decided_for_each_argument() {
    let hidden = "nothing is known here of how long a borrow in a type argument lasts, and this one goes to";
    let twice = format!("{hidden} where such a borrow is expected (}})");
    let lasting = format!("{hidden} what must last for the whole program (}})");
    each(
        "",
        &[
            (
                "fn f<T: type(Reflect)>(x: T): T { comptime if T == struct { &i32, &i32 } { mut v := x; v.0 = v.1; v } else { x } }
                 fn g(a: i32, b: i32) { f(.{ &a, &b }); }",
                &[&twice, "this is for `app::f(struct { &i32, &i32 })`, which is used here (f(.{ &a, &b }))"],
            ),
            (
                "fn f<T: type(Reflect)>(x: T): &'static i32 { comptime if T == &i32 { x } else { &3 } } fn g(a: i32) { f(&a); }",
                &[&lasting, "this is for `app::f(&i32)`, which is used here (f(&a))"],
            ),
            (
                "fn f<T: type(Reflect, 'static)>(x: T): &'static i32 { comptime if T == &i32 { x } else { &3 } } fn g() { f(&5); }",
                &[],
            ),
            // What is moved depends on what it is.
            (
                "fn f<T: type(Reflect)>(x: T): T { y := x; comptime if T == i32 { x } else { x } } fn g() { f(1); f(alloc(1)); }",
                &["`x` was moved on line 2 (x)", "this is for `app::f(*own i32)`, which is used here (f(alloc(1)))"],
            ),
        ],
    );
}

// rule: 10.15.2
#[test]
fn bounds_hold_in_what_is_decided_for_each_argument() {
    let with = "
        trait Take(T: type) { fn take(x: &mut Self, v: T); }
        struct Bag('o) { last: &'o i32 }
        impl<'o> Take(&'o i32) for Bag('o) { fn take(b: &mut Self, v: &'o i32) { b.last = v; } }
    ";
    let leaves = "`n` does not live long enough: this borrow of it goes to what lasts longer (&n)";
    each(
        with,
        &[
            (
                "fn f<'a, T: type(Reflect, Take(&'a i32))>(t: &mut T, v: &'a i32) { t.take(v); comptime if T == i32 {} else { t.take(v); } }
                 fn g(a: i32, b: i32) { mut bag := Bag { last: &a }; f(&mut bag, &b); }",
                &[],
            ),
            (
                "fn f<'a, T: type(Reflect, Take(&'a i32))>(t: &mut T) { n := 3; t.take(&n); comptime if T == i32 {} }
                 fn g(a: i32) { mut bag := Bag { last: &a }; f(&mut bag); }",
                &[leaves, "this is for `app::f(Bag)`, which is used here (f(&mut bag))"],
            ),
            (
                "fn f<'a, F: type(Reflect, mut fn(&'a i32))>(mut f: F, v: &'a i32) { f(v); comptime if F == i32 {} else { f(v); } }
                 fn g(a: i32, b: i32) { mut kept: &i32 = &a; f(|x| { kept = x; }, &b); }",
                &[],
            ),
            (
                "fn f<'a, F: type(Reflect, mut fn(&'a i32))>(mut f: F, v: &'a i32) { n := 3; f(&n); comptime if F == i32 {} }
                 fn g(a: i32, b: i32) { mut kept: &i32 = &a; f(|x| { kept = x; }, &b); }",
                &[
                    leaves,
                    "this is for `app::f(<closure>)`, which is used here (f(|x| { kept = x; }, &b))",
                ],
            ),
            (
                "fn f<F: type(Reflect, fn(&i32): &i32)>(f: F, v: &i32): &'v i32 { n := 3; f(&n); comptime if F == i32 { v } else { f(v) } }
                 fn g(a: i32) { f(|x| x, &a); }",
                &[],
            ),
        ],
    );
}

// rule: 12.5.6
#[test]
fn generic_code_without_an_end() {
    let endless = |what: &str, at: &str| {
        format!(
            "`{what}` leads to itself with ever larger arguments: more than 512 times, or in types more than 64 deeper \
             than here ({at})"
        )
    };
    each(
        "",
        &[
            (
                "fn f<T>(x: &T) { f(&x); } fn g() { f(&1); }",
                &[&endless("app::f(i32)", "f(&1)")],
            ),
            (
                "fn f<N: i32>(): i32 { comptime if N == 1 { 1 } else { f<(N + 1)>() } } fn g() { f<-300>(); f<2>(); }",
                &[&endless("app::f(2)", "f<2>()")],
            ),
            (
                "fn f<N: i32>(): i32 { comptime if N == 500 { 1 } else { f<(N + 1)>() } } fn g() { f<0>(); }",
                &[],
            ),
        ],
    );
}

// rule: 5.6.1, 5.6.4, 5.6.5, 7.5.2, 7.5.4, 7.5.7, 7.7.11, 7.7.12, 7.7.20, 7.7.25, 7.7.32, 7.8.7, 7.8.18, 9.12.16,
// 9.12.17, 12.5.8
#[test]
fn copies_and_fields() {
    each(
        "",
        &[
            (
                "pub fn main() { comptime for mut x in [1, 2] { } }",
                &["a `comptime for` gives each item one name, which is not `mut`, or `_` (mut x)"],
            ),
            (
                "pub fn main() { a := comptime for x in [1, 2] { break x; }; }",
                &[
                    "`break` with a value is only allowed in a `loop` (break x)",
                    "here `x` is `1` (break x)",
                ],
            ),
            (
                "pub fn main() { a := [1, 2]; comptime for x in a { } b: i32 = 5; comptime if b == 2 {} }",
                &[
                    "`a` has its value only when the code runs, and this is computed before; one declared by `comptime a := ...` is known then (a)",
                    "`b` has its value only when the code runs, and this is computed before; one declared by `comptime b := ...` is known then (b)",
                ],
            ),
            (
                "pub fn main() { comptime for x in 5 { } comptime for f in 1.0..2.0 {} }",
                &[
                    "a `comptime for` goes through an array, a slice, or a range of integers, and this is `i32` (5)",
                    "a `comptime for` goes through an array, a slice, or a range of integers, and this is `Range(f64)` (1.0..2.0)",
                ],
            ),
            (
                "pub fn main() { comptime for t in [i32, bool, f64] { x: t = 5; } comptime for i in [3, 4] { comptime if i == 4 { y: bool = 1; } } }",
                &[
                    "expected `bool`, and this is `<integer>` (5)",
                    "here `t` is `bool` (5)",
                    "expected `bool`, and this is `<integer>` (1)",
                    "here `i` is `4` (1)",
                ],
            ),
            ("pub fn main() { x := i32; }", &["`i32` is not a value (i32)"]),
            (
                "pub fn main() { x := comptime i32; f := comptime @typeinfo(i32); }",
                &[
                    "a value of the type `type` exists only at compile time; give it a name by `comptime name := ...` (comptime i32)",
                    "a value of the type `TypeInfo` exists only at compile time; give it a name by `comptime name := ...` (comptime @typeinfo(i32))",
                ],
            ),
            (
                "struct P { a: i32 } pub fn main() { f := (@typeinfo(P).struct_type catch @panic(\"no struct\")).fields; }",
                &[
                    "a value of the type `&[Field]` exists only at compile time; give it a name by `comptime name := ...` ((@typeinfo(P).struct_type catch @panic(\"no struct\")).fields)",
                ],
            ),
            (
                "struct P { a: i32 } fn n(i: usize): &'static str { (@typeinfo(P).struct_type catch @panic(\"no struct\")).fields[i].name }",
                &[
                    "`i` has its value only when the code runs, and this is computed before; a parameter written `comptime i` is known then (i)",
                ],
            ),
            (
                r#"struct P { a: i32 } pub fn main() { p := P { a: 1 }; x := @field(p, Field::def("z", i32)); y := @field(p, "z"); }"#,
                &[
                    r#"`P` has no field `z` (Field::def("z", i32))"#,
                    r#"`P` has no field `z` ("z")"#,
                ],
            ),
            (
                "struct P { a: i32 } fn f(n: &str) { p := P { a: 1 }; x := @field(p, n); }",
                &[
                    "`n` has its value only when the code runs, and this is computed before; a parameter written `comptime n` is known then (n)",
                ],
            ),
            (
                "struct P { a: i32 } pub fn main() { p := P { a: 1 }; x := @field(p, 1); }",
                &["this names no field: it takes a `Field`, a `&str`, or the tag of a union, and is `i32` (1)"],
            ),
            (
                r#"mod g { pub struct H { pub max: f32, cur: f32 } pub fn make(): H { H { max: 1.0, cur: 1.0 } } } pub fn main() { h := g::make(); c := @field(h, Field::def("cur", f32)); }"#,
                &[r#"the field `cur` of `H` is private (Field::def("cur", f32))"#],
            ),
            (
                r#"struct P { a: i32 } pub fn main() { p := P { a: 1 }; x := @field(p, Field::def("a", bool)); }"#,
                &[r#"this `Field` gives `a` the type `bool`, and that field is a `i32` (Field::def("a", bool))"#],
            ),
            (
                "struct P { a: i32 } struct Q { a: i32 } pub fn main() { q := Q { a: 1 }; x := @field(q, (@typeinfo(P).struct_type catch @panic(\"no struct\")).fields[0]); }",
                &[
                    "the `Field` `a` belongs to `P`, and not to `Q` ((@typeinfo(P).struct_type catch @panic(\"no struct\")).fields[0])",
                ],
            ),
            (
                r#"struct P { a: i32, b: i32 } pub fn main() { p := P { a: 1, b: 2 }; x := @field(p, comptime { mut f := (@typeinfo(P).struct_type catch @panic("no struct")).fields[0]; f.name = "b"; f }); }"#,
                &[
                    r#"this `Field` was changed after it was taken from a description of `P` (comptime { mut f := (@typeinfo(P).struct_type catch @panic("no struct")).fields[0]; f.name = "b"; f })"#,
                ],
            ),
            (
                r#"const F: Field = Field { name: "a", ty: i32, attrs: .{ all: &[] }, owner: void, index: 0 };"#,
                &[
                    "the field `owner` of `Field` is private (owner)",
                    "the field `index` of `Field` is private (index)",
                ],
            ),
            (
                "fn f<T>(x: T): i32 { comptime if T == i32 { 1 } else { 2 } } fn g<T>(x: &T): bool { comptime for f in (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields {} true }",
                &[
                    "`T` does not implement `Reflect` (T)",
                    "`T` does not implement `Reflect` (@typeinfo(T))",
                ],
            ),
            (
                "fn f<T: type(Reflect)>(x: &T) { y: (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields[0].ty; }",
                &[
                    "this type depends on the parameters of the declaration it is in, so it has to be a call of a function, or a name that `comptime` declares, as in `comptime U := ...;` ((@typeinfo(T).struct_type catch @panic(\"no struct\")).fields[0].ty)",
                ],
            ),
            (
                "fn f<T: type(Reflect)>(x: &T) { comptime for f in (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields { @field(x, f); } } pub fn main() { f(&5); }",
                &[
                    "panic: no struct (@panic(\"no struct\"))",
                    "this is for `app::f(i32)`, which is used here (f(&5))",
                ],
            ),
            (
                "struct P { a: i32, b: bool } fn sum<T: type(Reflect)>(x: &T): i32 { mut s: i32 = 0; comptime for f in (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields { s += @field(x, f); } s } pub fn main() { sum(&P { a: 1, b: true }); }",
                &[
                    "there is no `+` for `i32` and `bool` (s += @field(x, f))",
                    "here `f` is the `Field` `b` (s += @field(x, f))",
                    "this is for `app::sum(P)`, which is used here (sum(&P { a: 1, b: true }))",
                ],
            ),
            (
                "pub fn main() { comptime match true { comptime t => {} } }",
                &[
                    "a `comptime` pattern is for a `match` at run time; a `comptime match` knows which arm it takes (comptime t)",
                ],
            ),
            (
                "pub fn main() { comptime for i in 0..70000 { } comptime for i in 0..300 { comptime for j in 0..300 { } } }",
                &[
                    "with this, one body has more than 65536 copies of what a `comptime for` or a `comptime` pattern writes out (comptime for i in 0..70000 { })",
                    "with this, one body has more than 65536 copies of what a `comptime for` or a `comptime` pattern writes out (comptime for j in 0..300 { })",
                    "here `i` is `217` (comptime for j in 0..300 { })",
                ],
            ),
            (
                r#"struct P { a: i32, b: i32 } pub fn main() { p := @construct(P, .{ "a" }, .{ 1 }); q := @construct(P, .{ "a", "a" }, .{ 1, 2 }); r := @construct(P, .{ "a", "b" }, .{ 1 }); s := @construct(P, .{ "a", "b" }, .{ 1, true }); t := @construct(P, .{ "a", "b" }, 5); }"#,
                &[
                    r#"missing in this `P`: `b` (.{ "a" })"#,
                    r#"the field `a` is given twice (.{ "a", "a" })"#,
                    "2 fields are named, and 1 values are given (.{ 1 })",
                    "expected `i32`, and this is `bool` (true)",
                    "this needs a tuple of the values, and is `<integer>` (5)",
                ],
            ),
            (
                r#"struct(u8) F { a: u4, b: u4 } pub fn main() { x := @offsetof(F, "a"); y := @tagoffset(F); }"#,
                &[
                    r#"a field of a packed struct starts at a bit, so it has no offset in bytes ("a")"#,
                    "`@tagoffset` needs a union with a tag, and this is `F` (F)",
                ],
            ),
            (
                "struct P { a: i32 } fn f() { for f in (@typeinfo(P).struct_type catch @panic(\"no struct\")).fields.iter() {} }",
                &[
                    "a value of the type `SliceIter(Field)` exists only at compile time; `comptime for` goes through an array or a slice of them ((@typeinfo(P).struct_type catch @panic(\"no struct\")).fields.iter())",
                ],
            ),
            (
                "struct P { a: i32 } fn f() { match @typeinfo(P) { TypeInfo { struct_type: s } => {}, _ => {} } }",
                &[
                    "a value of the type `TypeInfo` exists only at compile time; `comptime match` takes it apart (@typeinfo(P))",
                ],
            ),
            (
                "fn pick(big: bool): type { if big { i64 } else { u8 } } fn f(b: bool) { x: pick(b) = 1; y: 5 = 1; }",
                &[
                    "`b` has its value only when the code runs, and this is computed before; a parameter written `comptime b` is known then (b)",
                    "`5` is not a type (5)",
                ],
            ),
            (
                "fn g(): usize { 1 / 0 } fn f() { n: [u8; g()] = []; }",
                &[
                    "division by zero, while computing `g()` (1 / 0)",
                    "this is computed here (g())",
                ],
            ),
            (
                "fn g(): usize { x: i32 = true; 1 } fn f() { n: [u8; g()] = []; }",
                &[
                    "expected `i32`, and this is `bool` (true)",
                    "`g()` cannot be computed, since something that it needs has an error (g())",
                ],
            ),
            (
                "fn h(): type { h() } fn f() { x: h() = 1; }",
                &[
                    "this takes more than 512 calls inside one another, while computing `h()` (h())",
                    "this is computed here (h())",
                ],
            ),
            (
                "struct S {} impl Drop for S { fn drop(x: &mut Self) {} } fn eat(s: S) {} pub fn main() { s := S {}; comptime for i in 0..3 { eat(s); } }",
                &["`s` was moved on line 2 (eat(s))"],
            ),
            (
                "pub fn main() { x := 5; y: @typeof(x) = 7u8; z: @typeof(x + 1) = 5; comptime if @typeof(x) == u8 { w: bool = 3; } }",
                &["expected `bool`, and this is `<integer>` (3)"],
            ),
            (
                "union U { a: i32, b: bool } fn f(u: &U) { match u { .{ comptime t: x } => { y: i32 = *x; } } }",
                &["expected `i32`, and this is `bool` (*x)", "here `t` is `.b` (*x)"],
            ),
            (
                "union U { a: i32, b: bool, c } fn f(u: U): i32 { match u { .c => 1, .{ b: true } => 1, .{ b: false } => 2, .{ comptime t: x } => x } } fn g(u: U): i32 { match u { .{ comptime t: x } if false => 1 } } fn h(b: ?bool): i32 { match b { .none => 0, .{ comptime t: true } => 1 } }",
                &[
                    "the `match` does not cover `_` (u)",
                    "the `match` does not cover `false!` (b)",
                ],
            ),
            (
                "fn f<T>(u: ?T): i32 { match u { .{ comptime t: _ } => 1 } } fn g<T>(u: ?T) { match u { .{ comptime t: _ } => {} } } pub fn main() { f(?i32::none); }",
                &["`?i32::none` is not a value (?i32::none)"],
            ),
        ],
    );
}

// rule: 7.2.5, 7.6.4, 7.6.5
#[test]
fn arguments_known_at_compile_time() {
    each(
        "struct P { a: i32 } fn f(comptime p: P): i32 { p.a } fn n(comptime s: &str): usize { s.len() } \
         fn has(comptime info: TypeInfo): bool { true } fn give<T>(comptime info: TypeInfo, x: T): T { x }",
        &[
            ("fn g(): i32 { f(P { a: 1 }) }", &[]),
            // A type that is not known yet is told by the argument.
            (
                "fn all<T>(comptime xs: &[T], y: T) {} fn g() { all(&[1u8, 2], 3); }",
                &[],
            ),
            (
                "fn all<T>(comptime xs: &[T], y: T) {} fn g() { all(3, 4); all(&[\"a\"], 4); }",
                &[
                    "expected `&[_]`, and this is `i32` (3)",
                    "expected `&str`, and this is `<integer>` (4)",
                ],
            ),
            (
                "fn g(x: i32): i32 { f(P { a: x }) }",
                &[
                    "`x` has its value only when the code runs, and this is computed before; a parameter written `comptime x` is known then (x)",
                ],
            ),
            (
                "fn g(): i32 { f(3) + f(\"x\") }",
                &[
                    "expected `P`, and this is `<integer>` (3)",
                    "expected `P`, and this is `&str` (\"x\")",
                ],
            ),
            ("fn g(): i32 { f(P { a: 1 / 0 }) }", &["division by zero (1 / 0)"]),
            // The argument of a type is a number.
            (
                "struct S(p: P) { a: i32 }",
                &[
                    "a parameter cannot have the type `P`: an argument is a type, an integer, a `bool`, a `char`, or a value of an all-void union (P)",
                ],
            ),
            // One that depends on a parameter looks at it.
            (
                "fn g<T>(): bool { has(@typeinfo(T)) }",
                &["`T` does not implement `Reflect` (@typeinfo(T))"],
            ),
            // What the call gives is known where the function says so.
            ("fn g<T: type(Reflect)>(): bool { x := has(@typeinfo(T)); not x }", &[]),
            (
                "fn g<T: type(Reflect)>(): i32 { x: i32 = give(@typeinfo(T), 1); x }",
                &[],
            ),
            (
                "fn g<T: type(Reflect)>(): i32 { x := give(@typeinfo(T), 1); x }",
                &[
                    "this may give another type for other arguments, so its type must be known from around it; put it in a local that has a type (give(@typeinfo(T), 1))",
                ],
            ),
        ],
    );
}

// rule: 5.5.1, 6.1.2, 6.1.4
#[test]
fn items_of_a_type_that_a_call_gives() {
    let with = "
        fn Fits(comptime n: usize): type(Int, Default) { int_of(false, n as u32) }
        fn Pick(T: type): type { union { a: T, b } }
        trait Has { const O: type; }
        impl Has for u4 { const O: type = i32; }
    ";
    each(
        with,
        &[
            ("fn f<N: usize>(): Fits(N) { Fits(N)::default() }", &[]),
            ("fn f<N: usize>(): Fits(N) { (Fits(N) as Default)::default() }", &[]),
            (
                "fn f(comptime n: usize): Fits(n) { Fits(n)::default() } fn g(): u4 { f(4) }",
                &[],
            ),
            (
                "const M: u5 = Fits(5)::MAX; fn f(): u5 { (Fits(5))::MIN + int_of(false, 5)::default() }",
                &[],
            ),
            ("fn f(x: [u8; Fits(2)::MAX as usize]): [u8; 3] { x }", &[]),
            ("fn f(x: Fits(4)::O): i32 { x }", &[]),
            ("fn f(): Pick(i32) { Pick(i32)::b }", &[]),
            (
                "fn f() { Fits(5)::nope; }",
                &["`u5` has no associated item `nope` (Fits(5)::nope)"],
            ),
            ("fn g(): i32 { 1 } fn f() { g()::x; }", &["`g()` is not a value (g())"]),
        ],
    );
}

// rule: 5.6.6, 7.6.9
#[test]
fn an_argument_with_an_error_is_the_only_error() {
    let with = "
        fn Fits(comptime n: usize): type(Int, Default) { int_of(false, (n + 1) as u32) }
        fn f(comptime n: usize, x: i32): i32 { x }
        fn h<N: usize>(x: i32): i32 { x }
    ";
    let nope = "cannot find `nope` in this scope (nope)";
    each(
        with,
        &[
            (
                "fn a() { const T: type = comptime Fits(nope); y: u16 = T::default(); }",
                &[nope],
            ),
            ("const T: type = Fits(nope); fn a() { y: u16 = T::default(); }", &[nope]),
            ("fn a() { y: u16 = Fits(nope)::default(); }", &[nope]),
            ("fn a() { g: fn(i32): i32 = h<nope>; h<nope>(1); }", &[nope, nope]),
            // The other arguments are still looked at.
            (
                "fn a() { f(nope, { y: bool = 1; 2 }); }",
                &[nope, "expected `bool`, and this is `<integer>` (1)"],
            ),
        ],
    );
}

// rule: 7.6.3, 7.7.29, 7.7.33
#[test]
fn addresses_and_files() {
    each(
        "",
        &[
            ("fn f(a: usize): ?*u32 { ptr_from_addr(a) }", &[]),
            (
                "const P: ?*u32 = ptr_from_addr(16);",
                &["an address is not known at compile time (ptr_from_addr(16))"],
            ),
            (
                "fn f(a: usize): ?*[u8] { ptr_from_addr(a) }",
                &["`[u8]` does not implement `Sized` (ptr_from_addr(a))"],
            ),
            ("fn f(): &'static [u8] { @embed(\"app.hxl\") }", &[]),
            (
                "fn f(comptime p: &str): &'static [u8] { @embed(p) } fn g() { f(\"app.hxl\"); }",
                &[],
            ),
            (
                "fn f() { @embed(\"nope\"); }",
                &["cannot read the file `nope`, whose path is relative to this source file (\"nope\")"],
            ),
            (
                "fn f(p: &str) { @embed(p); }",
                &[
                    "`p` has its value only when the code runs, and this is computed before; a parameter written `comptime p` is known then (p)",
                ],
            ),
            (
                "fn f() { @embed(3); }",
                &["expected `&str`, and this is `<integer>` (3)"],
            ),
        ],
    );
}

/// The one in a module that is a directory is relative to its own file, and a program in
/// which another package has no error shows only the error there is.
#[test]
fn files_of_a_program() {
    let mut p = files(&[
        (
            "app.hxl",
            "const A: usize = sub::ALL.len(); fn f(x: [u8; A]): [u8; 3] { x }",
        ),
        (
            "app/sub.hxl",
            "pub const ALL: &'static [u8] = @embed(\"sub/data.bin\");",
        ),
        ("app/sub/data.bin", "abc"),
    ]);
    assert_eq!(p.errors(p.app), [""; 0]);

    // The error behind the length is one of the syntax.
    let mut p = file("mod sub; const A: usize = sub::ALL.len(); fn f(x: [u8; A]) {}");
    assert_eq!(p.errors(p.app).len(), 2);

    let mut p = file("fn b(): i32 { y: i32 = true; 1 } pub fn main() { b(); }");
    let other =
        p.db.add_given("other", &[("other.hxl", "pub fn f() {}")])
            .expect("a new name");
    p.db.add_dependency(p.app, other).expect("no cycle");
    let found = p.db.all_diagnostics(&[p.app, other]);
    let shown: Vec<String> = found.iter().map(|error| error.kind.to_string()).collect();
    assert_eq!(shown, ["expected `i32`, and this is `bool`"]);
}

// rule: 5.4.5, 5.5.1, 5.5.2, 5.5.3, 7.5.7, 7.6.9, 7.6.10, 7.6.11, 10.15.10
#[test]
fn calls_in_types() {
    let needs_call = "depends on the parameters of the declaration it is in, so here it has to be a call of a function";
    each(
        "fn pack<T: type(Sized)>(x: &T): [u8; sizeof(T)] { [7 ** sizeof(T)] } \
         trait A { const N: usize; } trait B { const N: usize; } fn div(x: usize): usize { 10 / x } \
         fn Id(T: type(Sized)): type(Sized) { T } fn Any(T: type): type { T }",
        &[
            ("fn f(): [u8; 8] { pack(&1i64) }", &[]),
            // A borrow comes back out of a call that code makes as it went in.
            (
                "fn Or(T: type(Sized, Reflect)): type(Sized) { if T == void { u8 } else { Id(T) } } \
                 fn g<T: type(Sized, Reflect)>(comptime f: fn(): T): Or(T) { comptime if T == void { 0 } else { f() } } \
                 fn text(): &'static str { \"a\" } const X: &'static str = g(text); const N: [u8; 1] = [0 ** X.len()];",
                &[],
            ),
            // What a list of functions is written as tells what these take.
            (
                "fn a(x: u8, y: &u32) { _ := x; _ := y; } fn b(x: u8, y: &u32) { _ := x; _ := y; } \
                 fn all<T, S, P: usize>(comptime x: [fn(T, &S); P]): [T; P] { _ := x; @panic(\"\") } \
                 fn f(): [u8; 2] { all([a, b]) } fn g(): [u8; 2] { all([a, |x: u8, y: &u8| {}]) }",
                &["expected `fn(u8, &u32): void`, and this is `<closure>` (|x: u8, y: &u8| {})"],
            ),
            (
                "fn size<D: usize>(x: [u32; D]): usize { x[0] as usize } \
                 fn g<D: usize>(comptime x: [u32; D]): [u8; size<D>(x)] { [0 ** size<D>(x)] } \
                 fn f(): [u8; 3] { g([3, 1]) } fn h(): [u8; 4] { g([3, 1]) }",
                &["expected `[u8; 4]`, and this is `[u8; 3]` (g([3, 1]))"],
            ),
            (
                "fn f() { a: [u8; 4] = pack(&1i64); }",
                &["expected `[u8; 4]`, and this is `[u8; 8]` (pack(&1i64))"],
            ),
            // Two calls are the same when their functions and arguments are.
            ("fn f<U: type(Sized)>(x: &U): [u8; sizeof(U)] { pack(x) }", &[]),
            (
                "fn f<U: type(Sized)>(x: &U): [u8; sizeof(?U)] { pack(x) }",
                &["expected `[u8; sizeof(?U)]`, and this is `[u8; sizeof(U)]` (pack(x))"],
            ),
            (
                "fn f<T: type(Sized)>(): [u8; sizeof(T)] { [7 ** 4] }",
                &["expected `[u8; sizeof(T)]`, and this is `[u8; 4]` ([7 ** 4])"],
            ),
            // So the constants of two traits differ, whatever their names are.
            (
                "fn a<T: type(A)>(): [u8; T::N] { [0 ** T::N] } fn b<T: type(B)>(): [u8; T::N] { [0 ** T::N] } \
                 fn f<T: type(A, B)>() { mut x := a<T>(); x = b<T>(); }",
                &["expected `[u8; T::N]`, and this is `[u8; T::N]` (b<T>())"],
            ),
            // What a function computes says nothing but what its bound does.
            (
                "fn f<T: type(Sized)>(x: Id(T)): T { x }",
                &["expected `T`, and this is `Id(T)` (x)"],
            ),
            ("fn f<T: type(Sized)>(x: Id(T)): Id(T) { y := x; y }", &[]),
            (
                "fn f<T: type(Sized)>(x: Id(T)) { y := x; z := x; }",
                &["`x` was moved on line 2 (x)"],
            ),
            (
                "fn f<T: type(Sized)>(x: Any(T)) {}",
                &[
                    "a value of `Any(T)` is held here, and it may have no fixed size; ask for one with `type(Sized)` (x)",
                ],
            ),
            (
                "fn f(x: Any(str)) {}",
                &["`str` has no fixed size, so it can only be behind a reference or a raw pointer (Any(str))"],
            ),
            (
                "fn g<T: type(Sized)>(x: Id(T)) {} fn f() { g(5); }",
                &["cannot infer a type here; write it (g(5))"],
            ),
            // Its bound holds for each type that it gives.
            (
                "fn C(T: type(Sized)): type(Copy) { T }",
                &["`T` does not implement `Copy` (T)"],
            ),
            (
                "fn C(b: bool): type(Copy) { t: type = if b { *own i32 } else { i32 }; t } fn f(x: C(false), y: C(true)) {}",
                &[
                    "`*own i32` does not implement `Copy`, which `C(true)` is declared with (C)",
                    "this needs `C(true)` (C(true))",
                ],
            ),
            // One with nothing to be known is any code, and another has to be a call.
            (
                "struct P { a: i32 } struct S { x: (@typeinfo(P).struct_type catch @panic(\"no struct\")).fields[0].ty, y: [u8; [1, 2].len()] }",
                &[],
            ),
            (
                "struct S(T: type(Reflect)) { a: [u8; (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields.len()] }",
                &[&format!(
                    "`(@typeinfo(T).struct_type catch @panic(\"no struct\")).fields.len()` {needs_call}, or a name that `comptime` declares, as in `comptime n := (@typeinfo(T).struct_type catch @panic(\"no struct\")).fields.len();` ((@typeinfo(T).struct_type catch @panic(\"no struct\")).fields.len())"
                )],
            ),
            (
                "fn f(n: usize, x: [u8; n]) {}",
                &["`n` is not a value known at compile time (n)"],
            ),
            // An error is told where it is, and then where that is asked for.
            (
                "struct S(N: usize) { a: [u8; div(N)] } fn f(x: S(0)) {}",
                &[
                    "division by zero, while computing `div(0)` (10 / x)",
                    "this is computed here (f)",
                ],
            ),
            (
                "struct S { a: [u8; div(0)] }",
                &[
                    "division by zero, while computing `div(0)` (10 / x)",
                    "this is computed here (div(0))",
                ],
            ),
            ("struct S { a: [u8; sizeof(S)] }", &["`S` depends on itself (S)"]),
            (
                "fn G(n: usize): type { G(n + 1) } fn f(x: G(3)) {}",
                &[
                    "this takes more than 512 calls inside one another, while computing `G(3)` (G(n + 1))",
                    "this is computed here (G(3))",
                ],
            ),
            // An impl is for a type that its head tells.
            (
                "trait Tr {} impl<T: type(Sized)> Tr for Id(T) {}",
                &[
                    "an impl is for a type constructor applied to different parameters of the impl, and `Id(T)` is not that (Id(T))",
                ],
            ),
        ],
    );
}
