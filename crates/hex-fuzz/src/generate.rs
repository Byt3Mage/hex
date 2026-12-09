//! Programs generated to be valid: well typed, and finishing in a bounded
//! number of steps. Each one must compile, and its `main` must end the
//! same way at compile time as on the VM: the same value, the same trap.
//! A mutated example rarely gets that far; every generated one does.
//!
//! A program declares, in order:
//!
//! - a few structs `S0`, `S1`, ... of `int` fields, and a generic struct
//!   `Wrap(T)`;
//! - the traits `Shape` (with a default method), `Named` and `Solid`, a
//!   subtrait of `Shape`, implemented for every struct with generated
//!   bodies, `Shape` for `Wrap(T)` by a generic impl, `Shape` for the
//!   tuple `struct { A, B }`, and `Named` for the anonymous struct
//!   `struct { x: X, y: Y }`;
//! - `EMPTY`, an anonymous struct made by the compiler's `Empty` at
//!   compile time;
//! - generic functions: `pick`, `measure` (a call through a bound),
//!   `size_of` (a `comptime if` over its parameter), and `total` (a
//!   `comptime for` over a struct's fields);
//! - `rec`, a recursive function bounded by its first argument;
//! - functions of wrapping arithmetic only, and constants computed from
//!   them at compile time;
//! - generic functions returning arrays of computed lengths, which `main`
//!   calls and checks first (see `lengths`);
//! - a few functions of two `int`s, each of which may call only the
//!   functions before it, and `main`.
//!
//! Bodies use locals of type `int`, `bool`, a struct (made whole, or
//! declared without a value and assigned field by field), a struct on the heap
//! (`@alloc`), `[int; 4]`, `?int`, a closure, `List(int)`, `String`,
//! `Map(int, int)`, and trait objects of one trait, of two, and of a
//! subtrait, with upcasts between them; tuples and anonymous structs
//! that call their impls and are emptied by `@take`; assignment and
//! compound assignment; `if`, counted `for` loops and loops over lists, `match` on
//! optionals, casts, every integer operator, calls through trait objects
//! and bounds, recursion, values computed at compile time, and `@println`
//! of locals and expressions with specs, so both ways of running must
//! print alike too. Arithmetic may overflow, division may be by zero, and
//! an index or a map key may be missing: those trap, and both ways of
//! running must trap alike. Loops are short and nest little, and recursion
//! is shallow, so most programs finish well inside the interpreter's step
//! limit.

use std::fmt::Write;

use crate::{lengths, mutate::Rng};

/// Values at the edges of `int`, used now and then instead of small ones.
const EDGES: &[&str] = &[
    "0",
    "1",
    "(-1)",
    "2",
    "255",
    "65536",
    "2147483647",
    "9223372036854775807",
    "(-9223372036854775807 - 1)",
];

/// The types a local can have.
#[derive(Clone, Copy, PartialEq)]
enum Ty {
    Int,
    Bool,
    /// Struct number `n`, with `FIELDS` `int` fields.
    Struct(usize),
    /// A reference to struct number `n`: `&mut S{n}` from `@alloc`, or
    /// `&Self` inside an impl.
    Heap(usize),
    /// `[int; 4]`.
    Array,
    /// `?int`.
    Opt,
    /// `|z: int| ...`, an `int` to `int` closure.
    Closure,
    /// `List(int)`, which is `Move`.
    List,
    /// `String`, which is `Move`.
    Str,
    /// `Map(int, int)`, which is `Move`.
    Map,
    /// `&any(Shape)`.
    Shape,
    /// `&any(Shape, Named)`.
    ShapeNamed,
    /// `&any(Solid)`, whose first supertrait is `Shape`.
    Solid,
}

impl Ty {
    /// Whether values of the type move rather than copy, so a closure
    /// cannot capture a local of it without moving the local.
    fn moves(self) -> bool {
        matches!(self, Ty::List | Ty::Str | Ty::Map)
    }
}

/// Specs for an `int` piece, as written after its `:`, or none.
const INT_SPECS: &[&str] = &[
    "", "", ":5", ":<6", ":^7", ":+", ":08", ":x", ":#X", ":b", ":#o", ":?", ":*>9", ":+05", ":#010x",
];

/// Specs for a `bool` piece.
const BOOL_SPECS: &[&str] = &["", ":6", ":?", ":-^7"];

/// Specs for a `String` piece.
const STR_SPECS: &[&str] = &["", ":8", ":?", ":>12"];

/// Specs for a piece of any other type, which only debug output shows.
const DEBUG_SPECS: &[&str] = &[":?", ":40?", ":.>30?"];

/// Fields of every generated struct.
const FIELDS: &[&str] = &["a", "b", "c"];

/// Text pushed onto strings: ASCII, and characters of two, three and four
/// bytes, so lengths count bytes.
const TEXTS: &[&str] = &["ab", "x", "é", "€", "😀", ""];

/// The functions of wrapping arithmetic, which never trap, so constants
/// computed from them always compile.
const WRAPPING: usize = 2;

/// What the body being written may use.
#[derive(Clone, Copy)]
struct Reach {
    /// The functions `f0` to `f{n - 1}`, written before this one.
    callable: usize,
    /// Calls through trait objects and bounds, `rec`, and the constants.
    /// A trait method's own body has none, so no call reaches itself.
    calls: bool,
}

/// A local in scope.
#[derive(Clone)]
struct Local {
    name: String,
    ty: Ty,
    mutable: bool,
}

/// The generator's state while writing one function.
struct Gen<'r> {
    rng: &'r mut Rng,
    out: String,
    locals: Vec<Local>,
    reach: Reach,
    structs: usize,
    next_name: usize,
    /// How deep the expression being written is.
    depth: usize,
    /// How deep the loops around the statement being written are.
    loops: usize,
    /// Whether the expression being written is a closure's body, which
    /// must not name a `Move` local.
    in_closure: bool,
    /// Whether the expression being written is a piece of a format string,
    /// where a `:` starts the piece's spec, so it must hold none.
    in_format: bool,
}

/// A valid program.
pub fn program(rng: &mut Rng) -> String {
    let structs = 1 + rng.below(2);
    let functions = 1 + rng.below(4);
    let mut out = String::new();
    for n in 0..structs {
        let fields: Vec<String> = FIELDS.iter().map(|f| format!("{f}: int")).collect();
        let _ = writeln!(out, "struct S{n} {{ {} }}", fields.join(", "));
    }
    out.push_str(concat!(
        "struct Wrap(T: type) { v: T, n: int }\n",
        "trait Shape { fn area(s: &Self): int; fn scaled(s: &Self, k: int): int { s.area() + k } }\n",
        "trait Named { fn id(s: &Self): int; }\n",
        "trait Solid is type(Shape) { fn mass(s: &Self): int; }\n",
        "impl<T: type(Copy)> Shape for Wrap(T) {\n",
        "    fn area(s: &Self): int { s.n }\n",
        "    fn scaled(s: &Self, k: int): int { s.n - k }\n",
        "}\n",
        "impl<A: type(Shape), B> Shape for struct { A, B } { fn area(s: &Self): int { s.0.area() + 1 } }\n",
        "impl<X: type(Named), Y: type(Named)> Named for struct { x: X, y: Y } {\n",
        "    fn id(s: &Self): int { s.x.id() - s.y.id() }\n",
        "}\n",
        "const EMPTY: struct { ?int, struct { s: ?bool, n: ?int } } = Empty::empty();\n",
    ));
    let leaf = Reach { callable: 0, calls: false };
    for n in 0..structs {
        for (tr, method) in [("Shape", "area"), ("Named", "id"), ("Solid", "mass")] {
            let count = 1 + rng.below(3);
            let body = function_body(rng, structs, leaf, &[("s", Ty::Heap(n))], count);
            let _ = writeln!(
                out,
                "impl {tr} for S{n} {{\n    fn {method}(s: &Self): int {{\n{body}    }}\n}}"
            );
        }
    }
    out.push_str(concat!(
        "fn pick<T: type(Copy)>(c: bool, a: T, b: T): T { if c { a } else { b } }\n",
        "fn measure<T: type(Shape)>(x: &T, k: int): int { x.area() + x.scaled(k) }\n",
        "fn size_of<T>(): int { comptime if T is type(Shape) { @sizeof(T) + 1000 } else { @sizeof(T) } }\n",
        "fn total<T>(x: &T): int {\n",
        "    var t = 0;\n",
        "    comptime for f in @typeinfo(T).struct_type!.fields { t += @field(x, f.name); }\n",
        "    t\n",
        "}\n",
    ));
    let count = 1 + rng.below(2);
    let body = function_body(rng, structs, leaf, &[("n", Ty::Int), ("acc", Ty::Int)], count);
    let _ = writeln!(
        out,
        "fn rec(n: int, acc: int): int {{\n    if n <= 0 {{ return acc; }}\n    let next = {{\n{body}    }};\n    rec(n - 1, next)\n}}"
    );
    for k in 0..WRAPPING {
        let value = wrapping(rng, 0);
        let _ = writeln!(out, "fn w{k}(x: int, y: int): int {{ {value} }}");
        let (a, b) = (rng.below(1000), rng.below(1000));
        let _ = writeln!(out, "const C{k}: int = w{k}({a}, {b});");
    }
    let (decls, checks) = lengths::lengths(rng);
    out.push_str(&decls);
    for n in 0..=functions {
        let reach = Reach { callable: n, calls: true };
        let (header, params): (String, &[(&str, Ty)]) = match n == functions {
            true => ("pub fn main(): int".to_string(), &[]),
            false => (
                format!("fn f{n}(x: int, y: int): int"),
                &[("x", Ty::Int), ("y", Ty::Int)],
            ),
        };
        let count = 3 + rng.below(6);
        let body = function_body(rng, structs, reach, params, count);
        let checks = if n == functions { checks.as_str() } else { "" };
        let _ = writeln!(out, "{header} {{\n{checks}{body}}}");
    }
    out
}

/// The statements of a function body ending in an `int` value, with
/// `params` in scope as immutable locals, indented one level.
fn function_body(rng: &mut Rng, structs: usize, reach: Reach, params: &[(&str, Ty)], count: usize) -> String {
    let mut g = Gen {
        rng,
        out: String::new(),
        locals: params
            .iter()
            .map(|&(name, ty)| Local { name: name.to_string(), ty, mutable: false })
            .collect(),
        reach,
        structs,
        next_name: 0,
        depth: 0,
        loops: 0,
        in_closure: false,
        in_format: false,
    };
    let value = g.block(count);
    format!("{}    {value}\n", g.out)
}

/// An `int` expression of `x`, `y`, small literals, and wrapping and
/// bitwise operations, which never trap.
fn wrapping(rng: &mut Rng, depth: usize) -> String {
    match if depth > 3 { rng.below(3) } else { rng.below(9) } {
        0 => "x".to_string(),
        1 => "y".to_string(),
        2 => rng.below(100).to_string(),
        3 => format!(
            "@wrappingadd({}, {})",
            wrapping(rng, depth + 1),
            wrapping(rng, depth + 1)
        ),
        4 => format!(
            "@wrappingsub({}, {})",
            wrapping(rng, depth + 1),
            wrapping(rng, depth + 1)
        ),
        5 => format!(
            "@wrappingmul({}, {})",
            wrapping(rng, depth + 1),
            wrapping(rng, depth + 1)
        ),
        6 => format!("({} >> ({} & 63))", wrapping(rng, depth + 1), wrapping(rng, depth + 1)),
        _ => {
            let op = *rng.pick(&["&", "|", "^"]);
            format!("({} {op} {})", wrapping(rng, depth + 1), wrapping(rng, depth + 1))
        }
    }
}

impl Gen<'_> {
    /// Writes `count` statements, then gives an `int` expression for the
    /// block's value, with the locals declared inside going out of scope
    /// after it.
    fn block(&mut self, count: usize) -> String {
        let scope = self.locals.len();
        for _ in 0..count {
            self.statement();
        }
        let value = self.int();
        self.locals.truncate(scope);
        value
    }

    fn line(&mut self, text: &str) {
        let indent = "    ".repeat(1 + self.loops);
        let _ = writeln!(self.out, "{indent}{text}");
    }

    fn name(&mut self) -> String {
        self.next_name += 1;
        format!("v{}", self.next_name)
    }

    fn declare(&mut self, name: String, ty: Ty, mutable: bool) {
        self.locals.push(Local { name, ty, mutable });
    }

    fn statement(&mut self) {
        match self.rng.below(22) {
            0..=2 => {
                let (name, mutable) = (self.name(), self.rng.below(2) == 0);
                let value = self.int();
                let kw = if mutable { "var" } else { "let" };
                self.line(&format!("{kw} {name}: int = {value};"));
                self.declare(name, Ty::Int, mutable);
            }
            3 => {
                let name = self.name();
                let n = self.rng.below(self.structs);
                match self.rng.below(2) {
                    0 => {
                        let fields = self.fields();
                        self.line(&format!("var {name} = S{n} {{ {fields} }};"));
                    }
                    // Declared without a value and assigned field by field,
                    // in an order of its own.
                    _ => {
                        self.line(&format!("var {name}: S{n};"));
                        let mut order: Vec<&str> = FIELDS.to_vec();
                        for at in (1..order.len()).rev() {
                            let other = self.rng.below(at + 1);
                            order.swap(at, other);
                        }
                        for field in order {
                            let value = self.int();
                            self.line(&format!("{name}.{field} = {value};"));
                        }
                    }
                }
                self.declare(name, Ty::Struct(n), true);
            }
            4 => {
                let name = self.name();
                let items: Vec<String> = (0..4).map(|_| self.int()).collect();
                self.line(&format!("var {name}: [int; 4] = [{}];", items.join(", ")));
                self.declare(name, Ty::Array, true);
            }
            5 => {
                let name = self.name();
                let (test, value) = (self.bool(), self.int());
                self.line(&format!("let {name}: ?int = if {test} {{ {value} }} else {{ null }};"));
                self.declare(name, Ty::Opt, false);
            }
            6 => self.closure(),
            7 if self.loops < 2 => {
                let (name, bound) = (self.name(), self.rng.below(5));
                self.line(&format!("for {name} in 0..{bound} {{"));
                self.nested(|g| {
                    g.declare(name, Ty::Int, false);
                    for _ in 0..(1 + g.rng.below(3)) {
                        g.statement();
                    }
                });
                self.line("}");
            }
            8 => {
                let test = self.bool();
                self.line(&format!("if {test} {{"));
                self.nested(|g| g.statement());
                self.line("} else {");
                self.nested(|g| g.statement());
                self.line("}");
            }
            9 => {
                let name = self.name();
                let value = self.bool();
                self.line(&format!("let {name}: bool = {value};"));
                self.declare(name, Ty::Bool, false);
            }
            10 => self.print(),
            11 => self.heap(),
            12..=14 => self.container(),
            15 | 16 if self.reach.calls => self.object(),
            _ => self.assignment(),
        }
    }

    /// Writes the statements `body` writes one level deeper, with the
    /// locals it declares going out of scope after them.
    fn nested(&mut self, body: impl FnOnce(&mut Self)) {
        let scope = self.locals.len();
        self.loops += 1;
        body(self);
        self.loops -= 1;
        self.locals.truncate(scope);
    }

    /// `a: e, b: e, c: e`, a struct's field values.
    fn fields(&mut self) -> String {
        let values: Vec<String> = FIELDS.iter().map(|f| format!("{f}: {}", self.int())).collect();
        values.join(", ")
    }

    /// A closure from `int` to `int`, whose body names no `Move` local, so
    /// it moves none.
    fn closure(&mut self) {
        let name = self.name();
        let saved = std::mem::replace(&mut self.in_closure, true);
        // The parameter is in scope only inside the closure.
        self.declare("z".to_string(), Ty::Int, false);
        let body = self.int();
        self.locals.pop();
        self.in_closure = saved;
        self.line(&format!("let {name} = |z: int| {body};"));
        self.declare(name, Ty::Closure, false);
    }

    /// A struct allocated on the heap, held as `&mut S{n}`.
    fn heap(&mut self) {
        let name = self.name();
        let fields = self.fields();
        let n = self.rng.below(self.structs);
        self.line(&format!("let {name} = @alloc(S{n} {{ {fields} }});"));
        self.declare(name, Ty::Heap(n), true);
    }

    /// A new list, string or map, or a change to one in scope.
    fn container(&mut self) {
        let existing: Vec<Local> = self.locals.iter().filter(|l| l.ty.moves()).cloned().collect();
        if existing.is_empty() || (self.rng.below(3) == 0) {
            let name = self.name();
            let (written, value, ty) = match self.rng.below(3) {
                0 => ("List(int)", "List::new()", Ty::List),
                1 => ("String", "String::new()", Ty::Str),
                _ => ("Map(int, int)", "Map::new()", Ty::Map),
            };
            self.line(&format!("var {name}: {written} = {value};"));
            self.declare(name, ty, true);
            return;
        }
        let target = self.rng.pick(&existing).clone();
        let name = target.name;
        match (target.ty, self.rng.below(6)) {
            (Ty::List, 0 | 1) => {
                let value = self.int();
                self.line(&format!("{name}.push({value});"));
            }
            (Ty::List, 3) => self.line(&format!("let _ = {name}.pop();")),
            (Ty::List, 2 | 4) if self.loops < 2 => {
                // A loop over the list that changes it as it goes sees
                // the elements it started with.
                let (sum, item) = (self.name(), self.name());
                self.line(&format!("var {sum} = 0;"));
                self.line(&format!("for {item} in &{name} {{"));
                self.loops += 1;
                self.line(&format!("{sum} = {sum} ^ *{item};"));
                if self.rng.below(2) == 0 {
                    self.line(&format!("{name}.push(*{item} & 7);"));
                }
                self.loops -= 1;
                self.line("}");
                self.declare(sum, Ty::Int, true);
            }
            (Ty::List, _) => {
                let n = self.int();
                self.line(&format!("{name}.truncate({n} & 7);"));
            }
            (Ty::Str, 0..=3) => {
                let text = self.rng.pick(TEXTS);
                self.line(&format!("{name}.push_str(\"{text}\");"));
            }
            (Ty::Str, _) => {
                let c = *self.rng.pick(&["'a'", "'é'", "'€'", "'😀'"]);
                self.line(&format!("{name}.push({c});"));
            }
            (_, 0..=3) => {
                let (key, value) = (self.int(), self.int());
                self.line(&format!("let _ = {name}.insert({key} & 15, {value});"));
            }
            (_, 4) => {
                let key = self.int();
                self.line(&format!("let _ = {name}.remove(&({key} & 15));"));
            }
            _ => {
                let (key, value) = (self.int(), self.int());
                self.line(&format!("{name}[&({key} & 15)] += {value};"));
            }
        }
    }

    /// A trait object made from a struct in scope, or by upcasting one.
    fn object(&mut self) {
        let objects: Vec<Local> = self
            .locals
            .iter()
            .filter(|l| matches!(l.ty, Ty::ShapeNamed | Ty::Solid))
            .cloned()
            .collect();
        let name = self.name();
        if !objects.is_empty() && (self.rng.below(2) == 0) {
            // An upcast to `&any(Shape)`: dropping a listed trait, or
            // reaching a first supertrait.
            let from = self.rng.pick(&objects).name.clone();
            self.line(&format!("let {name}: &any(Shape) = {from};"));
            self.declare(name, Ty::Shape, false);
            return;
        }
        let structs: Vec<Local> = self
            .locals
            .iter()
            .filter(|l| matches!(l.ty, Ty::Struct(_) | Ty::Heap(_)))
            .cloned()
            .collect();
        if structs.is_empty() {
            return self.heap();
        }
        let source = self.rng.pick(&structs).clone();
        let value = match source.ty {
            Ty::Struct(_) => format!("&{}", source.name),
            _ => source.name,
        };
        let (written, ty) = *self.rng.pick(&[
            ("any(Shape)", Ty::Shape),
            ("any(Shape, Named)", Ty::ShapeNamed),
            ("any(Solid)", Ty::Solid),
        ]);
        self.line(&format!("let {name}: &{written} = {value};"));
        self.declare(name, ty, false);
    }

    /// An assignment to a mutable local, one of its fields or elements, or a
    /// new local when nothing is mutable.
    fn assignment(&mut self) {
        let targets: Vec<Local> = self
            .locals
            .iter()
            .filter(|l| l.mutable && !l.ty.moves())
            .cloned()
            .collect();
        if targets.is_empty() {
            let value = self.int();
            let name = self.name();
            self.line(&format!("var {name} = {value};"));
            self.declare(name, Ty::Int, true);
            return;
        }
        let target = self.rng.pick(&targets).clone();
        let place = match target.ty {
            Ty::Struct(_) | Ty::Heap(_) => format!("{}.{}", target.name, self.rng.pick(FIELDS)),
            Ty::Array => format!("{}[{} & 3]", target.name, self.int()),
            _ => target.name.clone(),
        };
        let op = *self.rng.pick(&["=", "=", "+=", "-=", "*=", "^="]);
        let value = self.int();
        self.line(&format!("{place} {op} {value};"));
    }

    /// `@println` of one to three pieces, each a local or an `int`
    /// expression with a spec its type allows, between bits of text.
    fn print(&mut self) {
        let mut text = String::from("p");
        for _ in 0..(1 + self.rng.below(3)) {
            let piece = match (self.rng.below(3), self.locals.is_empty()) {
                (0, _) | (_, true) => {
                    self.in_format = true;
                    let value = self.int();
                    self.in_format = false;
                    format!("{value}{}", self.rng.pick(INT_SPECS))
                }
                _ => {
                    let local = self.rng.pick(&self.locals).clone();
                    let specs = match local.ty {
                        Ty::Int => INT_SPECS,
                        Ty::Bool => BOOL_SPECS,
                        Ty::Str => STR_SPECS,
                        _ => DEBUG_SPECS,
                    };
                    format!("{}{}", local.name, self.rng.pick(specs))
                }
            };
            let _ = write!(text, " {{{piece}}} {{{{}}}}");
        }
        self.line(&format!("@println(\"{text}\");"));
    }

    /// The locals of type `ty` that the expression being written may name.
    fn of(&self, ty: Ty) -> Vec<String> {
        self.locals
            .iter()
            .filter(|l| (l.ty == ty) && !(self.in_closure && l.ty.moves()))
            .map(|l| l.name.clone())
            .collect()
    }

    /// The locals holding a struct or a reference to one, whose fields
    /// read the same way.
    fn structs(&self) -> Vec<String> {
        (0..self.structs)
            .flat_map(|n| self.of(Ty::Struct(n)).into_iter().chain(self.of(Ty::Heap(n))))
            .collect()
    }

    /// An `int` expression.
    fn int(&mut self) -> String {
        self.depth += 1;
        let deep = self.depth > 3;
        let text = match if deep { self.rng.below(3) } else { self.rng.below(26) } {
            0 => self.literal(),
            1 | 2 => match self.of(Ty::Int).as_slice() {
                [] => self.literal(),
                names => self.rng.pick(names).clone(),
            },
            3 => match self.of(Ty::Array).as_slice() {
                [] => self.literal(),
                names => {
                    let name = self.rng.pick(names).clone();
                    // Out of bounds now and then, which traps.
                    let mask = if self.rng.below(8) == 0 { "7" } else { "3" };
                    format!("{name}[{} & {mask}]", self.int())
                }
            },
            4 => match self.structs().as_slice() {
                [] => self.literal(),
                names => format!("{}.{}", self.rng.pick(names), self.rng.pick(FIELDS)),
            },
            5 => match self.of(Ty::Opt).as_slice() {
                [] => self.literal(),
                names => {
                    let name = self.rng.pick(names).clone();
                    match self.rng.below(2) {
                        0 => format!("({name} or {})", self.int()),
                        _ => format!("match {name} {{ w! => w + {}, null => {} }}", self.int(), self.int()),
                    }
                }
            },
            6 => match self.of(Ty::Closure).as_slice() {
                [] => self.literal(),
                names => format!("{}({})", self.rng.pick(names).clone(), self.int()),
            },
            7 if self.reach.callable > 0 => {
                let f = self.rng.below(self.reach.callable);
                format!("f{f}({}, {})", self.int(), self.int())
            }
            8 => format!("pick({}, {}, {})", self.bool(), self.int(), self.int()),
            9 => format!("(if {} {{ {} }} else {{ {} }})", self.bool(), self.int(), self.int()),
            10 => {
                let cast = *self.rng.pick(&["i32", "u8", "i8", "u16", "u32"]);
                format!("(({} as {cast}) as int)", self.int())
            }
            11 => format!("(-{})", self.int()),
            12 => format!("({} << ({} & 63))", self.int(), self.int()),
            13 | 14 => self.container_value(),
            15..=18 if self.reach.calls => self.call(),
            19 if self.reach.calls => self.compile_time(),
            20 if self.reach.calls && !self.in_format => self.anonymous(),
            _ => {
                let op = *self.rng.pick(&["+", "-", "*", "/", "%", "&", "|", "^", ">>"]);
                let (a, b) = (self.int(), self.int());
                match op {
                    ">>" => format!("({a} >> ({b} & 63))"),
                    // Mostly by an odd divisor, so a division by zero
                    // does not end most programs early.
                    "/" | "%" if self.rng.below(4) != 0 => format!("({a} {op} ({b} | 1))"),
                    _ => format!("({a} {op} {b})"),
                }
            }
        };
        self.depth -= 1;
        text
    }

    /// An `int` read from a list, string or map in scope.
    fn container_value(&mut self) -> String {
        let lists = self.of(Ty::List);
        let strings = self.of(Ty::Str);
        let maps = self.of(Ty::Map);
        match self.rng.below(6) {
            0 if !lists.is_empty() => format!("{}.len()", self.rng.pick(&lists)),
            1 if !lists.is_empty() => {
                let name = self.rng.pick(&lists).clone();
                // Out of bounds now and then, which traps.
                format!("{name}[{} & 3]", self.int())
            }
            2 if !lists.is_empty() => {
                let name = self.rng.pick(&lists).clone();
                format!("({name}.pop() or {})", self.int())
            }
            3 if !strings.is_empty() => format!("{}.len()", self.rng.pick(&strings)),
            4 if !maps.is_empty() => {
                let name = self.rng.pick(&maps).clone();
                let (key, other) = (self.int(), self.int());
                format!("match {name}.get(&({key} & 15)) {{ w! => *w, null => {other} }}")
            }
            5 if !maps.is_empty() => {
                let name = self.rng.pick(&maps).clone();
                // A key that is missing traps.
                match self.rng.below(4) {
                    0 => format!("{name}[&({} & 15)]", self.int()),
                    _ => format!("{name}.len()"),
                }
            }
            _ => self.literal(),
        }
    }

    /// A call through a trait object or a bound, or of `rec`.
    fn call(&mut self) -> String {
        let shapes: Vec<String> = [Ty::Shape, Ty::ShapeNamed, Ty::Solid]
            .into_iter()
            .flat_map(|ty| self.of(ty))
            .collect();
        let named = self.of(Ty::ShapeNamed);
        let solid = self.of(Ty::Solid);
        let structs = self.structs();
        // Each kind of call is as likely as any other that has what it
        // needs in scope.
        let kinds: Vec<usize> = [
            !shapes.is_empty(),
            !shapes.is_empty(),
            !named.is_empty(),
            !solid.is_empty(),
            !structs.is_empty(),
            true,
            true,
        ]
        .iter()
        .enumerate()
        .filter(|(_, available)| **available)
        .map(|(kind, _)| kind)
        .collect();
        match *self.rng.pick(&kinds) {
            0 => format!("{}.area()", self.rng.pick(&shapes)),
            1 => {
                let name = self.rng.pick(&shapes).clone();
                format!("{name}.scaled({})", self.int())
            }
            2 => format!("{}.id()", self.rng.pick(&named)),
            3 => format!("{}.mass()", self.rng.pick(&solid)),
            4 => {
                let name = self.rng.pick(&structs).clone();
                let k = self.int();
                match self
                    .locals
                    .iter()
                    .any(|l| (l.name == name) && matches!(l.ty, Ty::Heap(_)))
                {
                    true => format!("measure({name}, {k})"),
                    false => format!("measure(&{name}, {k})"),
                }
            }
            5 => {
                let (v, n, k) = (self.int(), self.int(), self.int());
                format!("measure(&Wrap {{ v: {v}, n: {n} }}, {k})")
            }
            _ => {
                let (n, acc) = (self.int(), self.int());
                format!("rec({n} & 7, {acc})")
            }
        }
    }

    /// A value computed at compile time: a constant, a call made in
    /// `comptime`, a size, or a sum over a struct's fields.
    /// An `int` from a tuple or an anonymous struct: a method of its impl,
    /// called directly or through a bound, or what `@take` leaves and
    /// takes, the compiler's `Empty` making what it leaves. Only a function
    /// that may call others writes one, since the impls call the structs'
    /// own impls, whose bodies may write one too otherwise; and not in a
    /// format string, since struct literals and type annotations hold `:`.
    fn anonymous(&mut self) -> String {
        let (n, m) = (self.rng.below(self.structs), self.rng.below(self.structs));
        match self.rng.below(5) {
            0 => {
                let (fields, flag) = (self.fields(), self.bool());
                format!("Shape::area(&.{{ S{n} {{ {fields} }}, {flag} }})")
            }
            1 => {
                let (fields, flag, k) = (self.fields(), self.bool(), self.int());
                format!("measure(&.{{ S{n} {{ {fields} }}, {flag} }}, {k})")
            }
            2 => {
                let (x, y) = (self.fields(), self.fields());
                let name = self.name();
                format!(
                    "{{ let {name}: struct {{ x: S{n}, y: S{m} }} = .{{ x: S{n} {{ {x} }}, y: S{m} {{ {y} }} }}; {name}.id() }}"
                )
            }
            3 => {
                let (first, pushed, other) = (self.int(), self.int(), self.int());
                let (t, o) = (self.name(), self.name());
                format!(
                    "{{ var {t}: struct {{ ?int, List(int) }} = .{{ {first}, List::new() }}; {t}.1.push({pushed}); \
                     let {o} = @take(&mut {t}); ({o}.0 or {other}) + {o}.1.len() + ({t}.0 or 7) + {t}.1.len() }}"
                )
            }
            _ => {
                let other = self.int();
                format!("((EMPTY.0 or {other}) + (if EMPTY.1.s == null {{ 1 }} else {{ 0 }}) + (EMPTY.1.n or 2))")
            }
        }
    }

    fn compile_time(&mut self) -> String {
        let structs = self.structs();
        match self.rng.below(5) {
            0 => format!("C{}", self.rng.below(WRAPPING)),
            1 => {
                let k = self.rng.below(WRAPPING);
                format!("(comptime w{k}({}, {}))", self.rng.below(100), self.rng.below(100))
            }
            2 => {
                let ty = match self.rng.below(5) {
                    0 => "int".to_string(),
                    1 => "Wrap(int)".to_string(),
                    2 => "List(int)".to_string(),
                    3 => "?int".to_string(),
                    _ => format!("S{}", self.rng.below(self.structs)),
                };
                format!("size_of<{ty}>()")
            }
            3 if !structs.is_empty() => {
                let name = self.rng.pick(&structs).clone();
                match self
                    .locals
                    .iter()
                    .any(|l| (l.name == name) && matches!(l.ty, Ty::Heap(_)))
                {
                    true => format!("total({name})"),
                    false => format!("total(&{name})"),
                }
            }
            _ => format!("C{}", self.rng.below(WRAPPING)),
        }
    }

    /// A `bool` expression.
    fn bool(&mut self) -> String {
        self.depth += 1;
        let text = match self.rng.below(if self.depth > 3 { 1 } else { 6 }) {
            4 => match self.of(Ty::Bool).as_slice() {
                [] => "true".to_string(),
                names => self.rng.pick(names).clone(),
            },
            5 => match self.of(Ty::Map).as_slice() {
                [] => "false".to_string(),
                names => {
                    let name = self.rng.pick(names).clone();
                    format!("{name}.contains(&({} & 15))", self.int())
                }
            },
            0 => {
                let op = *self.rng.pick(&["<", "<=", ">", ">=", "==", "!="]);
                format!("({} {op} {})", self.int(), self.int())
            }
            1 => format!("({} and {})", self.bool(), self.bool()),
            2 => format!("({} or {})", self.bool(), self.bool()),
            _ => format!("(not {})", self.bool()),
        };
        self.depth -= 1;
        text
    }

    /// A small number, now and then one at an edge of `int`.
    fn literal(&mut self) -> String {
        if self.rng.below(10) == 0 {
            return self.rng.pick(EDGES).to_string();
        }
        let n = (self.rng.below(200) as i64) - 50;
        match n < 0 {
            true => format!("({n})"),
            false => n.to_string(),
        }
    }
}
