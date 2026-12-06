//! Programs generated to be valid: well typed, and finishing in a bounded
//! number of steps. Each one must compile, and its `main` must end the
//! same way at compile time as on the VM: the same value, the same trap.
//! A mutated example rarely gets that far; every generated one does.
//!
//! A program is a few structs of `int` fields, a few functions of two
//! `int`s, each of which may call only the functions before it, a generic
//! function, and `main`. Bodies use locals of type `int`, `bool`, a
//! struct, `[int; 4]` and `?int`; assignment and compound assignment;
//! `if`, counted `for` loops, `match` on optionals, closures, casts,
//! every integer operator, and `@println` of locals and expressions with
//! specs, so both ways of running must print alike too. Arithmetic may
//! overflow and division may be by zero: those trap, and both ways of
//! running must trap alike. Loops are
//! short and nest little, so most programs finish well inside the
//! interpreter's step limit.

use std::fmt::Write;

use crate::mutate::Rng;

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
    /// `[int; 4]`.
    Array,
    /// `?int`.
    Opt,
    /// `|z: int| ...`, an `int` to `int` closure.
    Closure,
}

/// Specs for an `int` piece, as written after its `:`, or none.
const INT_SPECS: &[&str] = &[
    "", "", ":5", ":<6", ":^7", ":+", ":08", ":x", ":#X", ":b", ":#o", ":?", ":*>9", ":+05", ":#010x",
];

/// Specs for a `bool` piece.
const BOOL_SPECS: &[&str] = &["", ":6", ":?", ":-^7"];

/// Specs for a piece of any other type, which only debug output shows.
const DEBUG_SPECS: &[&str] = &[":?", ":40?", ":.>30?"];

/// Fields of every generated struct.
const FIELDS: &[&str] = &["a", "b", "c"];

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
    /// The functions this one may call: those before it.
    callable: usize,
    structs: usize,
    next_name: usize,
    /// How deep the expression being written is.
    depth: usize,
    /// How deep the loops around the statement being written are.
    loops: usize,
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
    out.push_str("fn pick<T: type(Copy)>(c: bool, a: T, b: T): T { if c { a } else { b } }\n");
    for n in 0..=functions {
        let mut g = Gen {
            rng: &mut *rng,
            out: String::new(),
            locals: Vec::new(),
            callable: n,
            structs,
            next_name: 0,
            depth: 0,
            loops: 0,
        };
        let header = match n == functions {
            true => "pub fn main(): int".to_string(),
            false => {
                g.locals
                    .push(Local { name: "x".to_string(), ty: Ty::Int, mutable: false });
                g.locals
                    .push(Local { name: "y".to_string(), ty: Ty::Int, mutable: false });
                format!("fn f{n}(x: int, y: int): int")
            }
        };
        let count = 3 + g.rng.below(6);
        let value = g.block(count);
        let _ = writeln!(out, "{header} {{\n{}    {value}\n}}", g.out);
    }
    out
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

    fn statement(&mut self) {
        match self.rng.below(12) {
            0..=2 => {
                let (name, mutable) = (self.name(), self.rng.below(2) == 0);
                let value = self.int();
                let kw = if mutable { "var" } else { "let" };
                self.line(&format!("{kw} {name}: int = {value};"));
                self.locals.push(Local { name, ty: Ty::Int, mutable });
            }
            3 => {
                let name = self.name();
                let fields: Vec<String> = FIELDS.iter().map(|f| format!("{f}: {}", self.int())).collect();
                let n = self.rng.below(self.structs);
                self.line(&format!("var {name} = S{n} {{ {} }};", fields.join(", ")));
                self.locals.push(Local { name, ty: Ty::Struct(n), mutable: true });
            }
            4 => {
                let name = self.name();
                let items: Vec<String> = (0..4).map(|_| self.int()).collect();
                self.line(&format!("var {name}: [int; 4] = [{}];", items.join(", ")));
                self.locals.push(Local { name, ty: Ty::Array, mutable: true });
            }
            5 => {
                let name = self.name();
                let (test, value) = (self.bool(), self.int());
                self.line(&format!("let {name}: ?int = if {test} {{ {value} }} else {{ null }};"));
                self.locals.push(Local { name, ty: Ty::Opt, mutable: false });
            }
            6 => {
                let name = self.name();
                // The parameter is in scope only inside the closure.
                self.locals
                    .push(Local { name: "z".to_string(), ty: Ty::Int, mutable: false });
                let body = self.int();
                self.locals.pop();
                self.line(&format!("let {name} = |z: int| {body};"));
                self.locals.push(Local { name, ty: Ty::Closure, mutable: false });
            }
            7 if self.loops < 2 => {
                let (name, bound) = (self.name(), self.rng.below(5));
                self.line(&format!("for {name} in 0..{bound} {{"));
                self.loops += 1;
                self.locals.push(Local { name, ty: Ty::Int, mutable: false });
                let scope = self.locals.len();
                for _ in 0..(1 + self.rng.below(3)) {
                    self.statement();
                }
                self.locals.truncate(scope - 1);
                self.loops -= 1;
                self.line("}");
            }
            8 => {
                let test = self.bool();
                self.line(&format!("if {test} {{"));
                self.loops += 1;
                let scope = self.locals.len();
                self.statement();
                self.locals.truncate(scope);
                self.loops -= 1;
                self.line("} else {");
                self.loops += 1;
                self.statement();
                self.locals.truncate(scope);
                self.loops -= 1;
                self.line("}");
            }
            9 => {
                let name = self.name();
                let value = self.bool();
                self.line(&format!("let {name}: bool = {value};"));
                self.locals.push(Local { name, ty: Ty::Bool, mutable: false });
            }
            10 => self.print(),
            _ => self.assignment(),
        }
    }

    /// An assignment to a mutable local, one of its fields or elements, or a
    /// new local when nothing is mutable.
    fn assignment(&mut self) {
        let targets: Vec<Local> = self.locals.iter().filter(|l| l.mutable).cloned().collect();
        if targets.is_empty() {
            let value = self.int();
            let name = self.name();
            self.line(&format!("var {name} = {value};"));
            self.locals.push(Local { name, ty: Ty::Int, mutable: true });
            return;
        }
        let target = self.rng.pick(&targets).clone();
        let place = match target.ty {
            Ty::Struct(_) => format!("{}.{}", target.name, self.rng.pick(FIELDS)),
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
                    let value = self.int();
                    format!("{value}{}", self.rng.pick(INT_SPECS))
                }
                _ => {
                    let local = self.rng.pick(&self.locals).clone();
                    let specs = match local.ty {
                        Ty::Int => INT_SPECS,
                        Ty::Bool => BOOL_SPECS,
                        _ => DEBUG_SPECS,
                    };
                    format!("{}{}", local.name, self.rng.pick(specs))
                }
            };
            let _ = write!(text, " {{{piece}}} {{{{}}}}");
        }
        self.line(&format!("@println(\"{text}\");"));
    }

    /// The locals of type `ty`.
    fn of(&self, ty: Ty) -> Vec<String> {
        self.locals
            .iter()
            .filter(|l| l.ty == ty)
            .map(|l| l.name.clone())
            .collect()
    }

    /// An `int` expression.
    fn int(&mut self) -> String {
        self.depth += 1;
        let deep = self.depth > 3;
        let text = match if deep { self.rng.below(3) } else { self.rng.below(16) } {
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
            4 => match (0..self.structs)
                .flat_map(|n| self.of(Ty::Struct(n)))
                .collect::<Vec<_>>()
                .as_slice()
            {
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
            7 if self.callable > 0 => {
                let f = self.rng.below(self.callable);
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
            _ => {
                let op = *self.rng.pick(&["+", "-", "*", "/", "%", "&", "|", "^", ">>"]);
                let (a, b) = (self.int(), self.int());
                match op {
                    ">>" => format!("({a} >> ({b} & 63))"),
                    _ => format!("({a} {op} {b})"),
                }
            }
        };
        self.depth -= 1;
        text
    }

    /// A `bool` expression.
    fn bool(&mut self) -> String {
        self.depth += 1;
        let text = match self.rng.below(if self.depth > 3 { 1 } else { 5 }) {
            4 => match self.of(Ty::Bool).as_slice() {
                [] => "true".to_string(),
                names => self.rng.pick(names).clone(),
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
