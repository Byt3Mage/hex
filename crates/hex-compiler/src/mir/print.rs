//! A body as text. A place is written as in the source: `(*w).players[%4].pos`.
//! What has no form there is
//!
//! - `%4`, a local without a name, or `x%4`, one of several named `x`;
//! - `u.f!`, what the union in `u` holds when its variant is `f`;
//! - `xs[-1]`, the last element, and `xs[1..-2]`, all but the first and the
//!   last two;
//! - `x + y` of arithmetic that traps, with a `?` after the operator when its
//!   check was left out.

use std::fmt::Write;

use hex_syntax::{fx::HashMap, index::Idx, list::List, stack, symbol::Symbol};

use super::{
    Asm, AsmBind, BinOp, BlockId, Body, Callee, Compare, Const, ConstKind, ConstSlot, Convert, Exit, Later, LocalId,
    Mode, Operand, Owner, Part, PlaceId, Step, Stmt, Tables, Trap, TySlot, UnOp, Value, instance::Code,
};
use crate::{
    db::Db,
    resolve::DefKind,
    types::{
        closures::CallKind,
        ty::{TyId, TyKind},
    },
};

impl Db {
    /// `body` with `tables`, which are its own or those of an instance of it.
    pub fn show_mir(&self, body: &Body, tables: &Tables) -> String {
        let mut named: HashMap<Symbol, u32> = HashMap::default();
        for local in &body.locals {
            if let Some(name) = local.name {
                *named.entry(name).or_default() += 1;
            }
        }
        let mut printer = Printer { db: self, body, tables, named, out: String::new() };
        printer.body();
        printer.out
    }
}

struct Printer<'a> {
    db: &'a Db,
    body: &'a Body,
    tables: &'a Tables,
    /// How many locals have each name.
    named: HashMap<Symbol, u32>,
    out: String,
}

/// Adds formatted text to a printer, which cannot fail.
macro_rules! put {
    ($printer:expr, $($arg:tt)*) => {
        let _ = write!($printer.out, $($arg)*);
    };
}

impl Printer<'_> {
    fn body(&mut self) {
        match self.body.owner {
            Owner::Def(def) => {
                let mark = match self.db.def(def).kind {
                    DefKind::Const => "const",
                    DefKind::Static => "static",
                    _ => "fn",
                };
                put!(self, "{mark} {}", self.db.path(def));
            }
            Owner::Closure(id) => {
                let around = self.db.closures[id.0 as usize].def;
                put!(self, "closure in {}", self.db.path(around));
            }
            Owner::Computed { def, index } => {
                put!(self, "computed {index} in {}", self.db.path(def));
            }
            Owner::Glue(glue) => {
                put!(self, "{}", self.db.show_code(Code::Glue(glue)));
            }
        }
        self.out.push('(');
        for (index, param) in self.body.param_ids().enumerate() {
            self.comma(index);
            self.declared(param);
        }
        self.out.push_str("): ");
        self.ty(self.body[LocalId::RESULT].ty);
        self.out.push_str(" {\n");
        for index in (1 + self.body.params)..self.body.locals.len() {
            let id = LocalId::from_index(index);
            self.out.push_str("    let ");
            self.declared(id);
            self.out.push_str(";\n");
        }
        for id in self.body.block_ids() {
            put!(self, "\nbb{}:\n", id.index());
            for &stmt in &self.body[self.body[id].stmts] {
                self.out.push_str("    ");
                self.stmt(stmt);
                self.out.push_str(";\n");
            }
            self.out.push_str("    ");
            self.exit(self.body[id].exit);
            self.out.push_str(";\n");
        }
        self.out.push_str("}\n");
    }

    fn comma(&mut self, index: usize) {
        if index > 0 {
            self.out.push_str(", ");
        }
    }

    fn ty(&mut self, slot: TySlot) {
        let ty = self.db.show(self.tables[slot]);
        self.out.push_str(&ty);
    }

    /// A local with its type, and `mut` for one that is declared so.
    fn declared(&mut self, id: LocalId) {
        if self.body[id].mutable && self.body[id].name.is_some() {
            self.out.push_str("mut ");
        }
        self.local(id);
        self.out.push_str(": ");
        self.ty(self.body[id].ty);
    }

    fn local(&mut self, id: LocalId) {
        let name = self.body[id].name;
        if let Some(name) = name {
            self.out.push_str(self.db.text(name));
        }
        if name.is_none_or(|name| self.named[&name] > 1) {
            put!(self, "%{}", id.index());
        }
    }

    fn block(&mut self, id: BlockId) {
        put!(self, "bb{}", id.index());
    }

    // Statements

    fn stmt(&mut self, stmt: Stmt) {
        match stmt {
            Stmt::Set { to, value } => {
                self.place(to);
                self.out.push_str(" = ");
                self.value(value, self.tables[self.body[to].ty]);
            }
            Stmt::Call { to, callee, args } => {
                self.place(to);
                self.out.push_str(" = call ");
                self.callee(self.tables[callee]);
                self.out.push('(');
                self.operands(args);
                self.out.push(')');
            }
            Stmt::Drop(parts) => {
                self.out.push_str("drop");
                for (index, &part) in self.body[parts].iter().enumerate() {
                    self.out.push_str(if index == 0 { " " } else { ", " });
                    match part {
                        Part::Value(place) => self.place(place),
                        Part::Block(place) => {
                            self.out.push_str("block ");
                            self.place(place);
                        }
                    }
                }
            }
            Stmt::Bounds(place) => {
                self.out.push_str("bounds ");
                self.place(place);
            }
            Stmt::End(local) => {
                self.out.push_str("end ");
                self.local(local);
            }
            Stmt::Use(place) => {
                self.out.push_str("use ");
                self.place(place);
            }
            Stmt::Asm(asm) => self.asm(&self.body[asm]),
        }
    }

    fn asm(&mut self, asm: &Asm) {
        self.out.push_str("asm [");
        for (index, &(entry, bind)) in asm.binds.iter().enumerate() {
            self.comma(index);
            put!(self, "{entry}: ");
            match bind {
                AsmBind::In(value) => self.operand(value),
                AsmBind::Out { place, reads } => {
                    self.out.push_str(if reads { "in out " } else { "out " });
                    self.place(place);
                }
            }
        }
        self.out.push(']');
    }

    fn exit(&mut self, exit: Exit) {
        match exit {
            Exit::Goto(to) => {
                self.out.push_str("goto ");
                self.block(to);
            }
            Exit::Switch { on, cases, otherwise } => {
                self.out.push_str("switch ");
                self.operand(on);
                self.out.push_str(" { ");
                for &(value, to) in &self.body[cases] {
                    put!(self, "{value} => ");
                    self.block(to);
                    self.out.push_str(", ");
                }
                self.out.push_str("_ => ");
                self.block(otherwise);
                self.out.push_str(" }");
            }
            Exit::Return => self.out.push_str("return"),
            Exit::Trap(trap) => {
                let why = match trap {
                    Trap::Overflow => "overflow",
                    Trap::Bounds => "bounds",
                    Trap::CharBoundary => "char boundary",
                    Trap::OutOfMemory => "out of memory",
                    Trap::DivideByZero => "divide by zero",
                    Trap::Panic => "panic",
                };
                put!(self, "trap \"{why}\"");
            }
            Exit::Unreachable => self.out.push_str("unreachable"),
        }
    }

    // Values

    fn value(&mut self, value: Value, ty: TyId) {
        match value {
            Value::Use(operand) => self.operand(operand),
            Value::Borrow { mutable, place, only } => {
                self.out.push_str(if mutable { "&mut " } else { "&" });
                self.place(place);
                if !only.is_empty() {
                    self.out.push_str(" only { ");
                    for (index, &part) in self.body[only].iter().enumerate() {
                        self.comma(index);
                        self.place(part);
                    }
                    self.out.push_str(" }");
                }
            }
            Value::Address { mutable, place } => {
                self.out.push_str(if mutable { "@raw_mut(" } else { "@raw(" });
                self.place(place);
                self.out.push(')');
            }
            Value::Unary(op, operand) => {
                match op {
                    UnOp::Neg(mode) => put_op(&mut self.out, "-", mode),
                    UnOp::Not => self.out.push_str("not "),
                }
                self.operand(operand);
            }
            Value::Binary(op, lhs, rhs) => {
                self.operand(lhs);
                self.out.push(' ');
                self.binary(op);
                self.out.push(' ');
                self.operand(rhs);
            }
            Value::Convert(how, operand) => {
                self.operand(operand);
                self.out.push_str(" as ");
                let ty = self.db.show(ty);
                self.out.push_str(&ty);
                self.out.push_str(match how {
                    Convert::Number => " by number",
                    Convert::Pointer => " by pointer",
                    Convert::Expose => " by expose",
                    Convert::Slice => " by slice",
                    Convert::Object => " by object",
                    Convert::Upcast => " by upcast",
                });
            }
            Value::Build(parts) => {
                let is_list = matches!(self.db.types.kind(ty), TyKind::Array(..) | TyKind::Simd(..));
                self.out.push_str(if is_list { "[" } else { ".{ " });
                self.operands(parts);
                self.out.push_str(if is_list { "]" } else { " }" });
            }
            Value::Variant { index, payload } => {
                self.out.push_str(".{ ");
                self.part_name(ty, index);
                self.out.push_str(": ");
                self.operand(payload);
                self.out.push_str(" }");
            }
            Value::Repeat { value, count } => {
                self.out.push('[');
                self.operand(value);
                self.out.push_str("; ");
                self.constant(self.tables[count]);
                self.out.push(']');
            }
            Value::Tag(place) => {
                self.out.push_str("tag ");
                self.place(place);
            }
            Value::Len(place) => {
                self.out.push_str("len ");
                self.place(place);
            }
            Value::TypeOf(place) => {
                self.out.push_str("type ");
                self.place(place);
            }
        }
    }

    fn binary(&mut self, op: BinOp) {
        let (text, mode) = match op {
            BinOp::Add(mode) => ("+", mode),
            BinOp::Sub(mode) => ("-", mode),
            BinOp::Mul(mode) => ("*", mode),
            BinOp::Div(mode) => ("/", mode),
            BinOp::Rem(mode) => ("%", mode),
            BinOp::Shl(mode) => ("<<", mode),
            BinOp::Shr(mode) => (">>", mode),
            BinOp::BitAnd => ("&", Mode::Checked),
            BinOp::BitOr => ("|", Mode::Checked),
            BinOp::BitXor => ("^", Mode::Checked),
            BinOp::Compare(how) => (compare(how), Mode::Checked),
            BinOp::Concat => ("++", Mode::Checked),
        };
        put_op(&mut self.out, text, mode);
    }

    fn operands(&mut self, list: List<Operand>) {
        for (index, &operand) in self.body[list].iter().enumerate() {
            self.comma(index);
            self.operand(operand);
        }
    }

    fn operand(&mut self, operand: Operand) {
        match operand {
            Operand::Copy(place) => {
                self.out.push_str("copy ");
                self.place(place);
            }
            Operand::Move(place) => {
                self.out.push_str("move ");
                self.place(place);
            }
            Operand::Const(slot) => self.slot(slot),
        }
    }

    // Places

    fn place(&mut self, id: PlaceId) {
        stack::deep(|| self.place_in(id, false));
    }

    /// `id`, in parentheses when a part of it is written after it and it needs
    /// them.
    fn place_in(&mut self, id: PlaceId, has_more: bool) {
        let place = self.body[id];
        if place.step == Step::Deref {
            self.out.push_str(if has_more { "(*" } else { "*" });
            self.parent(place.parent, false);
            self.out.push_str(if has_more { ")" } else { "" });
            return;
        }
        self.parent(place.parent, true);
        match place.step {
            Step::Local(local) => self.local(local),
            Step::Static(def) => self.out.push_str(&self.db.path(def)),
            Step::Field(index) => {
                self.out.push('.');
                self.name_in(place.parent, index);
            }
            Step::Payload(index) => {
                self.out.push('.');
                self.name_in(place.parent, index);
                self.out.push('!');
            }
            Step::Deref => {}
            Step::Index(local) => {
                self.out.push('[');
                self.local(local);
                self.out.push(']');
            }
            Step::Range { start, end } => {
                self.out.push('[');
                self.local(start);
                self.out.push_str("..");
                self.local(end);
                self.out.push(']');
            }
            Step::FromStart(index) => {
                put!(self, "[{index}]");
            }
            Step::FromEnd { back: count, .. } => {
                put!(self, "[-{count}]");
            }
            Step::Middle { front, back: 0 } => {
                put!(self, "[{front}..]");
            }
            Step::Middle { front, back } => {
                put!(self, "[{front}..-{back}]");
            }
        }
    }

    fn parent(&mut self, parent: Option<PlaceId>, has_more: bool) {
        if let Some(parent) = parent {
            stack::deep(|| self.place_in(parent, has_more));
        }
    }

    fn name_in(&mut self, parent: Option<PlaceId>, index: u32) {
        match parent {
            Some(parent) => self.part_name(self.tables[self.body[parent].ty], index),
            None => {
                put!(self, "{index}");
            }
        }
    }

    fn part_name(&mut self, ty: TyId, index: u32) {
        self.out.push_str(&self.db.show_part(ty, index));
    }

    // Callees and constants

    fn callee(&mut self, callee: Callee) {
        match callee {
            Callee::Fn(callee) => self.out.push_str(&self.db.show_member(callee.def, callee.args)),
            Callee::Value { ty, kind } => {
                let how = match kind {
                    CallKind::Call => "&",
                    CallKind::CallMut => "&mut ",
                    CallKind::CallOnce => "",
                };
                put!(self, "{{value {how}{}}}", self.db.show(ty));
            }
            Callee::Later(Later::Apply { of, .. }) => {
                put!(self, "{{apply {}}}", self.db.name_of(of.def));
            }
            Callee::Later(Later::TypeInfo { .. }) => self.out.push_str("{typeinfo}"),
            Callee::Later(Later::Satisfies { bounds }) => {
                put!(self, "{{is {}}}", self.db.show(bounds));
            }
            Callee::Compare { how, ty } => {
                put!(self, "{{compare {} {}}}", compare(how), self.db.show(ty));
            }
        }
    }

    fn slot(&mut self, slot: ConstSlot) {
        self.constant(self.tables[slot]);
    }

    fn constant(&mut self, constant: Const) {
        match constant.kind {
            ConstKind::Void => self.out.push_str("void"),
            ConstKind::Int(value) => match self.db.types.kind(constant.ty) {
                TyKind::Bool => self.out.push_str(if value == 0 { "false" } else { "true" }),
                TyKind::Char => match u32::try_from(value).ok().and_then(char::from_u32) {
                    Some(value) => {
                        put!(self, "{value:?}");
                    }
                    None => {
                        put!(self, "char({value})");
                    }
                },
                _ => {
                    put!(self, "{value}{}", self.db.show(constant.ty));
                }
            },
            ConstKind::Float(bits) => {
                put!(self, "{:?}{}", f64::from_bits(bits), self.db.show(constant.ty));
            }
            ConstKind::Str(text) => {
                put!(self, "{:?}", self.db.text(text));
            }
            ConstKind::CStr(text) => {
                put!(self, "c{:?}", self.db.text(text));
            }
            ConstKind::Value(value) => self.out.push_str(&self.db.show_value(value)),
            ConstKind::Item { of, by_ref } => {
                put!(
                    self,
                    "{}{}",
                    if by_ref { "&" } else { "" },
                    self.db.show_member(of.def, of.args)
                );
            }
            ConstKind::Fn(of) => {
                put!(self, "fn {}", self.db.show_member(of.def, of.args));
            }
            ConstKind::Computed { index, by_ref } => {
                put!(self, "{}computed {index}", if by_ref { "&" } else { "" });
            }
            ConstKind::TypeId(ty) => {
                put!(self, "typeid({})", self.db.show(ty));
            }
            ConstKind::Type(ty) => {
                put!(self, "type {}", self.db.show(ty));
            }
            ConstKind::TypeInfo { ty, .. } => {
                put!(self, "typeinfo({})", self.db.show(ty));
            }
            ConstKind::Offset { ty, part: Some(part) } => {
                put!(self, "offsetof({}, {part})", self.db.show(ty));
            }
            ConstKind::Offset { ty, part: None } => {
                put!(self, "tagoffset({})", self.db.show(ty));
            }
            ConstKind::Satisfies { ty, bounds } => {
                put!(self, "{} is {}", self.db.show(ty), self.db.show(bounds));
            }
            ConstKind::Closure(ty) => {
                put!(self, "{} as {}", self.db.show(ty), self.db.show(constant.ty));
            }
        }
    }
}

fn compare(how: Compare) -> &'static str {
    match how {
        Compare::Eq => "==",
        Compare::Ne => "!=",
        Compare::Lt => "<",
        Compare::Le => "<=",
        Compare::Gt => ">",
        Compare::Ge => ">=",
    }
}

fn put_op(out: &mut String, op: &str, mode: Mode) {
    out.push_str(op);
    out.push_str(match mode {
        Mode::Checked => "",
        Mode::Wrapping => "%",
        Mode::Saturating => "|",
        Mode::Unchecked => "?",
    });
}
