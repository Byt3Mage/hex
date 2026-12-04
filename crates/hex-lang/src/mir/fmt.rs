//! MIR bodies as text, for tests and debugging. The format reads top to
//! bottom like the body runs:
//!
//! ```text
//! fn add(_1: i64, _2: i64): i64 {
//!     let _0: i64;
//!     let _3: bool;
//!
//!     bb0: {
//!         _3 = overflows Add copy _1, copy _2;
//!         check copy _3 == false else trap overflow;
//!         _0 = Add copy _1, copy _2;
//!         return;
//!     }
//! }
//! ```
//!
//! A local written in the source is followed by its name in a comment, and
//! a `var` local is declared with `let var`.

use std::fmt::Write;

use super::{
    body::{Body, LocalKind},
    instance,
    operand::{Const, Operand},
    place::{Base, Place, Proj},
    stmt::{Callee, Rvalue, Stmt, Terminator},
};
use crate::{
    db::Db,
    sema::{
        display::show,
        ty::{Prim, TyId, TyKind},
    },
};

/// The whole body as text.
pub fn body(db: &mut Db, body: &Body) -> String {
    let mut out = String::new();
    let params: Vec<String> = (1..=body.arg_count)
        .map(|index| format!("_{index}: {}", show(db, body.locals[index].ty)))
        .collect();
    let name = instance::show(db, body.instance);
    let ret = show(db, body.locals[0].ty);
    writeln!(out, "fn {name}({}): {ret} {{", params.join(", ")).unwrap();
    let names = local_names(db, body);
    for (index, decl) in body.locals.iter().enumerate() {
        if (1..=body.arg_count).contains(&index) {
            continue;
        }
        let var = if decl.mutable { "var " } else { "" };
        let comment = names[index]
            .as_ref()
            .map(|name| format!(" // {name}"))
            .unwrap_or_default();
        writeln!(out, "    let {var}_{index}: {};{comment}", show(db, decl.ty)).unwrap();
    }
    for (b, block) in body.blocks.iter().enumerate() {
        writeln!(out, "\n    bb{b}: {{").unwrap();
        for stmt in &block.stmts {
            writeln!(out, "        {};", self::stmt(db, stmt)).unwrap();
        }
        let term = match &block.term {
            Some(term) => terminator(db, term),
            None => "unfinished".to_string(),
        };
        writeln!(out, "        {term};\n    }}").unwrap();
    }
    out.push_str("}\n");
    out
}

/// The source name of each local that has one.
fn local_names(db: &mut Db, body: &Body) -> Vec<Option<String>> {
    let Some(owner) = db.instances.get(body.instance).owner() else {
        return vec![None; body.locals.len()];
    };
    let resolution = db.resolve_def(owner);
    body.locals
        .iter()
        .map(|decl| match decl.kind {
            LocalKind::User(id) | LocalKind::Arg(Some(id)) => {
                Some(db.name(resolution.locals[id.index()].name.name).to_string())
            }
            _ => None,
        })
        .collect()
}

pub fn stmt(db: &mut Db, stmt: &Stmt) -> String {
    match stmt {
        Stmt::Assign(place, value) => format!("{} = {}", self::place(db, place), rvalue(db, value)),
        Stmt::Check { cond, expected, trap } => {
            format!("check {} == {expected} else trap {}", operand(db, cond), trap.name())
        }
    }
}

pub fn place(db: &mut Db, place: &Place) -> String {
    let mut text = match place.base {
        Base::Local(local) => format!("_{}", local.index()),
        Base::Const(id) => format!("const {}", instance::show(db, id)),
    };
    for proj in place.proj.iter() {
        text = match proj {
            Proj::Field(index) => format!("{text}.{index}"),
            Proj::Deref => format!("(*{text})"),
            Proj::Index(local) => format!("{text}[_{}]", local.index()),
            Proj::Payload(index) => format!("{text}.payload({index})"),
            Proj::Present => format!("{text}.present"),
        };
    }
    text
}

pub fn operand(db: &mut Db, operand: &Operand) -> String {
    match operand {
        Operand::Copy(place) => format!("copy {}", self::place(db, place)),
        Operand::Move(place) => format!("move {}", self::place(db, place)),
        Operand::Const(constant) => format!("const {}", self::constant(db, constant)),
    }
}

/// A constant written as its value with its type: `1_i64`, `true`,
/// `'a'`, `2.5_f64`.
fn constant(db: &mut Db, constant: &Const) -> String {
    match constant {
        Const::Scalar { ty, bits } => scalar(db, *ty, *bits),
        Const::Void => "void".to_string(),
        Const::Str(text) => format!("{:?}", db.name(*text)),
        Const::Fn(id) => format!("fn {}", instance::show(db, *id)),
        Const::Type(ty) => format!("type {}", crate::sema::display::show(db, *ty)),
        Const::Static(id) => {
            let value = crate::sema::poly::Poly::static_value(*id);
            crate::sema::display::show_value(db, &value)
        }
        Const::TypeInfo { ty, viewer } => {
            let ty = crate::sema::display::show(db, *ty);
            match viewer {
                crate::reflect::Viewer::Module(_) => format!("typeinfo {ty}"),
                crate::reflect::Viewer::Everywhere => format!("typeinfo {ty} (everywhere)"),
            }
        }
    }
}

fn scalar(db: &mut Db, ty: TyId, bits: u64) -> String {
    let value = match db.types.kind(ty) {
        TyKind::Prim(Prim::Bool) => return (bits != 0).to_string(),
        TyKind::Prim(Prim::Char) => return format!("{:?}", char::from_u32(bits as u32).unwrap_or('\u{fffd}')),
        TyKind::Prim(Prim::I8) => (bits as i8).to_string(),
        TyKind::Prim(Prim::I16) => (bits as i16).to_string(),
        TyKind::Prim(Prim::I32) => (bits as i32).to_string(),
        TyKind::Prim(Prim::I64) => (bits as i64).to_string(),
        TyKind::Prim(Prim::F32) => f32::from_bits(bits as u32).to_string(),
        TyKind::Prim(Prim::F64) => f64::from_bits(bits).to_string(),
        _ => bits.to_string(),
    };
    format!("{value}_{}", show(db, ty))
}

fn operands(db: &mut Db, operands: &[Operand]) -> String {
    let parts: Vec<String> = operands.iter().map(|o| operand(db, o)).collect();
    parts.join(", ")
}

pub fn rvalue(db: &mut Db, value: &Rvalue) -> String {
    match value {
        Rvalue::Use(o) => operand(db, o),
        Rvalue::Binary(op, a, b) => format!("{op:?} {}, {}", operand(db, a), operand(db, b)),
        Rvalue::Overflows(op, a, b) => format!("overflows {op:?} {}, {}", operand(db, a), operand(db, b)),
        Rvalue::Unary(op, o) => format!("{op:?} {}", operand(db, o)),
        Rvalue::Cast(cast, o, to) => format!("cast {cast:?} {} as {}", operand(db, o), show(db, *to)),
        Rvalue::Coerce(coercion, o, to) => format!("coerce {coercion:?} {} as {}", operand(db, o), show(db, *to)),
        Rvalue::Ref { mutable, place } => format!("&{}{}", if *mutable { "mut " } else { "" }, self::place(db, place)),
        Rvalue::SubSlice { mutable, place, start, end } => format!(
            "&{}{}[{}..{}]",
            if *mutable { "mut " } else { "" },
            self::place(db, place),
            operand(db, start),
            operand(db, end)
        ),
        Rvalue::Aggregate(ty, fields) => format!("{} {{ {} }}", show(db, *ty), operands(db, fields)),
        Rvalue::Variant { ty, index, payload } => {
            format!("{} variant {index} {{ {} }}", show(db, *ty), operand(db, payload))
        }
        Rvalue::Repeat(o, count) => format!("[{}; {count}]", operand(db, o)),
        Rvalue::Null(ty) => format!("null {}", show(db, *ty)),
        Rvalue::IsPresent(p) => format!("is_present {}", place(db, p)),
        Rvalue::VariantIndex(p) => format!("variant_index {}", place(db, p)),
        Rvalue::Len(p) => format!("len {}", place(db, p)),
        Rvalue::Call(callee, args) => {
            let callee = match callee {
                Callee::Fn(id) => instance::show(db, *id),
                Callee::Value(function) => format!("({})", operand(db, function)),
                Callee::Dynamic { method, object } => format!("dyn #{method} of {}", operand(db, object)),
            };
            format!("call {callee}({})", operands(db, args))
        }
        Rvalue::Intrinsic(which, args) => format!("intrinsic {which:?}({})", operands(db, args)),
    }
}

pub fn terminator(db: &mut Db, term: &Terminator) -> String {
    match term {
        Terminator::Goto(target) => format!("goto bb{}", target.index()),
        Terminator::If { cond, then, otherwise } => {
            format!(
                "if {} then bb{} else bb{}",
                operand(db, cond),
                then.index(),
                otherwise.index()
            )
        }
        Terminator::Switch { value, cases, otherwise } => {
            let cases: Vec<String> = cases
                .iter()
                .map(|(bits, target)| format!("{bits}: bb{}", target.index()))
                .collect();
            format!(
                "switch {} [{}, otherwise: bb{}]",
                operand(db, value),
                cases.join(", "),
                otherwise.index()
            )
        }
        Terminator::Return => "return".to_string(),
        Terminator::Trap(trap) => format!("trap {}", trap.name()),
        Terminator::Unreachable => "unreachable".to_string(),
    }
}
