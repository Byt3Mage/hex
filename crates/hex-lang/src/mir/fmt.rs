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
    body::{Body, LocalKind, Lowering},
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
    let name = match body.source {
        Lowering::Instance(id) => instance::show(db, id),
        Lowering::GenericBody(def) => format!("generic {}", crate::sema::display::def_name(db, def)),
        Lowering::GenericClosure(closure) => {
            format!(
                "generic {}::closure#{}",
                crate::sema::display::def_name(db, closure.owner),
                closure.index
            )
        }
    };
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
            writeln!(out, "        {};", self::stmt(db, body, stmt)).unwrap();
        }
        let term = terminator(db, body, &block.term);
        writeln!(out, "        {term};\n    }}").unwrap();
    }
    out.push_str("}\n");
    out
}

/// The source name of each local that has one.
fn local_names(db: &mut Db, body: &Body) -> Vec<Option<String>> {
    let Some(owner) = body.source.owner(db) else {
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

pub fn stmt(db: &mut Db, body: &Body, stmt: &Stmt) -> String {
    match stmt {
        Stmt::Assign(place, value) => format!("{} = {}", self::place(db, body, place), rvalue(db, body, value)),
        Stmt::Check { cond, expected, trap } => {
            format!(
                "check {} == {expected} else trap {}",
                operand(db, body, cond),
                trap.name()
            )
        }
    }
}

pub fn place(db: &mut Db, body: &Body, place: &Place) -> String {
    let mut text = match place.base {
        Base::Local(local) => format!("_{}", local.index()),
        Base::Const(id) => format!("const {}", instance::show(db, id)),
        Base::AbstractConst(ty) => format!("abstract const {}", show(db, ty)),
    };
    for proj in body.projs(*place) {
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

pub fn operand(db: &mut Db, body: &Body, operand: &Operand) -> String {
    match operand {
        Operand::Copy(place) => format!("copy {}", self::place(db, body, place)),
        Operand::Move(place) => format!("move {}", self::place(db, body, place)),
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
        Const::Module(def) => format!("module {}", crate::sema::display::def_name(db, *def)),
        Const::Decls { from: crate::reflect::Source::Module(def), .. } => {
            format!("decls module {}", crate::sema::display::def_name(db, *def))
        }
        Const::Decls { from: crate::reflect::Source::Type(ty), .. } => {
            format!("decls {}", crate::sema::display::show(db, *ty))
        }
        Const::Static(id) => {
            let value = crate::sema::poly::Poly::static_value(*id);
            crate::sema::display::show_poly(db, &value)
        }
        Const::TypeInfo { ty, .. } => format!("typeinfo {}", crate::sema::display::show(db, *ty)),
        Const::Layout(ty) => format!("layout {}", crate::sema::display::show(db, *ty)),
        Const::TypeId(ty) => format!("typeid {}", crate::sema::display::show(db, *ty)),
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

fn operands(db: &mut Db, body: &Body, operands: &[Operand]) -> String {
    let parts: Vec<String> = operands.iter().map(|o| operand(db, body, o)).collect();
    parts.join(", ")
}

pub fn rvalue(db: &mut Db, body: &Body, value: &Rvalue) -> String {
    match value {
        Rvalue::Use(o) => operand(db, body, o),
        Rvalue::Binary(op, a, b) => format!("{op:?} {}, {}", operand(db, body, a), operand(db, body, b)),
        Rvalue::Overflows(op, a, b) => format!("overflows {op:?} {}, {}", operand(db, body, a), operand(db, body, b)),
        Rvalue::Unary(op, o) => format!("{op:?} {}", operand(db, body, o)),
        Rvalue::Cast(cast, o, to) => format!("cast {cast:?} {} as {}", operand(db, body, o), show(db, *to)),
        Rvalue::Coerce(coercion, o, to) => format!("coerce {coercion:?} {} as {}", operand(db, body, o), show(db, *to)),
        Rvalue::Ref { mutable, place } => format!(
            "&{}{}",
            if *mutable { "mut " } else { "" },
            self::place(db, body, place)
        ),
        Rvalue::SubSlice { mutable, place, start, end } => format!(
            "&{}{}[{}..{}]",
            if *mutable { "mut " } else { "" },
            self::place(db, body, place),
            operand(db, body, start),
            operand(db, body, end)
        ),
        Rvalue::Aggregate(ty, fields) => format!("{} {{ {} }}", show(db, *ty), operands(db, body, fields)),
        Rvalue::Variant { ty, index, payload } => {
            format!("{} variant {index} {{ {} }}", show(db, *ty), operand(db, body, payload))
        }
        Rvalue::Repeat(o, count) => format!("[{}; {count}]", operand(db, body, o)),
        Rvalue::Null(ty) => format!("null {}", show(db, *ty)),
        Rvalue::IsPresent(p) => format!("is_present {}", place(db, body, p)),
        Rvalue::VariantIndex(p) => format!("variant_index {}", place(db, body, p)),
        Rvalue::Len(p) => format!("len {}", place(db, body, p)),
        Rvalue::Call(callee, args) => {
            let callee = match callee {
                Callee::Fn(id) => instance::show(db, *id),
                Callee::Value(function) => format!("({})", operand(db, body, function)),
                Callee::Dynamic { route, slot, object } => format!(
                    "dyn #{slot} of {} via {}{:?}",
                    operand(db, body, object),
                    route.part,
                    route.loads
                ),
            };
            format!("call {callee}({})", operands(db, body, args))
        }
        Rvalue::Intrinsic(which, args) => format!("intrinsic {which:?}({})", operands(db, body, args)),
        Rvalue::Abstract(args) => format!("abstract({})", operands(db, body, args)),
    }
}

pub fn terminator(db: &mut Db, body: &Body, term: &Terminator) -> String {
    match term {
        Terminator::Goto(target) => format!("goto bb{}", target.index()),
        Terminator::If { cond, then, otherwise } => {
            format!(
                "if {} then bb{} else bb{}",
                operand(db, body, cond),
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
                operand(db, body, value),
                cases.join(", "),
                otherwise.index()
            )
        }
        Terminator::Return => "return".to_string(),
        Terminator::Trap(trap) => format!("trap {}", trap.name()),
        Terminator::Unreachable => "unreachable".to_string(),
    }
}
