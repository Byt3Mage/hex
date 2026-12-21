//! A checked body's typed tree as text, for tests and debugging: what the
//! checker made of the source, desugaring included, so each step from
//! syntax to MIR can be read.
//!
//! The text has two parts. First the locals, one per line with their
//! types: source locals by name, the checker's own as `$n`, and `var` for
//! the ones that may change. Then the body as nested forms, one form per
//! node, in the shape of the parser tests' output:
//!
//! ```text
//! (params x) {(let $2 (.. 0 n)) (loop 'L0 (if (< $3 $4) {...} (break 'L0)) next)}
//! ```
//!
//! Blocks are `{...}`, loops are named `'L0`, `'L1` and so on, and a call
//! names what it calls: a function, `Type::method` for a trait method, or
//! `@name` for an intrinsic. Types appear where they are part of the
//! meaning: casts, `is`, struct literals, and type values.

use std::fmt::Write;

use super::{
    display,
    items::AdtKind,
    thir::{BindMode, Callee, ConstRef, TExprId, TExprKind, TLocal, TPatId, TPatKind, TStmt, Thir},
    ty::{Field, TyId, TyKind},
};
use crate::{
    db::Db,
    syntax::ast::{BinOp, Lit, UnOp},
};

/// `thir` as text.
pub fn body(db: &mut Db, thir: &Thir) -> String {
    let mut printer = Printer { db, thir, out: String::new() };
    for index in 0..thir.locals.len() {
        printer.declaration(TLocal::new(index));
    }
    printer.out.push_str("(params");
    for &pat in thir.list(thir.params) {
        printer.out.push(' ');
        printer.pat(pat);
    }
    printer.out.push(')');
    if let Some(body) = thir.body {
        printer.out.push(' ');
        printer.expr(body);
    }
    printer.out.push('\n');
    printer.out
}

struct Printer<'a> {
    db: &'a mut Db,
    thir: &'a Thir,
    out: String,
}

impl Printer<'_> {
    // ---------------------------------------------------------------------
    // Locals and types

    /// One line declaring `local`: `var name: type`.
    fn declaration(&mut self, local: TLocal) {
        let decl = self.thir[local];
        if decl.mutable {
            self.out.push_str("var ");
        }
        self.local(local);
        let ty = display::show(self.db, decl.ty);
        let _ = writeln!(self.out, ": {ty}");
    }

    /// A local's name: its source name, or `$n` for the checker's own.
    fn local(&mut self, local: TLocal) {
        match self.thir[local].name {
            Some(name) => {
                let name = self.db.name(name).to_string();
                self.out.push_str(&name);
            }
            None => {
                let _ = write!(self.out, "${}", local.index());
            }
        }
    }

    fn ty(&mut self, ty: TyId) {
        let text = display::show(self.db, ty);
        self.out.push_str(&text);
    }

    /// The name of field `index` of the struct or union type `ty`.
    fn field(&mut self, ty: TyId, index: u32) {
        let mut ty = ty;
        while let TyKind::Ref { to, .. } = self.db.types.kind(ty) {
            ty = to;
        }
        let fields: Vec<Field> = match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Struct(fields) | AdtKind::Union(fields) => fields.iter().map(|&(f, _)| f).collect(),
                AdtKind::Enum { .. } => Vec::new(),
            },
            TyKind::Record { fields, .. } => self.db.types.list(fields).iter().map(|&(f, _)| f).collect(),
            _ => Vec::new(),
        };
        match fields.get(index as usize) {
            Some(Field::Named(name)) => {
                let name = self.db.name(*name).to_string();
                self.out.push_str(&name);
            }
            _ => {
                let _ = write!(self.out, "{index}");
            }
        }
    }

    /// The name of variant `index` of the enum type `ty`.
    fn variant(&mut self, ty: TyId, index: u32) {
        let name = match self.db.types.kind(ty) {
            TyKind::Enum { variants, .. } => Some(self.db.types.at(variants, index as usize).0),
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Enum { variants, .. } => variants.get(index as usize).map(|&(name, _)| name),
                _ => None,
            },
            _ => None,
        };
        match name {
            Some(name) => {
                let name = self.db.name(name).to_string();
                let _ = write!(self.out, ".{name}");
            }
            None => {
                let _ = write!(self.out, ".{index}");
            }
        }
    }

    /// What a call calls.
    fn callee(&mut self, callee: &Callee) {
        match *callee {
            Callee::Fn { def, .. } => {
                let name = display::def_name(self.db, def);
                self.out.push_str(&name);
            }
            Callee::Trait { method, self_ty, .. } => {
                self.ty(self_ty);
                let name = display::def_name(self.db, method);
                let _ = write!(self.out, "::{name}");
            }
            Callee::Intrinsic { which, .. } => {
                let _ = write!(self.out, "@{}", super::tables::intrinsics::name(which));
            }
            Callee::Primitive => self.out.push_str("primitive"),
            Callee::Dynamic { method } => {
                let name = display::def_name(self.db, method);
                let _ = write!(self.out, "dyn::{name}");
            }
        }
    }

    /// A constant with generic arguments: `(impl N)` for an inherent
    /// impl's, `N(..)` for a constant with parameters, and `T::N` for a
    /// trait's, whose impl is chosen later.
    fn assoc_const(&mut self, constant: &ConstRef) {
        match *constant {
            ConstRef::Item { def, .. } => {
                let name = display::def_name(self.db, def);
                match crate::sema::items::generic_parent(self.db, def) {
                    Some(_) => {
                        let _ = write!(self.out, "(impl {name})");
                    }
                    None => {
                        let _ = write!(self.out, "{name}(..)");
                    }
                }
            }
            ConstRef::Trait { item, self_ty, .. } => {
                self.ty(self_ty);
                let name = display::def_name(self.db, item);
                let _ = write!(self.out, "::{name}");
            }
        }
    }

    // ---------------------------------------------------------------------
    // Expressions

    /// `(head child child ...)`.
    fn form(&mut self, head: &str, children: &[TExprId]) {
        let _ = write!(self.out, "({head}");
        for &child in children {
            self.out.push(' ');
            self.expr(child);
        }
        self.out.push(')');
    }

    /// `child`, or `_` when it is missing.
    fn optional(&mut self, child: Option<TExprId>) {
        match child {
            Some(child) => self.expr(child),
            None => self.out.push('_'),
        }
    }

    fn expr(&mut self, node: TExprId) {
        let thir = self.thir;
        let ty = thir[node].ty;
        match thir[node].kind {
            TExprKind::Lit { lit, negative } => self.literal(lit, negative),
            TExprKind::Local(local) => self.local(local),
            TExprKind::Fn(callee) => {
                self.out.push_str("(fn ");
                self.callee(&callee);
                self.out.push(')');
            }
            TExprKind::Const(def) => {
                let name = display::def_name(self.db, def);
                self.out.push_str(&name);
            }
            TExprKind::AssocConst(constant) => self.assoc_const(&constant),
            TExprKind::ConstParam(param) => {
                let _ = write!(self.out, "(param {})", param.index);
            }
            TExprKind::EnumVariant(index) => self.variant(ty, index),
            TExprKind::Type(of) => {
                self.out.push_str("(type ");
                self.ty(of);
                self.out.push(')');
            }
            TExprKind::Module(def) => {
                let name = crate::sema::display::def_name(self.db, def);
                let _ = write!(self.out, "(module {name})");
            }
            TExprKind::Decls { from, .. } => {
                self.out.push_str("(decls ");
                match from {
                    crate::reflect::Source::Module(def) => {
                        let name = crate::sema::display::def_name(self.db, def);
                        let _ = write!(self.out, "module {name}");
                    }
                    crate::reflect::Source::Type(of) => self.ty(of),
                }
                self.out.push(')');
            }
            TExprKind::Static(_) => self.out.push_str("static"),
            TExprKind::Comptime(_) => self.out.push_str("(comptime)"),
            TExprKind::Void => self.out.push_str("void"),
            TExprKind::Field { base, index } => {
                self.out.push_str("(. ");
                self.expr(base);
                self.out.push(' ');
                self.field(thir[base].ty, index);
                self.out.push(')');
            }
            TExprKind::Deref(pointer) => self.form("*", &[pointer]),
            TExprKind::Index { base, index } => self.form("index", &[base, index]),
            TExprKind::Present(optional) => self.form("present", &[optional]),
            TExprKind::Unwrap(optional) => self.form("!", &[optional]),
            TExprKind::UnionField { base, index } => {
                self.out.push_str("(.? ");
                self.expr(base);
                self.out.push(' ');
                self.field(thir[base].ty, index);
                self.out.push(')');
            }
            TExprKind::OptChain { base, then, flatten, take } => {
                let form = match (flatten, take) {
                    (true, _) => "?.flat",
                    (false, true) => "?.take",
                    (false, false) => "?.",
                };
                self.form(form, &[base, then])
            }
            TExprKind::Chained => self.out.push_str("chained"),
            TExprKind::OrElse { lhs, rhs } => self.form("or-else", &[lhs, rhs]),
            TExprKind::IsVariant { value, index } => {
                self.out.push_str("(is-variant ");
                self.expr(value);
                self.out.push(' ');
                self.field(thir[value].ty, index);
                self.out.push(')');
            }
            TExprKind::Tag(value) => self.form("tag", &[value]),
            TExprKind::TagName(value) => self.form("tagname", &[value]),
            TExprKind::Borrow { place, mutable } => self.form(if mutable { "&mut" } else { "&" }, &[place]),
            TExprKind::Slice { base, start, end, mutable } => {
                self.out.push_str(if mutable { "(&mut[..] " } else { "(&[..] " });
                self.expr(base);
                self.out.push(' ');
                self.optional(start);
                self.out.push(' ');
                self.optional(end);
                self.out.push(')');
            }
            TExprKind::Call { callee, args } => {
                self.out.push_str("(call ");
                self.callee(&callee);
                for &arg in thir.list(args) {
                    self.out.push(' ');
                    self.expr(arg);
                }
                self.out.push(')');
            }
            TExprKind::CallValue { callee, args } => {
                let mut children = vec![callee];
                children.extend_from_slice(thir.list(args));
                self.form("call-value", &children);
            }
            TExprKind::Unary { op, callee, operand } => self.operator(unary_text(op), &callee, &[operand]),
            TExprKind::Binary { op, callee, lhs, rhs } => self.operator(binary_text(op), &callee, &[lhs, rhs]),
            TExprKind::Compare { op, lhs, rhs } => self.form(binary_text(op), &[lhs, rhs]),
            TExprKind::Logic { and, lhs, rhs } => self.form(if and { "and" } else { "or" }, &[lhs, rhs]),
            TExprKind::Concat { lhs, rhs } => self.form("++", &[lhs, rhs]),
            TExprKind::Cast { value, .. } => {
                self.out.push_str("(as ");
                self.expr(value);
                self.out.push(' ');
                self.ty(ty);
                self.out.push(')');
            }
            TExprKind::Coerce { value, coercion } => {
                let head = format!("coerce {coercion:?}");
                self.form(&head, &[value]);
            }
            TExprKind::Is { ty: tested, .. } => {
                self.out.push_str("(is ");
                self.ty(tested);
                self.out.push(')');
            }
            TExprKind::Assign { place, value } => self.form("=", &[place, value]),
            TExprKind::CompoundAssign { op, callee, place, value } => {
                let head = format!("{}=", binary_text(op));
                self.operator(&head, &callee, &[place, value]);
            }
            TExprKind::Struct { fields } => {
                self.ty(ty);
                self.out.push_str(" {");
                for (position, field) in thir.list(fields).iter().enumerate() {
                    if position > 0 {
                        self.out.push_str(", ");
                    }
                    self.field(ty, field.index);
                    self.out.push_str(": ");
                    self.expr(field.value);
                }
                self.out.push('}');
            }
            TExprKind::UnionVariant { index, payload } => {
                self.ty(ty);
                self.out.push_str(" {");
                self.field(ty, index);
                if let Some(payload) = payload {
                    self.out.push_str(": ");
                    self.expr(payload);
                }
                self.out.push('}');
            }
            TExprKind::Array(elems) => {
                self.out.push('[');
                for (position, &elem) in thir.list(elems).iter().enumerate() {
                    if position > 0 {
                        self.out.push(' ');
                    }
                    self.expr(elem);
                }
                self.out.push(']');
            }
            TExprKind::Repeat(value) => self.form("repeat", &[value]),
            TExprKind::Closure(index) => {
                let closure = thir[index];
                let _ = write!(self.out, "(closure #{} (", index.index());
                for (position, &pat) in thir.list(closure.params).iter().enumerate() {
                    if position > 0 {
                        self.out.push(' ');
                    }
                    self.pat(pat);
                }
                self.out.push_str(") (captures");
                for &capture in thir.list(closure.captures) {
                    self.out.push(' ');
                    self.expr(capture);
                }
                self.out.push_str(") ");
                self.expr(closure.body);
                self.out.push(')');
            }
            TExprKind::Block { stmts, tail } => {
                self.out.push('{');
                let mut first = true;
                for stmt in thir.list(stmts) {
                    if !std::mem::replace(&mut first, false) {
                        self.out.push(' ');
                    }
                    match *stmt {
                        TStmt::Let { pat, value, otherwise } => {
                            self.out.push_str("(let ");
                            self.pat(pat);
                            if let Some(value) = value {
                                self.out.push(' ');
                                self.expr(value);
                            }
                            if let Some(otherwise) = otherwise {
                                self.out.push_str(" else ");
                                self.expr(otherwise);
                            }
                            self.out.push(')');
                        }
                        TStmt::Expr(value) => self.expr(value),
                        TStmt::Defer(value) => {
                            self.out.push_str("(defer ");
                            self.expr(value);
                            self.out.push(')');
                        }
                    }
                }
                if let Some(tail) = tail {
                    if !first {
                        self.out.push(' ');
                    }
                    self.expr(tail);
                }
                self.out.push('}');
            }
            TExprKind::If { cond, then, otherwise } => {
                let mut children = vec![cond, then];
                children.extend(otherwise);
                self.form("if", &children);
            }
            TExprKind::LetCond { pat, value } => {
                self.out.push_str("(let ");
                self.pat(pat);
                self.out.push(' ');
                self.expr(value);
                self.out.push(')');
            }
            TExprKind::Match { scrutinee, arms } => {
                self.out.push_str("(match ");
                self.expr(scrutinee);
                for arm in thir.list(arms) {
                    self.out.push_str(" (");
                    self.pat(arm.pat);
                    if let Some(guard) = arm.guard {
                        self.out.push_str(" if ");
                        self.expr(guard);
                    }
                    self.out.push_str(" => ");
                    self.expr(arm.body);
                    self.out.push(')');
                }
                self.out.push(')');
            }
            TExprKind::Loop { id, body, next } => {
                let _ = write!(self.out, "(loop 'L{} ", id.0);
                self.expr(body);
                if let Some(next) = next {
                    self.out.push_str(" next ");
                    self.expr(next);
                }
                self.out.push(')');
            }
            TExprKind::Break { id, value } => {
                let _ = write!(self.out, "(break 'L{}", id.0);
                if let Some(value) = value {
                    self.out.push(' ');
                    self.expr(value);
                }
                self.out.push(')');
            }
            TExprKind::Continue(id) => {
                let _ = write!(self.out, "(continue 'L{})", id.0);
            }
            TExprKind::Return(value) => {
                let children: Vec<TExprId> = value.into_iter().collect();
                self.form("return", &children);
            }
            TExprKind::Try(value) => self.form("try", &[value]),
            TExprKind::Catch { lhs, binding, handler } => {
                self.out.push_str("(catch ");
                self.expr(lhs);
                self.out.push(' ');
                match binding {
                    Some(binding) => self.pat(binding),
                    None => self.out.push('_'),
                }
                self.out.push(' ');
                self.expr(handler);
                self.out.push(')');
            }
            TExprKind::Trap(trap) => {
                let _ = write!(self.out, "(trap {})", trap.name());
            }
            TExprKind::Deferred(_) => self.out.push_str("deferred"),
            TExprKind::Waiting => self.out.push_str("waiting"),
            TExprKind::Error(_) => self.out.push_str("error"),
        }
    }

    /// An operator form: `(op a b)`, naming the trait method it calls when
    /// it is not one instruction, as in `(+ Vec2::add a b)`.
    fn operator(&mut self, op: &str, callee: &Callee, operands: &[TExprId]) {
        let _ = write!(self.out, "({op}");
        if *callee != Callee::Primitive {
            self.out.push(' ');
            self.callee(callee);
        }
        for &operand in operands {
            self.out.push(' ');
            self.expr(operand);
        }
        self.out.push(')');
    }

    fn literal(&mut self, lit: Lit, negative: bool) {
        if negative {
            self.out.push('-');
        }
        match lit {
            Lit::Int(value) => {
                let _ = write!(self.out, "{value}");
            }
            Lit::Float(bits) => {
                let _ = write!(self.out, "{:?}", f64::from_bits(bits));
            }
            Lit::Str(text) => {
                let text = self.db.name(text).to_string();
                let _ = write!(self.out, "{text:?}");
            }
            Lit::Char(c) => {
                let _ = write!(self.out, "{c:?}");
            }
            Lit::Bool(value) => {
                let _ = write!(self.out, "{value}");
            }
            Lit::Null => self.out.push_str("null"),
        }
    }

    // ---------------------------------------------------------------------
    // Patterns

    fn pat(&mut self, pat: TPatId) {
        let thir = self.thir;
        let ty = thir[pat].ty;
        match thir[pat].kind {
            TPatKind::Wild => self.out.push('_'),
            TPatKind::Bind { local, mode } => {
                self.out.push_str(match mode {
                    BindMode::Value => "",
                    BindMode::Ref => "ref ",
                    BindMode::RefMut => "ref mut ",
                });
                self.local(local);
            }
            TPatKind::Deref(inner) => {
                self.out.push_str("(* ");
                self.pat(inner);
                self.out.push(')');
            }
            TPatKind::Value(value) => self.expr(value),
            TPatKind::Null => self.out.push_str("null"),
            TPatKind::Range { lo, hi, inclusive } => self.form(if inclusive { "..=" } else { ".." }, &[lo, hi]),
            TPatKind::Struct { fields } => {
                self.out.push('{');
                for (position, field) in thir.list(fields).iter().enumerate() {
                    if position > 0 {
                        self.out.push_str(", ");
                    }
                    self.field(ty, field.index);
                    self.out.push_str(": ");
                    self.pat(field.pat);
                }
                self.out.push('}');
            }
            TPatKind::UnionVariant { index, payload } => {
                self.out.push('{');
                self.field(ty, index);
                if let Some(payload) = payload {
                    self.out.push_str(": ");
                    self.pat(payload);
                }
                self.out.push('}');
            }
            TPatKind::EnumVariant(index) => self.variant(ty, index),
            TPatKind::Or(alternatives) => {
                self.out.push_str("(|");
                for &alternative in thir.list(alternatives) {
                    self.out.push(' ');
                    self.pat(alternative);
                }
                self.out.push(')');
            }
            TPatKind::Present(inner) => {
                self.out.push_str("(! ");
                self.pat(inner);
                self.out.push(')');
            }
            TPatKind::Error(_) => self.out.push_str("error"),
        }
    }
}

/// How a unary operator is written.
fn unary_text(op: UnOp) -> &'static str {
    match op {
        UnOp::Neg => "-",
        UnOp::BitNot => "~",
        UnOp::Not => "not",
        UnOp::Deref => "*",
        UnOp::RawPtr => "*raw",
        UnOp::Optional => "?",
        UnOp::Ref => "&",
        UnOp::RefMut => "&mut",
        UnOp::Try => "try",
        UnOp::Comptime => "comptime",
    }
}

/// How a binary operator is written.
fn binary_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Concat => "++",
    }
}
