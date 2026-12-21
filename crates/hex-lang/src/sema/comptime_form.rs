//! What a value computed at compile time inside a type computes, as text
//! that does not depend on where the expression is written: the identity
//! of a `poly::ComptimeTerm`.
//!
//! A comptime value in generic code, such as the `@sizeof(T)` in
//! `[u8; @sizeof(T)]`, cannot be computed until `T` is known, so the type
//! holds it as a term. Two terms are the same value when their forms are
//! equal. The form is the checked expression (`Db::typed_comptime`) with
//! the term's arguments put in for the generic parameters of the item
//! that holds it, so `@sizeof(T)` in a function's return type and in its
//! body are one form, and `g::<List(U)>`'s `@sizeof(T)` is the form of a
//! caller's own `@sizeof(List(U))`.
//!
//! The form records every node of the typed tree in order, by kind, by
//! its operands' node numbers, and by its type. Types, generic arguments
//! and trait references are written by their interned ids, which are
//! equal exactly when they are the same. Spans, source names of locals,
//! and the resolver's local numbers take no part: they say where and how
//! the expression is written, not what it computes. The environment of an
//! expression inside a `comptime for` is written by its interned id, so
//! such expressions are equal only within one environment.
//!
//! Two expressions written differently are different forms even when
//! they always compute the same value, such as `N(T)` for a constant
//! `N(T) = @sizeof(T)` and `@sizeof(T)` itself (rule 7.6.9).

use std::{fmt::Write, rc::Rc};

use super::{
    poly::ComptimeTerm,
    subst::{Subst, params_of},
    thir::{Callee, ConstRef, TExprKind, TPatKind, Thir},
    ty::{Arg, List, TraitRefId, TyId},
};
use crate::{db::Db, mir::instance::ComptimeExpr};

/// The term for the expression `key` computed with `args`, which depend
/// on generic parameters.
pub fn term(db: &mut Db, key: ComptimeExpr, args: List<Arg>) -> ComptimeTerm {
    let params = params_of(db, db.types.list(args));
    let vars = db.types.list(args).iter().any(|&arg| db.types.arg_has_vars(arg));
    let form = form(db, key, args);
    ComptimeTerm { form, key, args, params: params.into(), vars }
}

/// The form of the expression `key`, computed with `args` given for the
/// generic parameters of the item that holds it.
pub fn form(db: &mut Db, key: ComptimeExpr, args: List<Arg>) -> Rc<str> {
    let mut out = String::new();
    write_form(db, key, args, &mut out);
    Rc::from(out)
}

/// Appends the form of `key` with `args` to `out`.
fn write_form(db: &mut Db, key: ComptimeExpr, args: List<Arg>, out: &mut String) {
    let thir = db.typed_comptime(key);
    let subst = crate::mir::instance::params_subst(db, key.owner, args);
    let _ = write!(out, "{:?} {:?} {}", key.part, key.env, thir.per_instance);
    let mut writer = Writer { db, thir: &thir, subst: &subst, args, out };
    writer.body();
}

struct Writer<'a> {
    db: &'a mut Db,
    thir: &'a Thir,
    subst: &'a Subst,
    /// The arguments the form is computed with, for nested `comptime`
    /// expressions of the same item.
    args: List<Arg>,
    out: &'a mut String,
}

impl Writer<'_> {
    /// The whole tree: locals, nodes, patterns, then the parameters, the
    /// root, and the result type.
    fn body(&mut self) {
        let thir = self.thir;
        for decl in &thir.locals {
            self.out.push_str(" local");
            self.ty(decl.ty);
            let _ = write!(self.out, " {} {} {}", decl.mutable, decl.unrolled, decl.once);
        }
        for expr in &thir.exprs {
            self.out.push_str(" expr");
            self.ty(expr.ty);
            self.expr(expr.kind);
        }
        for pat in &thir.pats {
            self.out.push_str(" pat");
            self.ty(pat.ty);
            self.pat(pat.kind);
        }

        let _ = write!(self.out, " params {:?}", thir.list(thir.params));
        let _ = write!(self.out, " root {:?}", thir.body);
        if let Some(ty) = thir.value_ty {
            self.ty(ty);
        }
    }

    /// One node, without its type.
    fn expr(&mut self, kind: TExprKind) {
        use TExprKind as K;
        let thir = self.thir;
        match kind {
            // Nothing in these is a type, an argument, or a list.
            K::Lit { .. }
            | K::Local(_)
            | K::Const(_)
            | K::EnumVariant(_)
            | K::Static(_)
            | K::Void
            | K::Field { .. }
            | K::Deref(_)
            | K::Index { .. }
            | K::Present(_)
            | K::Unwrap(_)
            | K::UnionField { .. }
            | K::OptChain { .. }
            | K::Chained
            | K::OrElse { .. }
            | K::IsVariant { .. }
            | K::Tag(_)
            | K::TagName(_)
            | K::Borrow { .. }
            | K::Slice { .. }
            | K::Compare { .. }
            | K::Logic { .. }
            | K::Concat { .. }
            | K::Cast { .. }
            | K::Coerce { .. }
            | K::Assign { .. }
            | K::UnionVariant { .. }
            | K::Repeat(_)
            | K::If { .. }
            | K::LetCond { .. }
            | K::Loop { .. }
            | K::Break { .. }
            | K::Continue(_)
            | K::Return(_)
            | K::Try(_)
            | K::Catch { .. }
            | K::Trap(_)
            | K::Waiting
            | K::Error(_) => {
                let _ = write!(self.out, " {kind:?}");
            }
            K::Fn(callee) => {
                self.out.push_str(" fn");
                self.callee(callee);
            }
            K::Call { callee, args } => {
                self.out.push_str(" call");
                self.callee(callee);
                let _ = write!(self.out, " {:?}", thir.list(args));
            }
            K::CallValue { callee, args } => {
                let _ = write!(self.out, " call-value {callee:?} {:?}", thir.list(args));
            }
            K::Unary { op, callee, operand } => {
                let _ = write!(self.out, " unary {op:?} {operand:?}");
                self.callee(callee);
            }
            K::Binary { op, callee, lhs, rhs } => {
                let _ = write!(self.out, " binary {op:?} {lhs:?} {rhs:?}");
                self.callee(callee);
            }
            K::CompoundAssign { op, callee, place, value } => {
                let _ = write!(self.out, " compound {op:?} {place:?} {value:?}");
                self.callee(callee);
            }
            K::AssocConst(ConstRef::Item { def, args }) => {
                let _ = write!(self.out, " const {def:?}");
                self.args(args);
            }
            K::AssocConst(ConstRef::Trait { item, self_ty, trait_args }) => {
                let _ = write!(self.out, " trait-const {item:?}");
                self.ty(self_ty);
                self.args(trait_args);
            }
            // A value parameter is written as the value given for it.
            K::ConstParam(param) => {
                self.out.push_str(" value-param");
                match self.subst.get(param) {
                    Some(arg) => {
                        let _ = write!(self.out, " {arg:?}");
                    }
                    None => {
                        let _ = write!(self.out, " {param:?}");
                    }
                }
            }
            K::Type(ty) => {
                self.out.push_str(" type");
                self.ty(ty);
            }
            K::Module(def) => {
                let _ = write!(self.out, " module {}", def.index());
            }
            K::Decls { from, module } => {
                let _ = write!(self.out, " decls in {}", module.index());
                match from {
                    crate::reflect::Source::Module(def) => {
                        let _ = write!(self.out, " module {}", def.index());
                    }
                    crate::reflect::Source::Type(ty) => {
                        self.out.push_str(" type");
                        self.ty(ty);
                    }
                }
            }
            K::Comptime(key) => {
                self.out.push_str(" comptime(");
                write_form(self.db, key, self.args, self.out);
                self.out.push(')');
            }
            K::Is { ty, bounds } => {
                self.out.push_str(" is");
                self.ty(ty);
                self.bounds(bounds);
            }
            K::Struct { fields } => {
                self.out.push_str(" struct");
                for field in thir.list(fields) {
                    let _ = write!(self.out, " {}={:?}", field.index, field.value);
                }
            }
            K::Array(elements) => {
                let _ = write!(self.out, " array {:?}", thir.list(elements));
            }
            K::Closure(index) => {
                let closure = thir[index];
                self.out.push_str(" closure");
                self.ty(closure.ty);
                let _ = write!(
                    self.out,
                    " {:?} {:?} {:?}",
                    thir.list(closure.params),
                    closure.body,
                    thir.list(closure.captures)
                );
            }
            K::Block { stmts, tail } => {
                let _ = write!(self.out, " block {:?} {tail:?}", thir.list(stmts));
            }
            K::Match { scrutinee, arms } => {
                let _ = write!(self.out, " match {scrutinee:?}");
                for arm in thir.list(arms) {
                    let _ = write!(self.out, " arm {:?} {:?} {:?}", arm.pat, arm.guard, arm.body);
                }
            }
            K::Deferred(locals) => {
                let _ = write!(self.out, " deferred {:?}", thir.list(locals));
            }
        }
    }

    /// One pattern, without its type.
    fn pat(&mut self, kind: TPatKind) {
        let thir = self.thir;
        match kind {
            TPatKind::Wild
            | TPatKind::Bind { .. }
            | TPatKind::Deref(_)
            | TPatKind::Value(_)
            | TPatKind::Null
            | TPatKind::Range { .. }
            | TPatKind::UnionVariant { .. }
            | TPatKind::EnumVariant(_)
            | TPatKind::Present(_)
            | TPatKind::Error(_) => {
                let _ = write!(self.out, " {kind:?}");
            }
            TPatKind::Struct { fields } => {
                self.out.push_str(" struct");
                for field in thir.list(fields) {
                    let _ = write!(self.out, " {}={:?}", field.index, field.pat);
                }
            }
            TPatKind::Or(alternatives) => {
                let _ = write!(self.out, " or {:?}", thir.list(alternatives));
            }
        }
    }

    /// What a call calls, with its arguments put in.
    fn callee(&mut self, callee: Callee) {
        match callee {
            Callee::Fn { def, args } => {
                let _ = write!(self.out, " {def:?}");
                self.args(args);
            }
            Callee::Trait { method, self_ty, trait_args, args } => {
                let _ = write!(self.out, " {method:?}");
                self.ty(self_ty);
                self.args(trait_args);
                self.args(args);
            }
            Callee::Intrinsic { which, args, .. } => {
                let _ = write!(self.out, " {which:?}");
                self.args(args);
            }
            Callee::Primitive => self.out.push_str(" primitive"),
            Callee::Dynamic { method } => {
                let _ = write!(self.out, " dyn {method:?}");
            }
        }
    }

    /// `ty` with the arguments put in, by its interned id.
    fn ty(&mut self, ty: TyId) {
        let ty = self.subst.ty(self.db, ty);
        let _ = write!(self.out, " {ty:?}");
    }

    fn arg(&mut self, arg: Arg) {
        let arg = self.subst.arg(self.db, arg);
        let _ = write!(self.out, " {arg:?}");
    }

    /// A list of generic arguments, bracketed so lists of different
    /// lengths cannot run together.
    fn args(&mut self, args: List<Arg>) {
        self.out.push_str(" [");
        for index in 0..args.len() {
            let arg = self.db.types.at(args, index);
            self.arg(arg);
        }
        self.out.push_str(" ]");
    }

    /// The traits an `is` tests for, each with its arguments and
    /// associated types put in.
    fn bounds(&mut self, bounds: List<TraitRefId>) {
        self.out.push_str(" [");
        for index in 0..bounds.len() {
            let bound = self.db.types.trait_ref(self.db.types.at(bounds, index));
            let _ = write!(self.out, " {:?}", bound.def);
            self.args(bound.args);
            for &(item, ty) in self.db.types.list(bound.assoc).to_vec().iter() {
                let _ = write!(self.out, " {item:?}=");
                self.ty(ty);
            }
        }
        self.out.push_str(" ]");
    }
}
