//! The builtins the checker types itself (see `tables::builtins`):
//! `@field`, `@typeof`, `@tag` and `@tagname`.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        tables::builtins::Special,
        thir::{TExprId, TExprKind},
        ty::{Prim, TyKind},
    },
    syntax::{
        ast::*,
        visit::{Child, for_each_child},
    },
};

impl Checker<'_> {
    /// `@name(args)` for the special builtin `which`, declared in `core`
    /// as `def`.
    pub(super) fn special(&mut self, expr: ExprId, def: DefId, which: Special, args: &[ExprId]) -> TExprId {
        match which {
            Special::Field => self.field_builtin(expr, args),
            Special::TypeOf => self.typeof_value(expr, args),
            Special::Tag | Special::TagName => self.tag(expr, def, which, args),
        }
    }

    /// `@field(x, name)`: the field of `x` named by `name`, a `&str`
    /// computed at compile time, read as `x.name` reads it.
    fn field_builtin(&mut self, expr: ExprId, args: &[ExprId]) -> TExprId {
        let &[base, name] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs {
                    name: "field",
                    expected: "a value and a field name",
                },
            );
        };
        let base = self.expr(base, None);
        let base_ty = self.ty_of(base);
        let span = self.span(expr);
        let str_ty = self.prim(Prim::Str);
        let str_ref = self.intern(TyKind::Ref { mutable: false, to: str_ty });
        let key = match self.comptime_key(name, Some(str_ref)) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let _typed = match self.comptime_typed(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if self.depends(key) {
            return self.fail(name, SemaErrorKind::GenericFieldName);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        // The name is checked as a `&str`, whose value holds text.
        let Some(text) = self.db.statics.get(value).clone().text(self.db) else {
            let reported = self.internal(span, "a `&str` computed at compile time holds no text");
            return self.error_node(span, reported);
        };
        // A tuple's fields are named by their positions, as reflection names
        // them.
        let span_of_name = self.span(name);
        let field = match text.parse::<u32>() {
            Ok(index) => FieldName::Index { index, span: span_of_name },
            Err(_) => FieldName::Named(Ident {
                name: self.db.interner.intern(&text),
                span: span_of_name,
            }),
        };
        let (ty, derefs) = self.strip_refs(base_ty);
        let (index, field_ty, union) = match self.field_of(expr, ty, field) {
            Ok(found) => found,
            Err(reported) => return self.error_node(span, reported),
        };
        let base = self.derefs(base, derefs);
        self.field_node(expr, base, index, field_ty, union, derefs)
    }

    /// `@typeof(e)` used as a value: a type, which only code that runs at
    /// compile time can hold.
    fn typeof_value(&mut self, expr: ExprId, args: &[ExprId]) -> TExprId {
        if args.len() != 1 {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs { name: "typeof", expected: "one expression" },
            );
        }
        if !self.comptime {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        self.type_as_value(expr)
    }

    /// `@tag(x)`: the active variant of a union, or `@tagname(x)`: that of
    /// a union or a plain enum, through any number of references. The
    /// result has the type `core` declares for it.
    fn tag(&mut self, expr: ExprId, def: DefId, which: Special, args: &[ExprId]) -> TExprId {
        let (name, expected) = match which {
            Special::Tag => ("tag", "a union"),
            _ => ("tagname", "a union or a plain enum"),
        };
        let &[value] = args else {
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::SpecialArgs { name, expected: "one value" });
        };
        let node = self.expr(value, None);
        let value_ty = self.ty_of(node);
        let (ty, derefs) = self.strip_refs(value_ty);
        let (union, enumeration) = match self.kind(ty) {
            TyKind::Named { def, .. } => (
                matches!(self.db.adt(def).kind, AdtKind::Union(_)),
                self.db.def(def).kind == DefKind::Enum,
            ),
            TyKind::Record { union, .. } => (union, false),
            TyKind::Enum { .. } => (false, true),
            TyKind::Error(reported) => {
                let span = self.span(expr);
                return self.error_node(span, reported);
            }
            _ => (false, false),
        };
        let allowed = match which {
            Special::Tag => union,
            _ => union || enumeration,
        };
        if !allowed {
            let ty = self.show(ty);
            return self.fail(value, SemaErrorKind::NoTag { name, expected, ty });
        }
        let node = self.derefs(node, derefs);
        let kind = match which {
            Special::Tag => TExprKind::Tag(node),
            _ => TExprKind::TagName(node),
        };
        let ret = self.db.fn_sig(def).ret;
        self.node_at(expr, kind, ret)
    }

    /// Gives every `@typeof(e)` inside the type written as `ty` the type
    /// of `e`, for `lower_ty`. `e` is checked but never evaluated, so the
    /// body's locals may be named in it even in code computed on its own.
    pub(super) fn type_operands(&mut self, ty: ExprId) {
        crate::stack::deep(|| self.type_operands_at(ty))
    }

    /// `type_operands`, one level of the type at a time.
    fn type_operands_at(&mut self, ty: ExprId) {
        if let Some(args) = self.typeof_args(ty) {
            let ast = self.ast();
            let args = &args;
            let found = match ast.ast.list(*args)[..] {
                [operand] => {
                    self.unevaluated += 1;
                    let found = self.expr(operand, None);
                    self.unevaluated -= 1;
                    let found = self.ty_of(found);
                    self.resolved(found)
                }
                _ => {
                    self.check_args_loosely(ast.ast.list(*args));
                    let kind = SemaErrorKind::SpecialArgs { name: "typeof", expected: "one expression" };
                    let reported = self.reject(ty, kind);
                    self.error_ty(reported)
                }
            };
            self.typeofs.insert(ty, found);
            return;
        }
        let ast = self.ast();
        let mut children = Vec::new();
        for_each_child(&ast.ast, ty, |child| {
            if let Child::Expr(child) = child {
                children.push(child);
            }
        });
        for child in children {
            self.type_operands(child);
        }
    }
}
