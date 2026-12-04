//! The builtins the checker types itself (see `tables::builtins`):
//! `@field`, `@typeof`, `@tag` and `@tagname`.

use super::Checker;
use crate::{
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        tables::builtins::Special,
        thir::{FieldAccess, SpecialUse},
        ty::{Prim, TyId, TyKind},
    },
    syntax::{
        ast::*,
        visit::{Child, for_each_child},
    },
};

impl Checker<'_> {
    /// `@name(args)` for the special builtin `which`, declared in `core`
    /// as `def`.
    pub(super) fn special(&mut self, expr: ExprId, def: DefId, which: Special, args: &[ExprId]) -> TyId {
        match which {
            Special::Field => self.field_builtin(expr, args),
            Special::TypeOf => self.typeof_value(expr, args),
            Special::Tag | Special::TagName => self.tag(expr, def, which, args),
        }
    }

    /// `@field(x, name)`: the field of `x` named by `name`, a `&str`
    /// computed at compile time, read as `x.name` reads it.
    fn field_builtin(&mut self, expr: ExprId, args: &[ExprId]) -> TyId {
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
        let base_ty = self.expr(base, None);
        let str_ty = self.prim(Prim::Str);
        let str_ref = self.intern(TyKind::Ref { mutable: false, to: str_ty });
        let Some(key) = self.comptime_key(name, Some(str_ref)) else { return TyId::ERROR };
        let Some(typed) = self.comptime_typed(key) else { return TyId::ERROR };
        if self.depends(&typed) {
            return self.fail(name, SemaErrorKind::GenericFieldName);
        }
        let Some(value) = self.compute(key) else { return TyId::ERROR };
        let text = self
            .db
            .statics
            .get(value)
            .clone()
            .text(self.db)
            .expect("a `&str` value holds text");
        let ident = Ident {
            name: self.db.interner.intern(&text),
            span: self.span(name),
        };
        let (ty, derefs) = self.strip_refs(base_ty);
        let Some((index, field_ty, union)) = self.field_of(expr, ty, FieldName::Named(ident)) else {
            return TyId::ERROR;
        };
        self.t().fields.insert(expr, FieldAccess { index, derefs, union });
        self.t()
            .specials
            .insert(expr, SpecialUse { which: Special::Field, derefs });
        match union {
            true => {
                self.check_payload_read(expr, field_ty, derefs);
                self.intern(TyKind::Optional(field_ty))
            }
            false => field_ty,
        }
    }

    /// `@typeof(e)` used as a value: a type, which only code that runs at
    /// compile time can hold.
    fn typeof_value(&mut self, expr: ExprId, args: &[ExprId]) -> TyId {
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
    fn tag(&mut self, expr: ExprId, def: DefId, which: Special, args: &[ExprId]) -> TyId {
        let (name, expected) = match which {
            Special::Tag => ("tag", "a union"),
            _ => ("tagname", "a union or a plain enum"),
        };
        let &[value] = args else {
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::SpecialArgs { name, expected: "one value" });
        };
        let value_ty = self.expr(value, None);
        let (ty, derefs) = self.strip_refs(value_ty);
        let (union, enumeration) = match self.kind(ty) {
            TyKind::Named { def, .. } => (
                matches!(self.db.adt(def).kind, AdtKind::Union(_)),
                self.db.def(def).kind == DefKind::Enum,
            ),
            TyKind::Record { union, .. } => (union, false),
            TyKind::Enum { .. } => (false, true),
            TyKind::Error => return TyId::ERROR,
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
        self.t().specials.insert(expr, SpecialUse { which, derefs });
        self.db.fn_sig(def).ret
    }

    /// Gives every `@typeof(e)` inside the type written as `ty` the type
    /// of `e`, for `lower_ty`. `e` is checked but never evaluated, so the
    /// body's locals may be named in it even in code computed on its own.
    pub(super) fn type_operands(&mut self, ty: ExprId) {
        if self.is_typeof(ty) {
            let ast = self.ast();
            let ExprKind::Builtin { args, .. } = &ast.ast[ty].kind else {
                unreachable!("checked by `is_typeof`")
            };
            let found = match args[..] {
                [operand] => {
                    self.unevaluated += 1;
                    let found = self.expr(operand, None);
                    self.unevaluated -= 1;
                    self.resolved(found)
                }
                _ => {
                    self.check_args_loosely(args);
                    self.fail(
                        ty,
                        SemaErrorKind::SpecialArgs { name: "typeof", expected: "one expression" },
                    )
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
