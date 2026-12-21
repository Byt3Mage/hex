//! `@decls(x)` and `@decl(x, d)` (spec 7.8.10–7.8.13).
//!
//! Both take `x` as a value computed at compile time: a module, a named
//! type, or a constraint with exactly one trait (`reflect::Source`). One
//! that depends on generic parameters is checked again for each instance,
//! once `x`, and `d`, are known.
//!
//! `@decls(x)` gives the declarations `x` lists that the module where the
//! call is written sees, as a `&[Decl]` built at compile time
//! (`reflect::decls`). `@decl(x, d)` is exactly what the path `x::name`
//! would be for the item `d` names: a `Decl` records what it was listed
//! from and its item, so it reaches that item wherever it is passed,
//! whatever the item's visibility, as a `Field` reaches its field.

use super::Checker;
use crate::{
    diagnostics::Reported,
    reflect::{self, DeclValue, Source},
    resolve::{DefId, DefKind},
    sema::{
        errors::SemaErrorKind,
        thir::{TExprId, TExprKind},
        ty::{List, Prim, TyId, TyKind},
    },
    syntax::ast::ExprId,
};

impl Checker<'_> {
    /// `@decls(x)`: the declarations of `x` this module sees.
    pub(super) fn decls_builtin(&mut self, expr: ExprId, def: DefId, args: &[ExprId]) -> TExprId {
        let ret = self.db.fn_sig(def).ret;
        let &[of] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs {
                    name: "decls",
                    expected: "a module, a named type or a constraint",
                },
            );
        };
        let span = self.span(expr);
        let from = match self.decl_source(of) {
            Ok(Some(from)) => from,
            Ok(None) => return self.deferred(expr, ret),
            Err(reported) => return self.error_node(span, reported),
        };
        let module = self.db.def(self.owner).module;
        self.node_at(expr, TExprKind::Decls { from, module }, ret)
    }

    /// `@decl(x, d)`: what the path `x::name` would be, for the item the
    /// `Decl` `d`, listed from `x`, names. Meanwhile one checked for each
    /// instance has the type expected here, which inference may still
    /// decide.
    pub(super) fn decl_builtin(&mut self, expr: ExprId, args: &[ExprId], hint: Option<TyId>) -> TExprId {
        let &[of, decl] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs {
                    name: "decl",
                    expected: "what a `Decl` was listed from, and the `Decl`",
                },
            );
        };
        let span = self.span(expr);
        let from = match self.decl_source(of) {
            Ok(Some(from)) => from,
            Ok(None) => {
                let ty = hint.unwrap_or_else(|| self.fresh());
                return self.deferred(expr, ty);
            }
            Err(reported) => return self.error_node(span, reported),
        };
        let decl_ty = reflect::decl_ty(self.db);
        let key = match self.comptime_key(decl, Some(decl_ty)) {
            Ok(key) => key,
            Err(reported) => return self.error_node(span, reported),
        };
        if let Err(reported) = self.comptime_typed(key) {
            return self.error_node(span, reported);
        }
        if self.depends(key) {
            let ty = hint.unwrap_or_else(|| self.fresh());
            return self.deferred(expr, ty);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let listed = self.db.statics.get(value).clone();
        let Some(DeclValue { name, from: listed_from, item }) = reflect::decl_value(self.db, &listed) else {
            let reported = self.internal(span, "a `Decl` computed at compile time does not hold one");
            return self.error_node(span, reported);
        };
        if listed_from != from {
            let (from, of) = (self.show_source(listed_from), self.show_source(from));
            return self.fail(decl, SemaErrorKind::DeclOfOther { name, from, of });
        }
        let named = self
            .db
            .def(item)
            .name
            .is_some_and(|symbol| self.db.name(symbol) == name);
        if !named {
            let from = self.show_source(from);
            let name = crate::sema::display::def_name(self.db, item);
            return self.fail(decl, SemaErrorKind::ChangedDecl { name, from });
        }
        self.decl_item(expr, from, item)
    }

    /// `x` as what `@decls` and `@decl` list declarations from: `None` when
    /// it depends on generic parameters, and the proof of an error when it
    /// is not a module, a named type or a constraint with one trait.
    fn decl_source(&mut self, of: ExprId) -> Result<Option<Source>, Reported> {
        let type_ty = self.intern(TyKind::Type(List::EMPTY));
        let hint = self.reads_as_type(of).then_some(type_ty);
        let key = self.comptime_key(of, hint)?;
        let typed = self.comptime_typed(key)?;
        let span = self.span(of);
        let ty = self.computed_ty(&typed, span);
        let is_module = self.kind(ty) == TyKind::Prim(Prim::Module);
        if !is_module && !self.is_type(ty) {
            let what = self.text(of);
            return Err(self.reject(of, SemaErrorKind::DeclsOf { what }));
        }
        if self.depends(key) {
            return Ok(None);
        }
        let value = self.compute(key)?;
        let word = self.db.statics.get(value).word_in(0, 0, 8);
        let from = match is_module {
            true => word.and_then(|word| self.db.def_at(word)).map(Source::Module),
            false => word
                .and_then(|word| u32::try_from(word).ok())
                .and_then(|index| self.db.types.ty_at(index))
                .map(Source::Type),
        };
        let Some(from) = from else {
            return Err(self.internal(span, "a module or a type computed at compile time names none"));
        };
        if !reflect::lists_decls(self.db, from) {
            let what = self.show_source(from);
            return Err(self.reject(of, SemaErrorKind::DeclsOf { what }));
        }
        Ok(Some(from))
    }

    /// How diagnostics write what declarations are listed from.
    fn show_source(&mut self, from: Source) -> String {
        match from {
            Source::Module(def) => {
                let mut out = String::new();
                let _ = crate::sema::display::write_path(self.db, def, &mut out);
                out
            }
            Source::Type(ty) => self.show(ty),
        }
    }

    /// The item `item`, listed from `from`, as the path `x::name` reads it:
    /// a function or a constant as a value, a type or a module as a value
    /// of compile-time code, and anything a path cannot read as a value as
    /// the error that path gives.
    fn decl_item(&mut self, expr: ExprId, from: Source, item: DefId) -> TExprId {
        let name = crate::sema::display::def_name(self.db, item);
        let self_ty = match from {
            Source::Type(ty) if matches!(self.kind(ty), TyKind::Named { .. }) => Some(ty),
            _ => None,
        };
        match self.db.def(item).kind {
            DefKind::Fn => self.item_value(expr, item, self_ty, &[]),
            DefKind::Const => match (from, self_ty) {
                (Source::Module(_), _) => self.def_value(expr, item, &[]),
                (_, Some(ty)) => self.impl_const(expr, item, ty),
                // A trait's constant is not read through the trait itself.
                (Source::Type(ty), None) => {
                    let on = self.show(ty);
                    self.fail(expr, SemaErrorKind::NoAssocItem { name, on })
                }
            },
            DefKind::Struct | DefKind::Union | DefKind::Enum => {
                let expected = self.db.generics(item).params.len();
                if expected != 0 {
                    return self.fail(expr, SemaErrorKind::WrongArgCount { name, expected, found: 0 });
                }
                if !self.comptime {
                    return self.fail(expr, SemaErrorKind::TypeAsValue { what: name });
                }
                let ty = self.intern(TyKind::Named { def: item, args: List::EMPTY });
                let type_ty = self.intern(TyKind::Type(List::EMPTY));
                self.node_at(expr, TExprKind::Type(ty), type_ty)
            }
            DefKind::Module => self.module_value(expr, item),
            DefKind::Trait | DefKind::Impl => self.fail(expr, SemaErrorKind::NotAType { what: name }),
        }
    }
}
