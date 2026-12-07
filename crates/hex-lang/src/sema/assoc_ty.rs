//! Associated types written in types: `T::Output`, `S::Output` and
//! `(S as Mul(int))::Output`.
//!
//! The part before the last `::` is the type, and the trait the item comes
//! from is found one of three ways:
//!
//! - **Named:** `(S as Trait(args))::Item` reads `Item` from that trait,
//!   with those arguments. `S` must implement it.
//! - **A generic parameter:** `T::Item` reads it from the first of `T`'s
//!   bounds, or the traits they require, that declares it.
//! - **Any other type:** `S::Item` reads it from the one impl for `S` whose
//!   trait declares it. With none it is unknown; with two, such as
//!   `Mul(int)` and `Mul(S)`, it is ambiguous and must be named.
//!
//! A type whose impl is known gives the item's type at once; one that
//! still holds generic parameters keeps it as `TyKind::Assoc`, chosen
//! once the parameters are known.

use super::{
    display,
    errors::SemaErrorKind,
    impls, items,
    lower_ty::Lower,
    traits::{self, Answer},
    ty::{TraitRef, TyId, TyKind},
};
use crate::{
    resolve::{DefId, DefKind},
    syntax::ast::{Ast, ExprId, ExprKind, Ident},
};

/// The type and the trait of a qualified path's head, `(S as Trait)`, when
/// `base` is one: a cast in parentheses, which nothing else can put before
/// `::`.
pub fn qualified_head(ast: &Ast, base: ExprId) -> Option<(ExprId, ExprId)> {
    match &ast[base].kind {
        ExprKind::Paren(inner) => match ast[*inner].kind {
            ExprKind::Cast { expr, ty } => Some((expr, ty)),
            _ => None,
        },
        _ => None,
    }
}

impl Lower<'_> {
    /// The associated type `name` of the type `base`, written as `expr`.
    pub(super) fn assoc_path(&mut self, expr: ExprId, base: ExprId, name: Ident) -> TyId {
        let parsed = self.ast();
        if let Some((of, trait_expr)) = qualified_head(&parsed.ast, base) {
            let of = self.ty(of);
            let Some(bound) = self.trait_ref(trait_expr) else { return TyId::ERROR };
            if of == TyId::ERROR {
                return of;
            }
            return match self.declared(bound.def, name) {
                Some(item) => self.assoc_through(expr, of, bound, item),
                None => self.unknown(expr, trait_expr, name),
            };
        }
        let of = self.ty(base);
        if of == TyId::ERROR {
            return of;
        }
        if let TyKind::Param(param) = self.db.types.kind(of) {
            let bounds = match &self.earlier {
                Some(earlier) if param.owner == self.owner => {
                    earlier.get(param.index as usize).copied().unwrap_or_default()
                }
                _ => items::param_bounds(self.db, param),
            };
            return match items::find_assoc(self.db, bounds, of, name.name) {
                Some((item, args)) => self.intern(TyKind::Assoc { of, args, item }),
                None => self.unknown(expr, base, name),
            };
        }
        let found = self.impls_declaring(of, name);
        match found.as_slice() {
            [] => self.unknown(expr, base, name),
            [(bound, item)] => self.assoc_through(expr, of, *bound, *item),
            _ => {
                let (name, on) = (self.db.name(name.name).to_string(), self.text(base));
                self.fail(expr, SemaErrorKind::AmbiguousAssoc { name, on })
            }
        }
    }

    /// The associated type `item` of `bound`'s trait for `of`, which must
    /// implement it.
    fn assoc_through(&mut self, expr: ExprId, of: TyId, bound: TraitRef, item: DefId) -> TyId {
        if traits::solve(self.db, bound.def, bound.args, of) == Answer::No {
            let (ty, bound) = (display::show(self.db, of), display::show_trait(self.db, bound));
            return self.fail(expr, SemaErrorKind::Unsatisfied { ty, bound });
        }
        match traits::assoc_of(self.db, of, bound.args, item) {
            Some(ty) => ty,
            // Not chosen yet: `of` still holds generic parameters.
            None => self.intern(TyKind::Assoc { of, args: bound.args, item }),
        }
    }

    /// The associated type `name` declared by the trait `trait_def`.
    fn declared(&mut self, trait_def: DefId, name: Ident) -> Option<DefId> {
        items::child_named(self.db, trait_def, name.name, DefKind::Const)
            .filter(|&item| items::is_assoc_type(self.db, item))
    }

    /// Each impl for `of` whose trait declares the associated type `name`,
    /// as the trait with the impl's arguments for `of`, and the item.
    fn impls_declaring(&mut self, of: TyId, name: Ident) -> Vec<(TraitRef, DefId)> {
        let Some(head) = impls::head_of(&self.db.types, of) else { return Vec::new() };
        let table = self.db.impl_table();
        let mut found = Vec::new();
        for &impl_def in table.trait_impls_of(head) {
            let Some(trait_ref) = self.db.impl_header(impl_def).trait_ref else { continue };
            let Some(item) = self.declared(trait_ref.def, name) else { continue };
            let Some(subst) = impls::match_head(self.db, impl_def, of) else { continue };
            let bound = subst.trait_ref(self.db, trait_ref);
            found.push((bound, item));
        }
        found
    }

    /// Reports that `on` has no associated type `name`.
    fn unknown(&mut self, expr: ExprId, on: ExprId, name: Ident) -> TyId {
        let (name, on) = (self.db.name(name.name).to_string(), self.text(on));
        self.fail(expr, SemaErrorKind::UnknownAssoc { name, on })
    }
}
