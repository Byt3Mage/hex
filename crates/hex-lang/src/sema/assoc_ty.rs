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
//! - **Any other type:** `S::Item` reads it from the inherent impls for
//!   `S` first, as `W(int)::Elem` reads `impl<T> W(T)`'s, as an expression
//!   `S::Item` would, and otherwise from the one impl for `S` whose trait
//!   declares it. With none it is unknown; with two, such as `Mul(int)`
//!   and `Mul(S)`, it is ambiguous and must be named.
//!
//! A type whose impl is known gives the item's type at once; one that
//! still holds generic parameters keeps it as `TyKind::Assoc`, chosen
//! once the parameters are known.

use super::{
    display,
    errors::SemaErrorKind,
    impls, items,
    lower_ty::Lower,
    poly::Poly,
    traits::{self, Answer},
    ty::{Arg, GenericId, TraitRef, TyId, TyKind},
};
use crate::{
    resolve::{DefId, DefKind, Res},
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
    /// Whether `expr` is written as an associated type of a type
    /// parameter or of a trait's `Self`, at any depth, as `I::Item` or
    /// `I::IntoIter::Item`. Each name is looked up among the associated
    /// types of the bounds of what comes before it, and only a part
    /// already found to be one is lowered, so nothing is reported for an
    /// expression that is a value, as the `T::N` of `where T::N == 3`.
    pub(super) fn names_param_assoc(&mut self, expr: ExprId) -> bool {
        crate::stack::deep(|| {
            let parsed = self.ast();
            let (base, name) = match parsed.ast[expr].kind {
                ExprKind::Paren(inner) => return self.names_param_assoc(inner),
                // A path name resolution followed is a module path.
                ExprKind::Path { base, name } if !self.res.names.contains_key(&expr) => (base, name),
                _ => return false,
            };
            let (of, bounds) = match self.res.names.get(&base).copied() {
                Some(Res::Generic { owner, index }) => {
                    let param = GenericId { owner, index };
                    if !items::param_is_type(self.db, param) {
                        return false;
                    }
                    let of = self.intern(TyKind::Param(param));
                    let bounds = match &self.earlier {
                        Some(earlier) if owner == self.owner => {
                            earlier.get(index as usize).copied().unwrap_or_default()
                        }
                        _ => items::param_bounds(self.db, param),
                    };
                    (of, bounds)
                }
                // A trait's `Self` names the trait's own associated types.
                Some(Res::SelfType(owner)) => {
                    return self.db.def(owner).kind == DefKind::Trait
                        && items::child_named(self.db, owner, name.name, DefKind::Const)
                            .is_some_and(|item| items::is_assoc_type(self.db, item));
                }
                None if self.names_param_assoc(base) => {
                    let of = self.ty(base);
                    match self.db.types.kind(of) {
                        TyKind::Assoc { of: inner, args, item } => {
                            (of, items::assoc_bounds(self.db, item, inner, args))
                        }
                        _ => return false,
                    }
                }
                _ => return false,
            };
            items::find_assoc(self.db, bounds, of, name.name).is_some()
        })
    }

    /// The associated type `name` of the type `base`, written as `expr`.
    pub(super) fn assoc_path(&mut self, expr: ExprId, base: ExprId, name: Ident) -> TyId {
        let parsed = self.ast();
        if let Some((of, trait_expr)) = qualified_head(&parsed.ast, base) {
            let of = self.ty(of);
            let bound = match self.trait_ref(trait_expr) {
                Ok(bound) => bound,
                Err(reported) => return self.db.types.error(reported),
            };
            if self.db.types.is_error(of) {
                return of;
            }
            return match self.declared(bound.def, name) {
                Some(item) => self.assoc_through(expr, of, bound, item),
                None => self.unknown(expr, trait_expr, name),
            };
        }
        let of = self.ty(base);
        if self.db.types.is_error(of) {
            return of;
        }
        if let TyKind::Param(param) = self.db.types.kind(of) {
            // A trait's own `where` names `Self`'s associated types while the
            // trait's parameters are still being lowered: `Self` is bounded
            // by the trait applied to its own parameters.
            if (param.index == GenericId::SELF) && (param.owner == self.owner) && self.earlier.is_some() {
                let count = self.earlier.as_ref().map_or(0, Vec::len);
                let args: Vec<Arg> = (0..count as u32)
                    .map(|index| {
                        let param = GenericId { owner: self.owner, index };
                        match items::param_is_type(self.db, param) {
                            true => Arg::Ty(self.intern(TyKind::Param(param))),
                            false => Arg::Value(self.db.types.intern_poly(Poly::param(param))),
                        }
                    })
                    .collect();
                let args = self.db.types.intern_list(&args);
                return match items::child_named(self.db, self.owner, name.name, DefKind::Const) {
                    Some(item) if items::is_assoc_type(self.db, item) => self.intern(TyKind::Assoc { of, args, item }),
                    _ => self.unknown(expr, base, name),
                };
            }
            let bounds = match &self.earlier {
                Some(earlier) if param.owner == self.owner => {
                    earlier.get(param.index as usize).copied().unwrap_or_default()
                }
                _ => items::param_bounds(self.db, param),
            };
            return match items::find_assoc(self.db, bounds, of, name.name) {
                // While the parameters themselves are lowered, no fact
                // applies yet.
                Some((item, args)) if self.earlier.is_none() => match items::fact(self.db, of, args, item) {
                    Some(to) => to,
                    None => self.intern(TyKind::Assoc { of, args, item }),
                },
                Some((item, args)) => self.intern(TyKind::Assoc { of, args, item }),
                None => self.unknown(expr, base, name),
            };
        }
        match self.inherent(of, name).as_slice() {
            [] => {}
            [item] => return self.inherent_value(expr, base, of, *item, name),
            _ => {
                let (name, on) = (self.db.name(name.name).to_string(), self.text(base));
                return self.fail(expr, SemaErrorKind::AmbiguousAssoc { name, on });
            }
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

    /// The associated types named `name` of the inherent impls for `of`'s
    /// head that are visible here: the constants of type `type` an
    /// expression `S::name` would find there.
    fn inherent(&mut self, of: TyId, name: Ident) -> Vec<DefId> {
        let Some(head) = impls::head_of(&mut self.db.types, of) else { return Vec::new() };
        let table = self.db.impl_table();
        let here = self.db.def(self.owner).module;
        let mut found = Vec::new();
        for &impl_def in table.inherent(head) {
            let Some(item) = items::child_named(self.db, impl_def, name.name, DefKind::Const) else { continue };
            let data = self.db.def(item).clone();
            if items::is_assoc_type(self.db, item) && crate::resolve::visible(self.db, data.vis, data.module, here) {
                found.push(item);
            }
        }
        found
    }

    /// The inherent associated type `item` for `of`: its value with the
    /// impl's arguments for `of` put in. `of` must be a type the impl is
    /// for.
    fn inherent_value(&mut self, expr: ExprId, base: ExprId, of: TyId, item: DefId, name: Ident) -> TyId {
        let impl_def = self.db.container(item);
        let Some(subst) = impls::match_head(self.db, impl_def, of) else {
            return self.unknown(expr, base, name);
        };
        let value = items::assoc_value(self.db, item);
        subst.ty(self.db, value)
    }

    /// The associated type `name` declared by the trait `trait_def`.
    fn declared(&mut self, trait_def: DefId, name: Ident) -> Option<DefId> {
        items::child_named(self.db, trait_def, name.name, DefKind::Const)
            .filter(|&item| items::is_assoc_type(self.db, item))
    }

    /// Each impl for `of` whose trait declares the associated type `name`,
    /// as the trait with the impl's arguments for `of`, and the item.
    fn impls_declaring(&mut self, of: TyId, name: Ident) -> Vec<(TraitRef, DefId)> {
        let Some(head) = impls::head_of(&mut self.db.types, of) else { return Vec::new() };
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
