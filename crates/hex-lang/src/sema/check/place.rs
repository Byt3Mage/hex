//! Places: the nodes that name a location, which can be assigned to and
//! borrowed with `&mut`. A place is mutable when it is a `var` local, or is
//! reached from one, or is reached through a `&mut` reference or a raw
//! pointer. Reaching it through a `&` reference makes it immutable,
//! whatever is behind. Every reference looked through is a `Deref` node,
//! so the innermost `Deref` on the way to a place decides.
//!
//! A union field is never a place. Reading it gives a fresh optional, so
//! assigning to it or borrowing it would act on that copy and leave the
//! union unchanged. Both are errors: a union changes by assigning a whole
//! variant, and there are no references into union payloads.

use super::Checker;
use crate::{
    sema::{
        coerce::{Coercion, Pointee},
        errors::SemaErrorKind,
        impls,
        thir::{Callee, TExprId, TExprKind},
        traits::{self, Answer},
        ty::{Arg, List, TraitRef, TyId, TyKind},
    },
    syntax::ast::ExprId,
};

/// A place reached through a trait's method on a shared borrow: `a[i]`
/// written as `*Index::index(&a, i)`, or `a`'s target written as
/// `*Deref::deref(&a)`. These are the nodes to change when the place must
/// be mutable, and what they were made for.
#[derive(Clone, Copy, Debug)]
pub(super) struct TraitSite {
    /// The call of `index` or `deref`.
    call: TExprId,
    /// The borrow of `a` passed to it.
    borrow: TExprId,
    /// `a`, the place indexed or dereferenced.
    base: TExprId,
    /// The type of `a`.
    ty: TyId,
    /// The trait's arguments: the index's type, or none.
    trait_args: List<Arg>,
    /// The trait and method that write the place: `IndexMut::index_mut`
    /// or `DerefMut::deref_mut`.
    mutable: crate::lang::TraitWithMethod,
}

/// Whether a node names a location, and whether it may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Place {
    Mutable,
    /// A `let` local, or a part of one.
    Immutable,
    /// Reached through a shared `&` reference.
    Shared,
    /// A local a closure captures, inside the closure's body.
    Captured,
    /// A constant, or a part of one: immutable static data.
    Static,
    /// A value with no location of its own, such as `f()` or `1 + 2`.
    Temporary,
    /// A read of a union field, such as `u.a`. A value like a temporary,
    /// but one that looks like a place, so it cannot be borrowed either.
    Payload,
}

impl Checker<'_> {
    /// What kind of place `node` is.
    pub(super) fn place(&mut self, node: TExprId) -> Place {
        crate::stack::deep(|| {
            match self.out[node].kind {
                TExprKind::Local(local) if self.captured.contains(&local) => Place::Captured,
                TExprKind::Local(local) => match self.out[local].mutable {
                    true => Place::Mutable,
                    false => Place::Immutable,
                },
                // A part of a temporary or of a payload is still a value to read.
                TExprKind::Field { base, .. } | TExprKind::Index { base, .. } => match self.place(base) {
                    Place::Temporary | Place::Payload => Place::Immutable,
                    place => place,
                },
                TExprKind::Deref(operand) => {
                    let ty = self.out[operand].ty;
                    match self.kind(ty) {
                        TyKind::Ref { mutable: true, .. } | TyKind::Raw(_) => Place::Mutable,
                        TyKind::Ref { mutable: false, .. } => Place::Shared,
                        _ => Place::Temporary,
                    }
                }
                TExprKind::UnionField { .. } => Place::Payload,
                TExprKind::Const(_) | TExprKind::AssocConst(_) | TExprKind::Static(_) => Place::Static,
                // Checked again for each instance, where what it is decides.
                TExprKind::Deferred(_) => Place::Mutable,
                _ => Place::Temporary,
            }
        })
    }

    /// Requires `node` to be a mutable place, as the target of an
    /// assignment or a `&mut` borrow. `what` names the action for the
    /// message, such as "assign to".
    pub(super) fn require_mutable(&mut self, node: TExprId, what: &'static str) {
        self.make_mutable(node);
        let kind = match self.place(node) {
            Place::Mutable => return,
            Place::Temporary => SemaErrorKind::NotAPlace,
            place => match self.not_writable(place, what) {
                Some(kind) => kind,
                // Writable after all.
                None => return,
            },
        };
        let span = self.out[node].span;
        let _ = self.error(span, kind);
    }

    /// Why `place` cannot be written, for the action `what`, such as
    /// "assign to" or "borrow `&mut`": a `let`, a target behind `&`, or a
    /// union field. `None` for a place that can be written, and for a
    /// temporary, whose error depends on the action.
    pub(super) fn not_writable(&self, place: Place, what: &'static str) -> Option<SemaErrorKind> {
        match place {
            Place::Immutable => Some(SemaErrorKind::Immutable { what }),
            Place::Shared => Some(SemaErrorKind::ThroughShared { what }),
            Place::Captured => Some(SemaErrorKind::CapturedImmutable { what }),
            Place::Static => Some(SemaErrorKind::StaticImmutable { what }),
            Place::Payload => Some(SemaErrorKind::PayloadNotAPlace),
            Place::Mutable | Place::Temporary => None,
        }
    }
}

// -------------------------------------------------------------------------
// Indexing through `Index`, and places through `Deref`

/// The most `Deref` targets indexing, `for` and a method call look through,
/// so a type whose target leads back to itself ends.
pub(super) const MAX_DEREFS: u32 = 16;

impl Checker<'_> {
    /// `base[index]` on a type `ty` that is not an array or a slice, and
    /// has `Index` impls: the place `*Index::index(&base, index)`, whose type is the
    /// impl's `Output`. `base` is already checked and has type `ty`. A use
    /// that needs the place mutable turns it into `index_mut`
    /// (`make_mutable`).
    pub(super) fn index_trait(&mut self, expr: ExprId, base: TExprId, ty: TyId, index: ExprId) -> TExprId {
        let index_lang = self.db.lang.index;
        let index_trait = index_lang.def;
        // A type with no impl of `Index` at all, such as `int`, cannot be
        // indexed, whatever the index is.
        if !self.has_index(ty) {
            let index_node = self.expr(index, None);
            let (ty, index) = (self.show(ty), self.ty_of(index_node));
            let index = self.show(index);
            return self.fail(expr, SemaErrorKind::NotIndexable { ty, index });
        }
        // A type indexed one way gives the index its expected type, so
        // `grid[.{ x: 1, y: 2 }]` needs no annotation.
        let unknown = self.fresh();
        let asked = self.db.types.intern_list(&[Arg::Ty(unknown)]);
        let hint = match traits::solve(self.db, index_trait, asked, ty) {
            Answer::Yes(found) => match self.db.types.list(found.trait_args) {
                &[Arg::Ty(index_ty)] => Some(index_ty),
                _ => None,
            },
            Answer::No => {
                let index_node = self.expr(index, None);
                let (ty, index) = (self.show(ty), self.ty_of(index_node));
                let index = self.show(index);
                return self.fail(expr, SemaErrorKind::NotIndexable { ty, index });
            }
            Answer::Unknown => None,
        };
        let index_node = match hint {
            Some(hint) => self.check_expr(index, hint),
            None => self.expr(index, None),
        };
        let index_ty = self.ty_of(index_node);
        let trait_args = self.db.types.intern_list(&[Arg::Ty(index_ty)]);
        let output = self.fresh();
        let assoc = self.db.types.intern_list(&[(index_lang.output, output)]);
        let span = self.span(expr);
        self.require(TraitRef { def: index_trait, args: trait_args, assoc }, ty, span);
        let borrowed = self.intern(TyKind::Ref { mutable: false, to: ty });
        let borrow = self.node(TExprKind::Borrow { place: base, mutable: false }, borrowed, span);
        let method = index_lang.method;
        let callee = Callee::Trait { method, self_ty: ty, trait_args, args: List::EMPTY };
        let args = self.list(&[borrow, index_node]);
        let reference = self.intern(TyKind::Ref { mutable: false, to: output });
        let call = self.node(TExprKind::Call { callee, args }, reference, span);
        let place = self.node_at(expr, TExprKind::Deref(call), output);
        let site = TraitSite {
            call,
            borrow,
            base,
            ty,
            trait_args,
            mutable: self.db.lang.index_mut,
        };
        self.trait_sites.insert(place, site);
        place
    }

    /// Whether `ty` may implement `Index` for some index: it has impls of
    /// it, or is a type whose impls only its bounds or its value tell.
    pub(super) fn has_index(&mut self, ty: TyId) -> bool {
        let index_trait = self.db.lang.index.def;
        let open = matches!(
            self.kind(ty),
            TyKind::Param(_) | TyKind::Any(_) | TyKind::Assoc { .. } | TyKind::Call { .. }
        );
        open || impls::head_of(&mut self.db.types, ty)
            .is_some_and(|head| !self.db.impl_table().trait_impls(index_trait, head).is_empty())
    }

    /// `ty::Target` when `ty` implements `Deref`, and `DerefMut` too when
    /// `mutable`.
    pub(super) fn deref_target(&mut self, ty: TyId, mutable: bool) -> Option<TyId> {
        crate::sema::coerce::deref_target(self.db, &mut self.infer, ty, mutable)
    }

    /// The place `base`'s type stands for: `*Deref::deref(&base)`, of type
    /// `target`, `ty::Target`. `base` is already checked and has type `ty`.
    /// A use that needs the place mutable turns it into `deref_mut`
    /// (`make_mutable`).
    pub(super) fn deref_place(&mut self, base: TExprId, ty: TyId, target: TyId) -> TExprId {
        let span = self.out[base].span;
        let borrowed = self.intern(TyKind::Ref { mutable: false, to: ty });
        let borrow = self.node(TExprKind::Borrow { place: base, mutable: false }, borrowed, span);
        let method = self.db.lang.deref.method;
        let callee = Callee::Trait {
            method,
            self_ty: ty,
            trait_args: List::EMPTY,
            args: List::EMPTY,
        };
        let args = self.list(&[borrow]);
        let reference = self.intern(TyKind::Ref { mutable: false, to: target });
        let call = self.node(TExprKind::Call { callee, args }, reference, span);
        let place = self.node(TExprKind::Deref(call), target, span);
        let site = TraitSite {
            call,
            borrow,
            base,
            ty,
            trait_args: List::EMPTY,
            mutable: self.db.lang.deref_mut,
        };
        self.trait_sites.insert(place, site);
        place
    }

    /// `reference`, a `&T` or `&mut T`, as a reference to `T::Target`, as
    /// mutable as `mutable` says: `Deref::deref(reference)` or
    /// `DerefMut::deref_mut(reference)`. `T` implements the trait, and
    /// `reference` is `&mut` when `mutable`.
    pub(super) fn deref_call(&mut self, reference: TExprId, mutable: bool, target: TyId) -> TExprId {
        let span = self.out[reference].span;
        let TyKind::Ref { mutable: unique, to: ty } = self.kind(self.out[reference].ty) else {
            let reported = self.internal(span, "a `deref` is passed something other than a reference");
            return self.error_node(span, reported);
        };
        let method = match mutable {
            true => self.db.lang.deref_mut.method,
            false => self.db.lang.deref.method,
        };
        // A `&mut T` passed to `deref` is first made shared.
        let reference = match (unique, mutable) {
            (true, false) => {
                let shared = self.intern(TyKind::Ref { mutable: false, to: ty });
                let coercion = Coercion::Ref { to_shared: true, pointee: Pointee::Same };
                self.node(TExprKind::Coerce { value: reference, coercion }, shared, span)
            }
            _ => reference,
        };
        let callee = Callee::Trait {
            method,
            self_ty: ty,
            trait_args: List::EMPTY,
            args: List::EMPTY,
        };
        let args = self.list(&[reference]);
        let result = self.intern(TyKind::Ref { mutable, to: target });
        self.node(TExprKind::Call { callee, args }, result, span)
    }

    /// Makes the place `node` mutable where it can be: every `a[i]` on the
    /// way to it that calls `Index::index` calls `IndexMut::index_mut`
    /// instead, and every place through `Deref::deref` calls
    /// `DerefMut::deref_mut`, borrowing `a` mutably, which `a` must allow.
    /// Called by every use that writes a place or borrows it `&mut`, before
    /// `place` decides whether it may.
    pub(super) fn make_mutable(&mut self, node: TExprId) {
        crate::stack::deep(|| match self.out[node].kind {
            TExprKind::Field { base, .. } | TExprKind::Index { base, .. } => self.make_mutable(base),
            TExprKind::Deref(_) => {
                let Some(site) = self.trait_sites.remove(&node) else { return };
                let span = self.out[node].span;
                let trait_def = site.mutable.def;
                self.require(
                    TraitRef {
                        def: trait_def,
                        args: site.trait_args,
                        assoc: List::EMPTY,
                    },
                    site.ty,
                    span,
                );
                self.require_mutable(site.base, "borrow `&mut`");
                let borrowed = self.intern(TyKind::Ref { mutable: true, to: site.ty });
                self.out[site.borrow].kind = TExprKind::Borrow { place: site.base, mutable: true };
                self.out[site.borrow].ty = borrowed;
                let method = site.mutable.method;
                let TExprKind::Call { args, .. } = self.out[site.call].kind else {
                    let _ = self.internal(span, "a place written through a trait is not a call");
                    return;
                };
                let callee = Callee::Trait {
                    method,
                    self_ty: site.ty,
                    trait_args: site.trait_args,
                    args: List::EMPTY,
                };
                self.out[site.call].kind = TExprKind::Call { callee, args };
                let output = self.out[node].ty;
                self.out[site.call].ty = self.intern(TyKind::Ref { mutable: true, to: output });
            }
            _ => {}
        })
    }
}
