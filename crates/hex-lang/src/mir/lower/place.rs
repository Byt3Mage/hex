//! Places: locals, constants, fields, elements and dereferences,
//! and the reads that are not places: union fields, `?.` and `!`.
//!
//! Field access and indexing look through any references in front of the
//! base, as the checker recorded. Indexing checks the index against the
//! length first and traps with `out_of_bounds`; the index is compared as
//! unsigned, so a negative index fails the same check.

use super::Lowerer;
use crate::{
    mir::{
        instance::{self, Instance, InstanceId, Item},
        operand::Operand,
        place::{Place, Proj},
        stmt::{BinOp, Rvalue},
        tables::traps::Trap,
    },
    resolve::{DefId, DefKind},
    sema::{
        coerce::Coercion,
        tables::casts::Cast,
        ty::{Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// The place `expr` names, or a temporary holding its value when it
    /// names none. The value is the expression's own, before coercion.
    pub(super) fn place(&mut self, expr: ExprId) -> Place {
        let parsed = self.parsed.clone();
        if !self.is_place(expr) {
            let ty = self.ty(expr);
            let temp = self.b.temp(ty);
            self.value_into(&temp, expr);
            return temp;
        }
        match &parsed.ast[expr].kind {
            ExprKind::Name(_) | ExprKind::Path { .. } => self.name_place(expr),
            ExprKind::Paren(inner) => self.place(*inner),
            ExprKind::Field { base, .. } => {
                let access = self.t().fields[&expr];
                let base = self.place(*base);
                derefs(base, access.derefs).project(Proj::Field(access.index))
            }
            ExprKind::Index { base, index } => self.element(*base, *index),
            ExprKind::Unary { op: UnOp::Deref, operand } => self.place(*operand).project(Proj::Deref),
            ExprKind::Builtin { args, .. } => self.field_builtin_place(expr, args[0]),
            _ => unreachable!("`is_place` names every place expression"),
        }
    }

    /// `base[index]` for an integer index, after the bounds check.
    fn element(&mut self, base: ExprId, index: ExprId) -> Place {
        let base_ty = self.ty(base);
        let (_, refs) = self.strip_refs(base_ty);
        let base = derefs(self.place(base), refs);
        let index = self.operand(index);
        self.check_index(&base, index.clone(), false);
        let at = self.b.index_local(self.db, index);
        base.project(Proj::Index(at))
    }

    /// Traps unless `index` is below the length of `base`, or at most the
    /// length when `inclusive`, comparing as unsigned.
    pub(super) fn check_index(&mut self, base: &Place, index: Operand, inclusive: bool) {
        let int = self.prim(Prim::I64);
        let len = Operand::Copy(self.b.temp_of(int, Rvalue::Len(base.clone())));
        self.check_below(index, len, inclusive);
    }

    /// Traps unless `value < limit`, or `value <= limit` when `inclusive`,
    /// both `int`s compared as unsigned.
    pub(super) fn check_below(&mut self, value: Operand, limit: Operand, inclusive: bool) {
        let (uint, bool_ty) = (self.prim(Prim::U64), self.prim(Prim::Bool));
        let value = Operand::Copy(self.b.temp_of(uint, Rvalue::Cast(Cast::IntToInt, value, uint)));
        let limit = Operand::Copy(self.b.temp_of(uint, Rvalue::Cast(Cast::IntToInt, limit, uint)));
        let op = if inclusive { BinOp::Le } else { BinOp::Lt };
        let fits = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, value, limit)));
        self.b.check(fits, true, Trap::OutOfBounds);
    }

    /// `ty` with every reference in front looked through, and how many.
    pub(super) fn strip_refs(&mut self, ty: TyId) -> (TyId, u32) {
        let mut ty = ty;
        let mut count = 0;
        while let TyKind::Ref { to, .. } = *self.db.types.kind(ty) {
            ty = to;
            count += 1;
        }
        (ty, count)
    }

    /// A union field read `u.a`: the payload as an optional when `a` is the
    /// active variant, `null` otherwise.
    pub(super) fn union_field_into(&mut self, dest: &Place, expr: ExprId, base: ExprId) {
        let access = self.t().fields[&expr];
        let union = derefs(self.matched_place(base), access.derefs);
        self.payload_into(dest, union, access.index);
    }

    /// Writes the payload of variant `index` of the union at `union` to
    /// `dest` as an optional, or `null` when another variant is active.
    pub(super) fn payload_into(&mut self, dest: &Place, union: Place, index: u32) {
        let (u32_ty, bool_ty) = (self.prim(Prim::U32), self.prim(Prim::Bool));
        let optional = self.place_ty(dest);
        let TyKind::Optional(payload_ty) = *self.db.types.kind(optional) else {
            unreachable!("a union field reads as an optional")
        };
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(union.clone())));
        let wanted = crate::mir::builder::Builder::scalar(self.db, Prim::U32, u64::from(index));
        let is_it = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)));
        let join = self.b.body.add_block();
        let (_, other) = self.b.branch(is_it);
        let payload = self.read(union.project(Proj::Payload(index)), payload_ty);
        self.b
            .assign(dest.clone(), Rvalue::Coerce(Coercion::WrapOptional, payload, optional));
        self.b.goto(join);
        self.b.switch_to(other);
        self.b.assign(dest.clone(), Rvalue::Null(optional));
        self.b.goto(join);
    }

    /// `base?.name`: the field of the optional's value, as an optional, or
    /// `null`. A union field is already an optional and is not wrapped
    /// again.
    pub(super) fn opt_field_into(&mut self, dest: &Place, expr: ExprId, base: ExprId) {
        let access = self.t().fields[&expr];
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(base);
        let result_ty = self.place_ty(dest);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional.clone())));
        let join = self.b.body.add_block();
        let (_, absent) = self.b.branch(present);
        let inner = derefs(optional.project(Proj::Present), access.derefs);
        match access.union {
            true => self.payload_into(dest, inner, access.index),
            false => {
                let field = inner.project(Proj::Field(access.index));
                let field_ty = self.place_ty(&field);
                let value = self.read(field, field_ty);
                self.b
                    .assign(dest.clone(), Rvalue::Coerce(Coercion::WrapOptional, value, result_ty));
            }
        }
        self.b.goto(join);
        self.b.switch_to(absent);
        self.b.assign(dest.clone(), Rvalue::Null(result_ty));
        self.b.goto(join);
    }

    /// `base!`: the optional's value, or a `null_unwrap` trap.
    pub(super) fn unwrap_into(&mut self, dest: &Place, base: ExprId) {
        let bool_ty = self.prim(Prim::Bool);
        let optional = self.matched_place(base);
        let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(optional.clone())));
        self.b.check(present, true, Trap::NullUnwrap);
        let inner = optional.project(Proj::Present);
        let ty = self.place_ty(&inner);
        let value = self.read(inner, ty);
        self.b.assign(dest.clone(), Rvalue::Use(value));
    }

    /// The instance of the constant `def` used by name from this body. A
    /// constant without generic parameters has no arguments; an associated
    /// constant used inside its own impl or trait takes that impl's
    /// arguments from this instance.
    pub(super) fn const_instance(&mut self, def: DefId) -> InstanceId {
        let parent = instance::generic_parent(self.db, def);
        let args = match parent {
            None => Box::new([]) as Box<[_]>,
            Some(parent) => {
                assert_eq!(
                    Some(parent),
                    instance::generic_parent(self.db, self.owner),
                    "an associated constant is named only inside its own impl or trait"
                );
                let mut count = self.db.generics(parent).params.len();
                if self.db.def(parent).kind == DefKind::Trait {
                    count += 1;
                }
                let current = self.db.instances.get(self.b.body.instance).args.clone();
                current[..count].into()
            }
        };
        self.db.instances.intern(Instance { item: Item::Def(def), args })
    }
}

/// `place` with `count` dereferences added.
pub(super) fn derefs(place: Place, count: u32) -> Place {
    (0..count).fold(place, |place, _| place.project(Proj::Deref))
}
