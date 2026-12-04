//! Patterns, in two passes over the same pattern:
//!
//! 1. `test` checks whether the value at a place matches, jumping to a
//!    given block as soon as a part does not. It binds nothing.
//! 2. `bind` then binds the pattern's names from the matched value.
//!
//! Binding only after the whole pattern matched means a failed match
//! never moved anything out of the value, so the next `match` arm still
//! sees all of it. An or-pattern binds from the alternative that matched,
//! which `bind` finds by testing the alternatives again in order.
//!
//! Patterns that look inside a value (structs, unions, variants,
//! optionals, paths) look through references in front of it first, as
//! the checker did; the bindings inside then bind as the checker recorded
//! in `binds`: by value, `&` or `&mut`.

use super::{Lowerer, construct::position_of};
use crate::{
    mir::{
        body::BlockId,
        builder::Builder,
        compare,
        operand::Operand,
        place::{Place, Proj},
        stmt::{BinOp, Rvalue, Terminator, UnOp},
        types,
    },
    resolve::PatRes,
    sema::{
        thir::{BindMode, Value},
        ty::{Field, Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// Tests the value of type `ty` at `place` against `pat`, jumping to
    /// `fail` when it does not match and continuing otherwise.
    pub(super) fn test(&mut self, pat: PatId, place: Place, ty: TyId, fail: BlockId) {
        let parsed = self.parsed.clone();
        let (place, ty) = self.look_through(pat, place, ty);
        match &parsed.ast[pat].kind {
            PatKind::Wild | PatKind::Error => {}
            PatKind::Bind { .. } => {
                if let Some(PatRes::Const(def)) = self.res.pats.get(&pat).copied() {
                    let id = self.const_instance(def);
                    let constant = Place {
                        base: crate::mir::place::Base::Const(id),
                        proj: Box::new([]),
                    };
                    self.test_equal(place, constant, ty, fail);
                }
            }
            // `null` matches an optional without a value.
            PatKind::Lit(value) if matches!(self.parsed.ast[*value].kind, ExprKind::Lit(Lit::Null)) => {
                let bool_ty = self.prim(Prim::Bool);
                let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(place)));
                let absent = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Unary(UnOp::Not, present)));
                self.branch_or_fail(absent, fail);
            }
            PatKind::Lit(value) => self.test_value(place, *value, ty, fail),
            PatKind::Path(path) => match self.t().values[path].clone() {
                Value::Variant { index, .. } => {
                    let constant = Operand::Const(self.variant_constant(ty, index));
                    self.test_scalar(place, constant, fail);
                }
                _ => self.test_value(place, *path, ty, fail),
            },
            PatKind::Range { start, end, inclusive } => {
                let bool_ty = self.prim(Prim::Bool);
                let (start, end) = (self.operand(*start), self.operand(*end));
                let value = Operand::Copy(place);
                let low = Rvalue::Binary(BinOp::Le, start, value.clone());
                let low = Operand::Copy(self.b.temp_of(bool_ty, low));
                self.branch_or_fail(low, fail);
                let op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let high = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(op, value, end)));
                self.branch_or_fail(high, fail);
            }
            PatKind::Struct { fields, .. } => {
                let (field_tys, union) =
                    types::fields(self.db, ty).expect("a struct pattern matches a struct or union");
                for (index, sub) in self.pattern_fields(ty, fields) {
                    let field_ty = field_tys[index as usize];
                    match union {
                        true => {
                            self.test_variant(place.clone(), index, fail);
                            self.test(sub, place.project(Proj::Payload(index)), field_ty, fail);
                        }
                        false => self.test(sub, place.project(Proj::Field(index)), field_ty, fail),
                    }
                }
            }
            PatKind::EnumVariant(name) => {
                let index = self.variant_index(ty, name.name);
                let constant = Operand::Const(self.variant_constant(ty, index));
                self.test_scalar(place, constant, fail);
            }
            PatKind::Or(alternatives) => {
                let matched = self.b.body.add_block();
                let (last, rest) = alternatives.split_last().expect("an or-pattern has alternatives");
                for &alternative in rest {
                    let next = self.b.body.add_block();
                    self.test(alternative, place.clone(), ty, next);
                    self.b.goto(matched);
                    self.b.switch_to(next);
                }
                self.test(*last, place, ty, fail);
                self.b.goto(matched);
            }
            PatKind::Present(inner) => {
                let bool_ty = self.prim(Prim::Bool);
                let present = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::IsPresent(place.clone())));
                self.branch_or_fail(present, fail);
                let TyKind::Optional(inner_ty) = *self.db.types.kind(ty) else {
                    unreachable!("`x!` matches an optional")
                };
                self.test(*inner, place.project(Proj::Present), inner_ty, fail);
            }
        }
    }

    /// Binds the names of `pat`, which is known to match the value of type
    /// `ty` at `place`.
    pub(super) fn bind(&mut self, pat: PatId, place: Place, ty: TyId) {
        let parsed = self.parsed.clone();
        let (place, ty) = self.look_through(pat, place, ty);
        match &parsed.ast[pat].kind {
            PatKind::Bind { .. } => {
                let Some(local) = self.binding_of(pat) else { return };
                let target = self.local(local);
                let value = match self.t().binds.get(&pat).copied().unwrap_or(BindMode::Value) {
                    BindMode::Value => Rvalue::Use(self.read(place, ty)),
                    BindMode::Ref => Rvalue::Ref { mutable: false, place },
                    BindMode::RefMut => Rvalue::Ref { mutable: true, place },
                };
                self.b.assign(target, value);
            }
            PatKind::Struct { fields, .. } => {
                let (field_tys, union) =
                    types::fields(self.db, ty).expect("a struct pattern matches a struct or union");
                for (index, sub) in self.pattern_fields(ty, fields) {
                    let proj = if union { Proj::Payload(index) } else { Proj::Field(index) };
                    self.bind(sub, place.project(proj), field_tys[index as usize]);
                }
            }
            PatKind::Present(inner) => {
                let TyKind::Optional(inner_ty) = *self.db.types.kind(ty) else {
                    unreachable!("`x!` matches an optional")
                };
                self.bind(*inner, place.project(Proj::Present), inner_ty);
            }
            PatKind::Or(alternatives) => {
                let bound = self.b.body.add_block();
                let (last, rest) = alternatives.split_last().expect("an or-pattern has alternatives");
                for &alternative in rest {
                    let next = self.b.body.add_block();
                    self.test(alternative, place.clone(), ty, next);
                    self.bind(alternative, place.clone(), ty);
                    self.b.goto(bound);
                    self.b.switch_to(next);
                }
                self.bind(*last, place, ty);
                self.b.goto(bound);
            }
            PatKind::Wild | PatKind::Lit(_) | PatKind::Path(_) | PatKind::Range { .. } | PatKind::EnumVariant(_) => {}
            PatKind::Error => unreachable!("lowering runs only on bodies without errors"),
        }
    }

    /// The place and type a pattern looks at: through every reference in
    /// front of the value, for patterns that look inside it.
    fn look_through(&mut self, pat: PatId, mut place: Place, mut ty: TyId) -> (Place, TyId) {
        let looks_inside = matches!(
            self.parsed.ast[pat].kind,
            PatKind::Struct { .. } | PatKind::EnumVariant(_) | PatKind::Present(_) | PatKind::Path(_)
        );
        while looks_inside && let TyKind::Ref { to, .. } = *self.db.types.kind(ty) {
            place = place.project(Proj::Deref);
            ty = to;
        }
        (place, ty)
    }

    /// The field positions and sub-patterns of a struct pattern over `ty`.
    fn pattern_fields(&mut self, ty: TyId, fields: &[FieldPat]) -> Vec<(u32, PatId)> {
        let names = self.field_names(ty);
        let positional = names.iter().any(|name| matches!(name, Field::Index(_)));
        fields
            .iter()
            .enumerate()
            .map(|(position, field)| match *field {
                FieldPat::Named { name, pat } => (position_of(&names, name.name) as u32, pat),
                FieldPat::Positional(pat) if positional => (position as u32, pat),
                FieldPat::Positional(pat) => match self.parsed.ast[pat].kind {
                    // `.{ x }` is `.{ x: x }`.
                    PatKind::Bind { name, .. } => (position_of(&names, name.name) as u32, pat),
                    _ => unreachable!("the checker rejects mixed field forms"),
                },
            })
            .collect()
    }

    /// The position of the variant `name` in the enum type `ty`.
    fn variant_index(&mut self, ty: TyId, name: crate::syntax::symbol::Symbol) -> u32 {
        let variants: Vec<_> = match self.db.types.kind(ty).clone() {
            TyKind::Enum { variants, .. } => variants.iter().map(|&(n, _)| n).collect(),
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                crate::sema::items::AdtKind::Enum { variants, .. } => variants.iter().map(|&(n, _)| n).collect(),
                _ => unreachable!("a variant pattern matches an enum"),
            },
            _ => unreachable!("a variant pattern matches an enum"),
        };
        variants
            .iter()
            .position(|&n| n == name)
            .expect("the checker found the variant") as u32
    }

    /// Continues when `cond` is true, and jumps to `fail` otherwise.
    pub(super) fn branch_or_fail(&mut self, cond: Operand, fail: BlockId) {
        let then = self.b.body.add_block();
        self.b.body.finish(
            self.b.block,
            Terminator::If { cond, then, otherwise: fail },
            self.b.span,
        );
        self.b.switch_to(then);
    }

    /// Fails unless the union at `place` holds variant `index`.
    fn test_variant(&mut self, place: Place, index: u32, fail: BlockId) {
        let (u32_ty, bool_ty) = (self.prim(Prim::U32), self.prim(Prim::Bool));
        let active = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(place)));
        let wanted = Builder::scalar(self.db, Prim::U32, u64::from(index));
        let same = Operand::Copy(self.b.temp_of(bool_ty, Rvalue::Binary(BinOp::Eq, active, wanted)));
        self.branch_or_fail(same, fail);
    }

    /// Fails unless the scalar at `place` equals `value`.
    fn test_scalar(&mut self, place: Place, value: Operand, fail: BlockId) {
        let bool_ty = self.prim(Prim::Bool);
        let same = Rvalue::Binary(BinOp::Eq, Operand::Copy(place), value);
        let same = Operand::Copy(self.b.temp_of(bool_ty, same));
        self.branch_or_fail(same, fail);
    }

    /// Fails unless the value at `place` equals the value of `expr`, a
    /// literal or a constant.
    fn test_value(&mut self, place: Place, expr: ExprId, ty: TyId, fail: BlockId) {
        if compare::is_scalar(self.db, ty) {
            let value = self.operand(expr);
            return self.test_scalar(place, value, fail);
        }
        let other = self.matched_place(expr);
        self.test_equal(place, other, ty, fail);
    }

    /// Fails unless the values of type `ty` at `place` and `other` are
    /// equal by `Eq`.
    fn test_equal(&mut self, place: Place, other: Place, ty: TyId, fail: BlockId) {
        let a = compare::borrow(&mut self.b, self.db, place, ty);
        let b = compare::borrow(&mut self.b, self.db, other, ty);
        let same = compare::equal(&mut self.b, self.db, ty, a, b);
        self.branch_or_fail(same, fail);
    }
}
