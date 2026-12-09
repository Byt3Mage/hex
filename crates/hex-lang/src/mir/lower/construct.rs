//! Building values: structs, tuples, ranges and union variants, arrays,
//! `[x; n]`, and closures.
//!
//! Field values are evaluated in source order, each into a temporary, and
//! the value is put together in field order afterwards. Evaluating later
//! fields can then never change what an earlier field read.
//!
//! A closure value is a struct of the values it captures, in the order
//! the checker lists them, each copied or moved by its type. Its body is
//! an instance of its own (see `Lowerer::closure_body`).

use super::Lowerer;
use crate::{
    mir::{
        operand::{Const, Operand},
        place::Place,
        stmt::Rvalue,
        types,
    },
    sema::{
        thir::{ClosureIndex, FieldInit, TExprId},
        ty::{TyId, TyKind},
    },
};

impl Lowerer<'_> {
    /// A struct or tuple of type `ty` from its fields, given in source
    /// order.
    /// The checker gives every field of a struct literal exactly once, by
    /// its position, or reports the literal (which then is not lowered,
    /// `lower::mir_body`); a literal that does not keeps the body from
    /// running.
    pub(super) fn struct_into(&mut self, dest: &Place, ty: TyId, fields: &[FieldInit]) {
        let count = match types::fields(self.db, ty) {
            Some((declared, false)) => declared.len(),
            _ => 0,
        };
        let mut values: Vec<Option<Operand>> = vec![None; count];
        let mut given = Vec::with_capacity(fields.len());
        let mut fits = true;
        for field in fields {
            let value = self.fresh_operand(field.value);
            given.push(value.clone());
            match values.get_mut(field.index as usize) {
                Some(slot @ None) => *slot = Some(value),
                _ => fits = false,
            }
        }
        match values.into_iter().collect::<Option<Box<[Operand]>>>() {
            Some(values) if fits => self.b.assign(*dest, Rvalue::Aggregate(ty, values)),
            _ => {
                self.malformed("a struct literal does not give each field once");
                self.abstract_into(dest, given);
            }
        }
    }

    /// Variant `index` of the union type `ty`, with its payload, or `void`.
    pub(super) fn variant_into(&mut self, dest: &Place, ty: TyId, index: u32, payload: Option<TExprId>) {
        let payload = match payload {
            Some(payload) => self.operand(payload),
            None => Operand::Const(Const::Void),
        };
        self.b.assign(*dest, Rvalue::Variant { ty, index, payload });
    }

    /// The value of `node` in a temporary of its own, unless it is a
    /// constant, so later evaluation cannot change it.
    fn fresh_operand(&mut self, node: TExprId) -> Operand {
        let operand = self.operand(node);
        if let Operand::Const(_) = operand {
            return operand;
        }
        let ty = self.ty(node);
        let temp = self.b.temp_of(ty, Rvalue::Use(operand));
        self.read(temp, ty)
    }

    /// `[a, b, c]`, of type `ty`.
    pub(super) fn array_into(&mut self, dest: &Place, ty: TyId, elems: &[TExprId]) {
        let values: Vec<Operand> = elems.iter().map(|&elem| self.fresh_operand(elem)).collect();
        self.b.assign(*dest, Rvalue::Aggregate(ty, values.into()));
    }

    /// `[value; n]`, of type `ty`. Only an instance knows `n` as a number.
    pub(super) fn repeat_into(&mut self, dest: &Place, ty: TyId, elem: TExprId) {
        let value = self.operand(elem);
        // The checker gives `[x; n]` an array type.
        let TyKind::Array(_, len) = self.db.types.kind(ty) else {
            self.malformed("`[x; n]` is not an array");
            return self.abstract_into(dest, vec![value]);
        };
        match self.length(len) {
            Some(count) => self.b.assign(*dest, Rvalue::Repeat(value, count)),
            None => self.abstract_into(dest, vec![value]),
        }
    }

    /// Closure `index`, of type `ty`: the values it captures.
    pub(super) fn closure_into(&mut self, dest: &Place, ty: TyId, index: ClosureIndex) {
        let thir = self.thir.clone();
        let captures = thir.list(thir[index].captures);
        let values: Vec<Operand> = captures.iter().map(|&capture| self.operand(capture)).collect();
        self.b.assign(*dest, Rvalue::Aggregate(ty, values.into()));
    }
}
