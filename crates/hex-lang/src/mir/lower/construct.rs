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
    },
    sema::{
        items::AdtKind,
        thir::{ClosureIndex, FieldInit, TExprId},
        ty::{Field, TyId, TyKind},
    },
};

impl Lowerer<'_> {
    /// A struct or tuple of type `ty` from its fields, given in source
    /// order.
    pub(super) fn struct_into(&mut self, dest: &Place, ty: TyId, fields: &[FieldInit]) {
        let mut values: Vec<Option<Operand>> = vec![None; fields.len()];
        for field in fields {
            values[field.index as usize] = Some(self.fresh_operand(field.value));
        }
        let values = values
            .into_iter()
            .map(|value| value.expect("a struct literal gives every field"));
        self.b.assign(*dest, Rvalue::Aggregate(ty, values.collect()));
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

    /// The fields of a struct or union type, by name or position.
    pub(super) fn field_names(&mut self, ty: TyId) -> Vec<Field> {
        match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Struct(fields) | AdtKind::Union(fields) => fields.iter().map(|&(name, _)| name).collect(),
                AdtKind::Enum { .. } => Vec::new(),
            },
            TyKind::Record { fields, .. } => self.db.types.list(fields).iter().map(|&(name, _)| name).collect(),
            _ => Vec::new(),
        }
    }

    /// `[a, b, c]`, of type `ty`.
    pub(super) fn array_into(&mut self, dest: &Place, ty: TyId, elems: &[TExprId]) {
        let values: Vec<Operand> = elems.iter().map(|&elem| self.fresh_operand(elem)).collect();
        self.b.assign(*dest, Rvalue::Aggregate(ty, values.into()));
    }

    /// `[value; n]`, of type `ty`.
    pub(super) fn repeat_into(&mut self, dest: &Place, ty: TyId, elem: TExprId) {
        let TyKind::Array(_, len) = self.db.types.kind(ty) else { unreachable!("`[x; n]` is an array") };
        let count = self
            .db
            .types
            .poly(len)
            .as_constant()
            .expect("array lengths are concrete in MIR");
        let value = self.operand(elem);
        self.b.assign(*dest, Rvalue::Repeat(value, count as u64));
    }

    /// Closure `index`, of type `ty`: the values it captures.
    pub(super) fn closure_into(&mut self, dest: &Place, ty: TyId, index: ClosureIndex) {
        let thir = self.thir.clone();
        let captures = thir.list(thir[index].captures);
        let values: Vec<Operand> = captures.iter().map(|&capture| self.operand(capture)).collect();
        self.b.assign(*dest, Rvalue::Aggregate(ty, values.into()));
    }
}
