//! Building values: struct, tuple and union literals, arrays, `[x; n]`,
//! and ranges, which are the core range structs.
//!
//! Field values are evaluated in source order, each into a temporary, and
//! the value is put together in field order afterwards. Evaluating later
//! fields can then never change what an earlier field read.

use super::Lowerer;
use crate::{
    mir::{
        operand::{Const, Operand},
        place::Place,
        stmt::Rvalue,
        types,
    },
    sema::{
        items::AdtKind,
        ty::{Field, TyId, TyKind},
    },
    syntax::{ast::*, symbol::Symbol},
};

impl Lowerer<'_> {
    /// `T { ... }` or `.{ ... }`: a struct, a tuple, or one union variant.
    pub(super) fn struct_into(&mut self, dest: &Place, expr: ExprId, inits: &[FieldInit]) {
        let ty = self.ty(expr);
        let names = self.field_names(ty);
        let (field_tys, union) = types::fields(self.db, ty).expect("a literal builds a struct or union");
        let positional = names.iter().any(|name| matches!(name, Field::Index(_)));
        let mut values: Vec<Option<Operand>> = vec![None; names.len()];
        for (position, init) in inits.iter().enumerate() {
            let (index, value) = match *init {
                FieldInit::Named { name, value } => (position_of(&names, name.name), Some(value)),
                FieldInit::Positional(value) if positional => (position, Some(value)),
                FieldInit::Positional(value) => match self.parsed.ast[value].kind {
                    // `.{ x }` is `.{ x: x }`, or a `void` union variant when
                    // no `x` is in scope.
                    ExprKind::Name(ident) if !self.res.names.contains_key(&value) => {
                        (position_of(&names, ident.name), None)
                    }
                    ExprKind::Name(ident) => (position_of(&names, ident.name), Some(value)),
                    _ => unreachable!("the checker rejects mixed field forms"),
                },
            };
            let operand = match value {
                Some(value) => self.fresh_operand(value),
                None => Operand::Const(Const::Void),
            };
            values[index] = Some(operand);
        }
        let value = match union {
            true => {
                let (index, payload) = values
                    .into_iter()
                    .enumerate()
                    .find_map(|(index, value)| value.map(|value| (index, value)))
                    .expect("a union literal names one field");
                debug_assert!(field_tys.len() > index);
                Rvalue::Variant { ty, index: index as u32, payload }
            }
            false => {
                let fields = values
                    .into_iter()
                    .map(|value| value.expect("a struct literal names every field"));
                Rvalue::Aggregate(ty, fields.collect())
            }
        };
        self.b.assign(dest.clone(), value);
    }

    /// The value of `expr` in a temporary of its own, unless it is a
    /// constant, so later evaluation cannot change it.
    fn fresh_operand(&mut self, expr: ExprId) -> Operand {
        let operand = self.operand(expr);
        if let Operand::Const(_) = operand {
            return operand;
        }
        let ty = self.final_ty(expr);
        let temp = self.b.temp_of(ty, Rvalue::Use(operand));
        self.read(temp, ty)
    }

    /// The fields of a struct or union type, by name or position.
    pub(super) fn field_names(&mut self, ty: TyId) -> Vec<Field> {
        match self.db.types.kind(ty).clone() {
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Struct(fields) | AdtKind::Union(fields) => fields.iter().map(|&(name, _)| name).collect(),
                AdtKind::Enum { .. } => Vec::new(),
            },
            TyKind::Record { fields, .. } => fields.iter().map(|&(name, _)| name).collect(),
            _ => Vec::new(),
        }
    }

    /// `[a, b, c]`.
    pub(super) fn array_into(&mut self, dest: &Place, expr: ExprId, elems: &[ExprId]) {
        let ty = self.ty(expr);
        let values: Vec<Operand> = elems.iter().map(|&elem| self.fresh_operand(elem)).collect();
        self.b.assign(dest.clone(), Rvalue::Aggregate(ty, values.into()));
    }

    /// `[value; n]`.
    pub(super) fn repeat_into(&mut self, dest: &Place, expr: ExprId, elem: ExprId) {
        let ty = self.ty(expr);
        let TyKind::Array(_, len) = self.db.types.kind(ty).clone() else {
            unreachable!("`[x; n]` is an array")
        };
        let count = len.as_constant().expect("array lengths are concrete in MIR");
        let value = self.operand(elem);
        self.b.assign(dest.clone(), Rvalue::Repeat(value, count as u64));
    }

    /// `a..b` and the other ranges: the core struct with its `start` and
    /// `end` fields.
    pub(super) fn range_into(&mut self, dest: &Place, expr: ExprId, start: Option<ExprId>, end: Option<ExprId>) {
        let ty = self.ty(expr);
        let names = self.field_names(ty);
        let start_name = self.db.interner.intern("start");
        let mut values = Vec::new();
        for name in names {
            let bound = match name == Field::Named(start_name) {
                true => start,
                false => end,
            };
            let bound = bound.expect("a range struct has a field for each bound it is given");
            values.push(self.fresh_operand(bound));
        }
        self.b.assign(dest.clone(), Rvalue::Aggregate(ty, values.into()));
    }
}

/// The position of the field named `name`.
pub(super) fn position_of(names: &[Field], name: Symbol) -> usize {
    names
        .iter()
        .position(|field| *field == Field::Named(name))
        .expect("the checker found the field")
}
