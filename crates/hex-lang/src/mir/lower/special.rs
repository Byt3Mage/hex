//! `@tag(x)` reads a union's active variant index, and `@tagname(x)`
//! switches on that index, or on a plain enum's value, to pick the
//! variant's name. The checker lowers `@field` to a field node, and
//! `@typeof` is a type, never a value.

use super::Lowerer;
use crate::{
    mir::{
        body::BlockId,
        operand::{Const, Operand},
        place::Place,
        stmt::{Rvalue, Terminator},
    },
    resolve::DefKind,
    sema::{
        items::AdtKind,
        tables::casts::Cast,
        thir::TExprId,
        ty::{Field, Prim, TyId, TyKind},
    },
};

impl Lowerer<'_> {
    /// The tagged value `@tag` and `@tagname` read, references already
    /// looked through, and its type.
    fn tagged(&mut self, value: TExprId) -> (Place, TyId) {
        let place = self.matched_place(value);
        let ty = self.place_ty(&place);
        (place, ty)
    }

    /// `@tag(x)`: a union's active variant index, as an `int`.
    pub(super) fn tag_into(&mut self, dest: &Place, value: TExprId) {
        let (place, _) = self.tagged(value);
        let (int, u32_ty) = (self.prim(Prim::I64), self.prim(Prim::U32));
        let index = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(place)));
        self.b.assign(*dest, Rvalue::Cast(Cast::IntToInt, index, int));
    }

    /// `@tagname(x)`: the name of the active variant, picked by a switch on
    /// the variant index or the enum's value.
    pub(super) fn tag_name_into(&mut self, dest: &Place, value: TExprId) {
        let (place, ty) = self.tagged(value);
        let (operand, cases): (Operand, Vec<(u64, String)>) = match self.variant_names(ty) {
            Tagged::Union(names) => {
                let u32_ty = self.prim(Prim::U32);
                let index = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(place)));
                (
                    index,
                    names.into_iter().enumerate().map(|(i, n)| (i as u64, n)).collect(),
                )
            }
            Tagged::Enum(names) => {
                let value = self.read(place, ty);
                let mut cases = Vec::with_capacity(names.len());
                for (index, name) in names.into_iter().enumerate() {
                    let Const::Scalar { bits, .. } = self.variant_constant(ty, index as u32) else {
                        unreachable!("an enum variant is a scalar")
                    };
                    cases.push((bits, name));
                }
                (value, cases)
            }
        };
        let join = self.b.body.add_block();
        let blocks: Vec<BlockId> = cases.iter().map(|_| self.b.body.add_block()).collect();
        let otherwise = self.b.body.add_block();
        let switch = cases
            .iter()
            .zip(&blocks)
            .map(|(&(bits, _), &block)| (bits, block))
            .collect();
        self.b
            .terminate(Terminator::Switch { value: operand, cases: switch, otherwise });
        for ((_, name), block) in cases.into_iter().zip(blocks) {
            self.b.switch_to(block);
            let text = self.db.interner.intern(&name);
            self.b.assign(*dest, Rvalue::Use(Operand::Const(Const::Str(text))));
            self.b.goto(join);
        }
        // A tagged value is always one of its variants.
        self.b.switch_to(otherwise);
        self.b.terminate(Terminator::Unreachable);
        self.b.switch_to(join);
    }

    /// The variant names of the union or plain enum type `ty`, in order.
    fn variant_names(&mut self, ty: TyId) -> Tagged {
        let field_name = |db: &crate::db::Db, field: &Field| match field {
            Field::Named(name) => db.name(*name).to_string(),
            Field::Index(index) => index.to_string(),
        };
        match self.db.types.kind(ty) {
            TyKind::Named { def, .. } if self.db.def(def).kind == DefKind::Enum => {
                match self.db.adt(def).kind.clone() {
                    AdtKind::Enum { variants, .. } => {
                        Tagged::Enum(variants.iter().map(|(n, _)| self.db.name(*n).to_string()).collect())
                    }
                    _ => unreachable!("an enum definition has variants"),
                }
            }
            TyKind::Named { def, .. } => match self.db.adt(def).kind.clone() {
                AdtKind::Union(fields) => Tagged::Union(fields.iter().map(|(f, _)| field_name(self.db, f)).collect()),
                _ => unreachable!("the checker allows only unions and enums"),
            },
            TyKind::Record { fields, .. } => Tagged::Union(
                self.db
                    .types
                    .list(fields)
                    .iter()
                    .map(|(f, _)| field_name(self.db, f))
                    .collect(),
            ),
            TyKind::Enum { variants, .. } => Tagged::Enum(
                self.db
                    .types
                    .list(variants)
                    .iter()
                    .map(|(n, _)| self.db.name(*n).to_string())
                    .collect(),
            ),
            _ => unreachable!("the checker allows only unions and enums"),
        }
    }
}

/// The variant names of a tagged type, and whether it is a union or an
/// enum.
enum Tagged {
    Union(Vec<String>),
    Enum(Vec<String>),
}
