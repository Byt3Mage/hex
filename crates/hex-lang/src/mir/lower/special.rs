//! The builtins the checker types itself (see `sema::tables::builtins`).
//! `@field(x, name)` lowers exactly as `x.name` does, from the field the
//! checker found. `@tag(x)` reads a union's active variant index, and
//! `@tagname(x)` switches on that index, or on a plain enum's value, to
//! pick the variant's name. `@typeof` is a type, never a value here.

use super::{Lowerer, place::derefs};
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
        tables::{builtins::Special, casts::Cast},
        thir::SpecialUse,
        ty::{Field, Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// `@name(args)` for the special builtin the checker recorded.
    pub(super) fn special_into(&mut self, dest: &Place, expr: ExprId, special: SpecialUse, args: &[ExprId]) {
        match special.which {
            Special::Field => {
                let access = self.t().fields[&expr];
                match access.union {
                    true => {
                        let union = derefs(self.matched_place(args[0]), access.derefs);
                        self.payload_into(dest, union, access.index);
                    }
                    false => {
                        let ty = self.ty(expr);
                        let place = self.place(expr);
                        let value = self.read(place, ty);
                        self.b.assign(dest.clone(), Rvalue::Use(value));
                    }
                }
            }
            Special::Tag => self.tag_into(dest, args[0], special.derefs),
            Special::TagName => self.tag_name_into(dest, args[0], special.derefs),
            Special::TypeOf => unreachable!("the checker allows `@typeof` only as a type"),
        }
    }

    /// The place `@field(x, name)` names: the field of `x`, through the
    /// references the checker counted.
    pub(super) fn field_builtin_place(&mut self, expr: ExprId, base: ExprId) -> Place {
        let access = self.t().fields[&expr];
        let base = self.place(base);
        derefs(base, access.derefs).project(crate::mir::place::Proj::Field(access.index))
    }

    /// The tagged value `@tag` and `@tagname` read, and its type.
    fn tagged(&mut self, value: ExprId, count: u32) -> (Place, TyId) {
        let place = derefs(self.matched_place(value), count);
        let ty = self.place_ty(&place);
        (place, ty)
    }

    /// `@tag(x)`: a union's active variant index, as an `int`.
    fn tag_into(&mut self, dest: &Place, value: ExprId, count: u32) {
        let (place, _) = self.tagged(value, count);
        let (int, u32_ty) = (self.prim(Prim::I64), self.prim(Prim::U32));
        let index = Operand::Copy(self.b.temp_of(u32_ty, Rvalue::VariantIndex(place)));
        self.b.assign(dest.clone(), Rvalue::Cast(Cast::IntToInt, index, int));
    }

    /// `@tagname(x)`: the name of the active variant, picked by a switch on
    /// the variant index or the enum's value.
    fn tag_name_into(&mut self, dest: &Place, value: ExprId, count: u32) {
        let (place, ty) = self.tagged(value, count);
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
            self.b
                .assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Str(text))));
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
        match self.db.types.kind(ty).clone() {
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
            TyKind::Record { fields, .. } => {
                Tagged::Union(fields.iter().map(|(f, _)| field_name(self.db, f)).collect())
            }
            TyKind::Enum { variants, .. } => {
                Tagged::Enum(variants.iter().map(|(n, _)| self.db.name(*n).to_string()).collect())
            }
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
