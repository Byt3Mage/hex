//! `@tag(x)` reads a union's active variant index, and `@tagname(x)`
//! switches on that index, or on a plain enum's value, to pick the
//! variant's name. The checker lowers `@field` to a field node,
//! `@offsetof` to an integer, and `@construct` to a struct or union
//! literal, and `@typeof` is a type, never a value.

use super::Lowerer;
use crate::{
    mir::{
        builder::{LeavingTerm, Structured},
        operand::{Const, Operand},
        place::Place,
        stmt::Rvalue,
    },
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
                    let bits = match self.variant_constant(ty, index as u32) {
                        Const::Scalar { bits, .. } => bits,
                        _ => 0,
                    };
                    cases.push((bits, name));
                }
                (value, cases)
            }
        };
        let bits: Vec<u64> = cases.iter().map(|&(bits, _)| bits).collect();
        self.switch(operand, &bits, |this, case| match case {
            Some(case) => {
                let text = this.db.interner.intern(&cases[case].1);
                this.b.assign(*dest, Rvalue::Use(Operand::Const(Const::Str(text))));
            }
            // A tagged value is always one of its variants.
            None => this.b.end(LeavingTerm::Unreachable),
        });
    }

    /// The variant names of the union or plain enum type `ty`, in order.
    /// The checker allows `@tag` and `@tagname` only on those; any other
    /// type keeps the body from running, and has no variants.
    fn variant_names(&mut self, ty: TyId) -> Tagged {
        let field_name = |db: &crate::db::Db, field: &Field| match field {
            Field::Named(name) => db.name(*name).to_string(),
            Field::Index(index) => index.to_string(),
        };
        let names = |db: &crate::db::Db, names: &mut dyn Iterator<Item = crate::syntax::symbol::Symbol>| {
            names.map(|name| db.name(name).to_string()).collect()
        };
        match self.db.types.kind(ty) {
            TyKind::Named { def, .. } => match self.db.adt(def).kind.clone() {
                AdtKind::Enum { variants, .. } => Tagged::Enum(names(self.db, &mut variants.iter().map(|&(n, _)| n))),
                AdtKind::Union(fields) => Tagged::Union(fields.iter().map(|(f, _)| field_name(self.db, f)).collect()),
                AdtKind::Struct(_) => self.untagged(),
            },
            TyKind::Record { union: true, fields } => Tagged::Union(
                self.db
                    .types
                    .list(fields)
                    .iter()
                    .map(|(f, _)| field_name(self.db, f))
                    .collect(),
            ),
            TyKind::Enum { variants, .. } => {
                let list = self.db.types.list(variants).to_vec();
                Tagged::Enum(names(self.db, &mut list.iter().map(|&(n, _)| n)))
            }
            _ => self.untagged(),
        }
    }

    /// The variants of a type that has none, which keeps the body from
    /// running.
    fn untagged(&mut self) -> Tagged {
        self.malformed("`@tag` or `@tagname` reads a type that is neither a union nor an enum");
        Tagged::Union(Vec::new())
    }
}

/// The variant names of a tagged type, and whether it is a union or an
/// enum.
enum Tagged {
    Union(Vec<String>),
    Enum(Vec<String>),
}
