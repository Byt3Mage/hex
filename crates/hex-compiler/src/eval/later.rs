//! Calls of what is told apart by types and numbers, `List(t)` and `sizeof(t)` say, where the
//! code computes those (spec 7.5.9). Anywhere else they are known while a body is checked.

use hex_syntax::list::List;

use super::{
    Base, Pointer, Run, Stop, Why,
    run::{Here, Machine},
    values::Given,
};
use crate::{
    bodies::tree::{FnRef, Later},
    db::Db,
    describe::What,
    mir::{
        Operand, PlaceId,
        instance::{Code, Target, resolve},
    },
    resolve::DefKind,
    types::{
        items::{ConstKind, ParamKind},
        sized, traits,
        ty::{Arg, TyId, TyKind},
        values,
    },
};

/// What a call does whose arguments are known.
#[derive(Clone, Copy)]
pub enum Applied {
    Runs(Target),
    Gives(TyId),
}

impl Machine<'_> {
    /// Does `what` with `args`.
    pub fn later(&mut self, here: &Here, what: Later, args: &[Operand], to: PlaceId) -> Run<()> {
        let given = match what {
            Later::Apply { of, places } => {
                let (computed, args) = args.split_at(places.len());
                let of = self.filled(here, of, places, computed)?;
                match self.applied(of)? {
                    Applied::Runs(target) => return self.call_target(here, target, None, args, to),
                    Applied::Gives(ty) => Given::One(Pointer::number(ty.to_bits())),
                }
            }
            Later::TypeInfo { from } => {
                let ty = self.type_operand(here, args)?;
                let of = self.db.described(What::Type(ty), from);
                let id = self.db.value_of(Code::Fn(of)).ok_or(Stop::Failed)?;
                self.load(Pointer::to(Base::Data(id)), here.info(to))?
            }
            Later::Satisfies { bounds } => {
                let ty = self.type_operand(here, args)?;
                let TyKind::Type(bounds) = self.db.types.kind(bounds) else { return Err(Stop::Failed) };
                let unmet = traits::unsatisfied(self.db, None, bounds, ty);
                Given::One(Pointer::number(unmet.is_none().into()))
            }
        };
        let info = here.info(to);
        let to = self.place(here, to)?;
        self.store_in(to, info, given)
    }

    fn type_operand(&mut self, here: &Here, args: &[Operand]) -> Run<TyId> {
        let &[own] = args else { return Err(Stop::Failed) };
        let (given, info) = self.operand(here, own)?;
        Ok(TyId::from_bits(self.as_number(given, info)?))
    }

    /// `of` with `computed` as the arguments for its parameters `places`.
    fn filled(&mut self, here: &Here, of: FnRef, places: List<u32>, computed: &[Operand]) -> Run<FnRef> {
        let mut args = self.db.types.list(of.args).to_vec();
        // Those of what it is a member of come before.
        let start = args.len() - self.db.generics(of.def).params.len();
        for (index, &operand) in computed.iter().enumerate() {
            let place = start + (self.db.types.at(places, index) as usize);
            let (given, info) = self.operand(here, operand)?;
            args[place] = match self.db.types.kind(info.ty) {
                TyKind::Type(_) => Arg::Ty(TyId::from_bits(self.as_number(given, info)?)),
                _ => Arg::Value(self.argument(given, info)?),
            };
        }
        Ok(FnRef { def: of.def, args: self.db.types.list_of(&args) })
    }

    /// What `of` does, once its arguments are found to be ones that it takes.
    fn applied(&mut self, of: FnRef) -> Run<Applied> {
        if let Some(&known) = self.db.eval.applied.get(&of) {
            return Ok(known);
        }
        let applied = self.db.apply(of);
        let applied = applied.map_err(|what| match what {
            Some(what) => Stop::Why(Why::Refused { name: self.db.name_of(of.def), what }),
            None => Stop::Failed,
        })?;
        self.db.eval.applied.insert(of, applied);
        Ok(applied)
    }
}

impl Db {
    /// What `of` does. What is wrong with its arguments is the error, or `None` when something
    /// else is, which is reported.
    fn apply(&mut self, of: FnRef) -> Result<Applied, Option<String>> {
        if let Some(what) = self.refused(of) {
            return Err(Some(what));
        }
        let ty = match self.def(of.def).kind {
            DefKind::Fn => return Ok(Applied::Runs(resolve(self, of))),
            DefKind::Const => {
                let ConstKind::Type { value: Some(ty), .. } = self.const_item(of.def).kind else {
                    return Err(None);
                };
                self.member_subst(of.def, of.args).ty(self, None, ty)
            }
            _ => self.types.intern(TyKind::Named { def: of.def, args: of.args }),
        };
        if let Some(error) = values::misplaced(self, ty) {
            return Err(Some(error.to_string()));
        }
        if let Some(part) = sized::missing(self, None, ty, false) {
            return Err(Some(format!(
                "it holds a `{}`, which has no fixed size",
                self.show(part)
            )));
        }
        Ok(Applied::Gives(ty))
    }

    /// What the declaration of `of` asks of its arguments that they do not have.
    fn refused(&mut self, of: FnRef) -> Option<String> {
        let subst = self.member_subst(of.def, of.args);
        let generics = self.generics(of.def);
        let start = of.args.len() - generics.params.len();
        for (index, param) in generics.params.iter().enumerate() {
            let own = self.types.at(of.args, start + index);
            let (ParamKind::Type(bounds), Arg::Ty(ty)) = (param.kind, own) else { continue };
            let bounds = subst.bounds(self, None, bounds);
            if let Some(unmet) = traits::unsatisfied(self, None, bounds, ty) {
                return Some(format!("`{}` {unmet}", self.show(ty)));
            }
        }
        let facts = generics.facts.iter();
        facts
            .copied()
            .find_map(|fact| traits::false_fact(self, None, &subst, fact))
    }
}
