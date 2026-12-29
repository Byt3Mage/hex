//! The types that code makes while it runs at compile time: those of `int_of`, `struct_of`,
//! `union_of`, and `tuple_of` (spec 7.8.14), and of `?t` and the like, where `t` is a type that
//! the code computed (spec 7.5.9).
//!
//! Any code may have made what these are given, so what no type has is an error that names
//! it.

use std::rc::Rc;

use hex_syntax::{fx::HashSet, list::List};

use super::{
    Pointer, Run, Stop, Why,
    info::{Form, Info},
    run::Machine,
    values::{Given, Meta},
};
use crate::{
    mir::instance::Intrinsic,
    resolve::is_name,
    types::{
        kinds,
        ty::{Arg, Field, TyId, TyKind},
        value::Value,
    },
};

/// A value in the memory of the machine.
struct At {
    pointer: Pointer,
    info: Rc<Info>,
}

fn wrong<T>(what: impl Into<String>) -> Run<T> {
    Err(Why::NoType(what.into()).into())
}

impl Machine<'_> {
    /// The type that `intrinsic` makes of `given`.
    pub fn made_type(&mut self, intrinsic: Intrinsic, given: [(Given, &Info); 2]) -> Run<TyId> {
        let [(first, first_info), (second, second_info)] = given;
        let kind = match intrinsic {
            Intrinsic::IntType => {
                let signed = self.as_number(first, first_info)? != 0;
                match self.as_number(second, second_info)? {
                    bits @ 1..=64 => TyKind::Int { signed, bits: bits as u8 },
                    bits => return wrong(format!("an integer has 1 to 64 bits, and not {bits}")),
                }
            }
            Intrinsic::StructType | Intrinsic::UnionType => TyKind::Record {
                union: intrinsic == Intrinsic::UnionType,
                fields: self.fields(first, first_info)?,
            },
            Intrinsic::TupleType => TyKind::Record {
                union: false,
                fields: self.positions(first, first_info)?,
            },
            Intrinsic::OptionalOf => {
                let of = self.type_given(first, first_info)?;
                let of = self.sized(of, "the value of an optional")?;
                let def = self.db.core_def("Option").ok_or(Stop::Failed)?;
                TyKind::Named { def, args: self.db.types.list_of(&[Arg::Ty(of)]) }
            }
            Intrinsic::ResultOf => {
                let ok = self.type_given(first, first_info)?;
                let ok = self.sized(ok, "the value of a result")?;
                let error = self.type_given(second, second_info)?;
                let error = self.sized(error, "the error of a result")?;
                let def = self.db.core_def("Result").ok_or(Stop::Failed)?;
                TyKind::Named {
                    def,
                    args: self.db.types.list_of(&[Arg::Ty(ok), Arg::Ty(error)]),
                }
            }
            Intrinsic::OwnOf => {
                let to = self.type_given(first, first_info)?;
                if kinds::is_foreign(self.db, to) {
                    return wrong(format!("no `*own` owns a foreign type, as `{}` is", self.db.show(to)));
                }
                TyKind::Own(to)
            }
            Intrinsic::RawOf | Intrinsic::RawMutOf => TyKind::Raw {
                mutable: intrinsic == Intrinsic::RawMutOf,
                to: self.type_given(first, first_info)?,
            },
            Intrinsic::ArrayOf => {
                let elem = self.type_given(first, first_info)?;
                let elem = self.sized(elem, "an element of an array")?;
                let len = self.as_number(second, second_info)?;
                TyKind::Array(elem, self.db.types.intern_value(Value::constant(len.into())))
            }
            _ => return Err(Stop::Failed),
        };
        Ok(self.db.types.intern(kind))
    }

    /// The fields that `given`, a `&[Field]`, lists. Which type each belongs to does not
    /// matter.
    fn fields(&mut self, given: Given, info: &Info) -> Run<List<(Field, TyId)>> {
        let mut out = Vec::new();
        let mut seen: HashSet<String> = HashSet::default();
        for field in &self.elements(given, info)? {
            let name = self.part(field, "name")?;
            let name = self.load(name.pointer, &name.info)?;
            let name = self.text(name)?;
            if !is_name(&name) {
                return wrong(format!("`{name}` is not a name that a field may have"));
            }
            let ty = self.part(field, "ty")?;
            let ty = self.type_at(&ty)?;
            let ty = self.sized(ty, &format!("the field `{name}`"))?;
            out.push((Field::Named(self.db.interner.intern(&name)), ty));
            if let Some(name) = seen.replace(name) {
                return wrong(format!("two fields have the name `{name}`"));
            }
        }
        Ok(self.db.types.list_of(&out))
    }

    /// The fields of a tuple, whose types `given`, a `&[type]`, lists.
    fn positions(&mut self, given: Given, info: &Info) -> Run<List<(Field, TyId)>> {
        let mut out = Vec::new();
        for (index, own) in self.elements(given, info)?.iter().enumerate() {
            let ty = self.type_at(own)?;
            let ty = self.sized(ty, &format!("the field `{index}`"))?;
            out.push((Field::Index(index as u32), ty));
        }
        Ok(self.db.types.list_of(&out))
    }

    /// `ty`, which `what` is of, and so has a size.
    fn sized(&mut self, ty: TyId, what: &str) -> Run<TyId> {
        match kinds::is_unsized(self.db, ty) {
            true => wrong(format!(
                "{what} is held by value, and `{}` has no size",
                self.db.show(ty)
            )),
            false => Ok(ty),
        }
    }

    // ---------------------------------------------------------------------
    // Reading

    fn type_given(&mut self, given: Given, info: &Info) -> Run<TyId> {
        Ok(TyId::from_bits(self.as_number(given, info)?))
    }

    fn type_at(&mut self, at: &At) -> Run<TyId> {
        let given = self.load(at.pointer, &at.info)?;
        self.type_given(given, &at.info)
    }

    /// The part `name` of `at`, a struct.
    fn part(&mut self, at: &At, name: &str) -> Run<At> {
        let name = Field::Named(self.db.interner.intern(name));
        let (index, ty) = kinds::field_of(self.db, None, at.info.ty, name).ok_or(Stop::Failed)?;
        let info = self.info(ty)?;
        Ok(At {
            pointer: at.pointer.plus(at.info.offset(index)),
            info,
        })
    }

    /// The elements of `given`, a reference to a slice.
    fn elements(&mut self, given: Given, info: &Info) -> Run<Vec<At>> {
        let (Given::Two(first, Meta::Len(len)), &Form::Wide(to)) = (given, &info.form) else {
            return Err(Stop::Failed);
        };
        let to = self.info(to)?;
        let Form::Slice(elem) = &to.form else { return Err(Stop::Failed) };
        let elements = (0..len).map(|index| At {
            pointer: first.plus(index * elem.size),
            info: elem.clone(),
        });
        Ok(elements.collect())
    }
}
