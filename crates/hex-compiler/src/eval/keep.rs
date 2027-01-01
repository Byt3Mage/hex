//! The checks of a finished value, and what is kept of it in the program (spec
//! 10.15.9, 10.18.7).

use super::{
    DataId, Pointer, Run, Stop,
    info::{Form, Info},
    run::Machine,
    values::Given,
};
use crate::{
    bodies::tree::FnRef,
    config::Setting,
    mir::instance::{Code, known},
    resolve::{DefId, DefKind},
    types::{
        items::ConstKind,
        kinds,
        ty::{Arg, TyId, TyKind, ValueId},
        value::Value,
        values,
    },
};

impl Machine<'_> {
    /// Runs `code`, and keeps the value that it gives.
    pub fn value(&mut self, code: Code) -> Run<DataId> {
        if let Code::Fn(of) = code {
            if let Some(set) = self.set_value(of.def)? {
                return Ok(set);
            }
            if let Some(done) = self.known_number(of)? {
                return Ok(done);
            }
        }
        let (result, info) = self.run_whole(code)?;
        self.keep(result, &info)
    }

    /// Whether the type may change behind a shared reference.
    pub fn changes(&mut self, info: &Info) -> bool {
        !matches!(self.db.types.kind(info.ty), TyKind::Fn { .. }) && kinds::holds_cell(self.db, None, info.ty)
    }

    /// The value that the build gives a constant (`config`). One that is wrong is reported
    /// where all are checked.
    fn set_value(&mut self, def: DefId) -> Run<Option<DataId>> {
        let Some(text) = self.db.setting(def) else { return Ok(None) };
        let ConstKind::Value { ty, .. } = self.db.const_item(def).kind else { return Err(Stop::Failed) };
        let ty = known(self.db, ty);
        match self.db.read_setting(&text, ty) {
            Some(Setting::Number(number)) => self.keep_number(number, ty).map(Some),
            Some(Setting::Text(text)) => Ok(Some(self.db.slice_data(text.as_bytes(), ty))),
            None => Err(Stop::Failed),
        }
    }

    /// Static data that holds `number`, of the type `ty`
    fn keep_number(&mut self, number: u64, ty: TyId) -> Run<DataId> {
        let info = self.info(ty)?;
        let own = self.push(&info)?;
        self.store(own, &info, Given::One(Pointer::number(number)))?;
        self.keep(own, &info)
    }

    /// The value of a constant that the types know already, which has no body.
    fn known_number(&mut self, FnRef { def, args }: FnRef) -> Run<Option<DataId>> {
        if self.db.def(def).kind != DefKind::Const {
            return Ok(None);
        }
        let ConstKind::Value { ty, value: Some(value) } = self.db.const_item(def).kind else {
            return Ok(None);
        };
        let subst = self.db.member_subst(def, args);
        let ty = subst.ty(self.db, None, ty);
        let ty = known(self.db, ty);
        let Arg::Value(value) = subst.arg(self.db, None, Arg::Value(value)) else {
            return Err(Stop::Failed);
        };
        let value = self.db.types.value(value).as_constant().ok_or(Stop::Failed)?;
        self.keep_number(value as u64, ty).map(Some)
    }

    /// Makes static data of the value of the type that `pointer` is to, which is a
    /// block of its own, once it is checked.
    pub fn keep(&mut self, pointer: Pointer, info: &Info) -> Run<DataId> {
        self.check(pointer, info)?;
        let changes = self.changes(info);
        self.db.eval.memory.keep(pointer, changes)
    }

    /// Checks that a value of the type is at `pointer` (spec 10.21.10). What it
    /// points at is not looked at.
    fn check(&mut self, pointer: Pointer, info: &Info) -> Run<()> {
        if info.size == 0 {
            return Ok(());
        }
        match &info.form {
            Form::Raw => Ok(()),
            Form::Packed(_) => self.read_number(pointer, info.size, info.align).map(|_| ()),
            Form::Struct => {
                let held = self.db.held(info.ty);
                for (index, &ty) in held.iter().enumerate() {
                    let own = self.info(ty)?;
                    self.check(pointer.plus(info.offset(index as u32)), &own)?;
                }
                Ok(())
            }
            Form::Union(_) => {
                let (_, Some(variant)) = self.tag_at(pointer, info)? else { return Ok(()) };
                let own = self.db.held(info.ty)[variant as usize];
                if self.db.types.kind(own) == TyKind::Void {
                    return Ok(());
                }
                let own = self.info(own)?;
                self.check(pointer.plus(info.offset(variant)), &own)
            }
            Form::Array { elem, len } | Form::Vector { lane: elem, len } => {
                let any_bits = match elem.form {
                    Form::Int { bits, .. } => u64::from(bits) == (elem.size * 8),
                    Form::Float => true,
                    _ => false,
                };
                if any_bits {
                    let at = self.reach(pointer, info.size, info.align)?;
                    if self.db.eval.memory.bytes(at).is_ok() {
                        return Ok(());
                    }
                }
                for index in 0..*len {
                    self.check(pointer.plus(index * elem.size), elem)?;
                }
                Ok(())
            }
            _ => self.load(pointer, info).map(|_| ()),
        }
    }

    /// `given`, of the type `info`, as an argument that types and functions are told apart by:
    /// a value that a constant could hold (spec 7.6.5).
    pub fn argument(&mut self, given: Given, info: &Info) -> Run<ValueId> {
        if values::kind_of(self.db, info.ty).is_some() {
            let number = self.number_in(given, info)?;
            return Ok(self.db.types.intern_value(Value::constant(number)));
        }
        let top = self.db.eval.memory.top();
        let own = self.push(info)?;
        self.store(own, info, given)?;
        let data = self.keep(own, info)?;
        self.db.eval.memory.pop(top);
        let data = self.db.same_data(data, info.ty).ok_or(Stop::Failed)?;
        Ok(self.db.types.intern_value(Value::data(data)))
    }
}
