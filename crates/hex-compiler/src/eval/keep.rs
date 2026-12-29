//! The checks of a finished value, and what is kept of it in the program (spec
//! 10.15.9, 10.18.7).

use std::rc::Rc;

use super::{
    Base, Block, Data, DataId, Pointer, Run, Stop, Why,
    info::{Form, Info},
    run::{HeapState, Machine},
    values::Given,
};
use crate::{
    bodies::tree::FnRef,
    mir::instance::{Code, known},
    resolve::DefKind,
    types::{
        items::ConstKind,
        ty::{Arg, TyKind, ValueId},
        value::Value,
        values,
    },
};

impl Machine<'_> {
    /// Runs `code`, and keeps the value that it gives.
    pub fn value(&mut self, code: Code) -> Run<DataId> {
        if let Code::Fn(of) = code
            && let Some(done) = self.known_number(of)?
        {
            return Ok(done);
        }
        let here = self.run_whole(code)?;
        let info = here.ready.local(0).clone();
        let result = self.slot_pointer(here.base);
        self.check(result, &info)?;
        let block = std::mem::take(&mut self.slots[here.base].block);
        let changes = self.changes(&info);
        self.keep(block, changes)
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
        let info = self.info(ty)?;
        let mut block = Block::new(info.size as usize, info.align);
        block.write_number(0, info.size as usize, value as u64);
        Ok(Some(self.keep(block, false)?))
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
            Form::Array { elem, len } => {
                let any_bits = match elem.form {
                    Form::Int { bits, .. } => u64::from(bits) == (elem.size * 8),
                    Form::Float => true,
                    _ => false,
                };
                if any_bits {
                    let (at, offset) = self.reach(pointer, info.size, info.align)?;
                    let block = self.block(at);
                    if block.links.is_empty() && block.is_known(offset, info.size as usize) {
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
        let slot = self.new_slot(info)?;
        let pointer = self.slot_pointer(slot);
        self.store(pointer, info, given)?;
        self.check(pointer, info)?;
        let block = self.slots[slot].block.clone();
        self.free_slots(slot);
        let changes = self.changes(info);
        let data = self.keep(block, changes)?;
        let data = self.db.same_data(data, info.ty).ok_or(Stop::Failed)?;
        Ok(self.db.types.intern_value(Value::data(data)))
    }

    /// Makes static data of `block`, and of each block of the heap that it leads
    /// to, all of which `ptr::make_static` kept.
    fn keep(&mut self, block: Block, changes: bool) -> Run<DataId> {
        let id = self.db.new_data(None);
        let mut waiting = vec![(id, block, changes)];
        // Which data each block of the heap became.
        let mut kept: Vec<(u32, DataId)> = Vec::new();
        while let Some((id, mut block, changes)) = waiting.pop() {
            for base in block.links.values_mut() {
                let index = match *base {
                    Base::Local { .. } => return Err(Why::LocalEnds.into()),
                    Base::Heap(index) => index,
                    Base::Data(_) | Base::Static(_) | Base::Fn(_) | Base::Foreign(_) | Base::Vtable(_) => continue,
                };
                if let Some(&(_, known)) = kept.iter().find(|&&(own, _)| own == index) {
                    *base = Base::Data(known);
                    continue;
                }
                let HeapState::Kept(ty) = self.heap[index as usize].state else {
                    return Err(Why::HeapEnds.into());
                };
                let info = self.info(ty)?;
                let changes = self.changes(&info);
                let own = self.db.new_data(None);
                let block = &mut self.heap[index as usize].block;
                // Code that still runs may use it too.
                let block = match self.calls.is_empty() {
                    true => std::mem::take(block),
                    false => block.clone(),
                };
                waiting.push((own, block, changes));
                kept.push((index, own));
                *base = Base::Data(own);
            }
            self.db.set_data(id, Rc::new(Data { block, changes }));
        }
        Ok(id)
    }
}
