//! Values that the compiler writes itself, such as those that it takes over from another
//! program (`spirv::carry`).

use super::{CodeId, DataId, Pointer, Spot, To};
use crate::{db::Db, mir::instance::Code, types::ty::TyId};

impl Db {
    /// Static data of `size` bytes, none of which has a value yet
    pub(crate) fn new_data(&mut self, size: u64, align: u64) -> DataId {
        self.eval.memory.new_part(None, 0, size as usize, align)
    }

    /// Writes the lowest `size` bytes of `number`, at most eight, to `data` at `at`.
    pub(crate) fn put_number(&mut self, data: DataId, at: u64, size: u64, number: u64) {
        self.eval.memory.put_number(data, at as usize, size as usize, number);
    }

    pub(crate) fn put_pointer(&mut self, data: DataId, at: u64, pointer: Pointer) {
        self.eval.memory.put_pointer(data, at as usize, pointer);
    }

    /// Static data with `words`, one after another
    pub(crate) fn words_data(&mut self, words: &[u32]) -> DataId {
        let data = self.new_data(4 * (words.len() as u64), 4);
        for (index, &word) in words.iter().enumerate() {
            self.put_number(data, 4 * (index as u64), 4, word.into());
        }
        data
    }

    /// The value that is being computed, first of all that need each other
    pub(crate) fn eval_root(&self) -> Option<Code> {
        self.eval.running.first().copied()
    }

    /// The type of `data`, which stands for an argument (`same_data`)
    pub(crate) fn type_of_data(&self, data: DataId) -> TyId {
        self.eval.arguments[&data]
    }

    /// The function that the pointer at `spot` is to
    pub(crate) fn code_at(&self, spot: Spot) -> Option<Code> {
        let pointer = self.data(spot.data?).pointer(spot.at)?;
        match pointer.base.to() {
            To::Fn(CodeId(id)) => Some(*self.eval.codes.get(id)),
            _ => None,
        }
    }
}
