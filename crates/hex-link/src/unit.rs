//! `Unit`: one package, compiled. Its shape ids are its own, numbered from
//! 0 in its own table, so a unit needs nothing from any other to be
//! compiled. Its code names a shape only with [`load_shape`], and lists
//! where, so linking can give each one its id in the merged table. Its type
//! ids are the hashes of the types' ABI names, the same in every unit; it
//! lists each with its name, so linking can refuse two names with one id.

use alloc::{string::String, vec::Vec};

use hex_vm::{Instruction, Opcode, Reg, inst, loadw};

use crate::{module::ModuleBuf, shape::Shape, shape::ShapeId};

/// A compiled package.
#[derive(Clone, Debug, Default)]
pub struct Unit {
    pub module: ModuleBuf,
    /// The shapes the unit's code allocates with, by the unit's own ids.
    /// Shape 0 is `Leaf`.
    pub shapes: Vec<Shape>,
    /// The index in the module's code of each [`load_shape`].
    pub shape_sites: Vec<u32>,
    /// The path of every `#[resource]` struct the package declares.
    pub resources: Vec<String>,
    /// Each type id the unit's code uses, with the ABI name it hashes, in
    /// id order.
    pub type_ids: Vec<(u64, String)>,
}

/// Loads the id of `shape` into `dst`: a `LOADW`, so any id fits and
/// linking can rewrite it in place.
pub const fn load_shape(dst: Reg, shape: ShapeId) -> [Instruction; 3] {
    loadw(dst, shape.0 as u64)
}

/// The shape id the [`load_shape`] at `at` in `code` loads, or `None` when
/// no `load_shape` is there.
pub(crate) fn loaded_shape(code: &[Instruction], at: usize) -> Option<ShapeId> {
    let [first, lo, hi] = *code.get(at..(at + 3))? else {
        return None;
    };
    let loads = (inst::op(first) == Opcode::LOADW) && (hi == 0);
    let id = u16::try_from(lo).ok()?;
    loads.then_some(ShapeId(id))
}

/// Makes the [`load_shape`] at `at` in `code` load `shape` instead.
pub(crate) fn reload_shape(code: &mut [Instruction], at: usize, shape: ShapeId) {
    let dst = inst::a(code[at]);
    code[at..(at + 3)].copy_from_slice(&load_shape(dst, shape));
}
