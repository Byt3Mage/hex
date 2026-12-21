//! Operands, the inputs of an rvalue, and the constants an operand can be.
//!
//! An operand reads a place either as a copy or as a move. The type
//! decides which one lowering writes: a `Copy` type is copied and a `Move`
//! type is moved. Move checking reads that choice to find uses of a value
//! after it was moved.

use super::{instance::InstanceId, place::Place};
use crate::{comptime::statics::StaticId, resolve::DefId, sema::ty::TyId, syntax::symbol::Symbol};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const(Const),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Const {
    /// A value of a primitive or enum type, as its bits zero-extended to
    /// 64: integers in two's complement cut to their width, `bool` as 0 or
    /// 1, `char` as its code point, `f32` and `f64` as their IEEE bits in
    /// their own width, and an enum as its backing value.
    Scalar { ty: TyId, bits: u64 },
    /// The one value of `void`.
    Void,
    /// A string literal, a `&str` into static data.
    Str(Symbol),
    /// A function as a value of `fn` type.
    Fn(InstanceId),
    /// The `TypeInfo` describing `ty` as `@typeinfo` written in `module`
    /// gives it (see `reflect`), which exists only at compile time.
    TypeInfo { ty: TyId, module: DefId },
    /// The `Layout` of `ty` (see `reflect::layout`).
    Layout(TyId),
    /// The `TypeId` of `ty`: the hash of its canonical name
    /// (`codegen::hash::type_id`).
    TypeId(TyId),
    /// The type `ty` as a value of type `type`, which exists only at compile
    /// time.
    Type(TyId),
    /// A module as a value of type `module`, which exists only at compile
    /// time.
    Module(DefId),
    /// The `&[Decl]` `@decls` written in `module` gives for `from` (see
    /// `reflect::decls`), which exists only at compile time.
    Decls {
        from: crate::reflect::Source,
        module: DefId,
    },
    /// A value computed at compile time, as static data: a comptime
    /// argument that is not a number or a type.
    Static(StaticId),
}

impl Operand {
    /// The place the operand reads, if it reads one.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Operand::Copy(place) | Operand::Move(place) => Some(place),
            Operand::Const(_) => None,
        }
    }

    /// The same read as a copy. A primitive operation reads its operands
    /// once to check for overflow and again to compute, and only the
    /// second read may move them, even in generic code where their declared
    /// type is not `Copy`.
    pub fn copied(&self) -> Operand {
        match self {
            Operand::Move(place) => Operand::Copy(*place),
            other => other.clone(),
        }
    }
}
