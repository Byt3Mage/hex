//! The trait methods the compiler implements itself, and what MIR lowering
//! writes for each: the operators on primitives, `Eq::eq` and `Ord::cmp` on
//! the types `sema::tables::auto` lists, `Empty::empty` on anonymous
//! structs, `From::from` of a type into itself, and `Call::call` on
//! functions and closures. A method is known by its definition, found in `core` as a
//! language item (`lang`), never by its name.
//!
//! `validate` checks, when the database is made, that every method of every
//! trait the compiler implements without a body of `core`'s is one of
//! these: a method added to such a trait, as a default `ne` on `Eq` would
//! be, is refused there, instead of being lowered as another.

use super::stmt::{BinOp, UnOp};
use crate::{db::Db, lang::OpTrait, resolve::DefId, sema::tables::auto};

/// What lowering writes for a trait method the compiler implements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinOp {
    /// One operation on two primitives, with its overflow check.
    Binary(BinOp),
    /// One operation on a primitive, with its overflow check.
    Unary(UnOp),
    /// `Eq::eq`: `mir::compare::equal` on the two references.
    Equal,
    /// `Ord::cmp`: `mir::compare::order` on the two references.
    Order,
    /// `Empty::empty`: each field's own `Empty::empty`, in order.
    Empty,
    /// `From::from` into the argument's own type: the argument itself.
    Identity,
    /// `Call::call`: the callee called with the tuple's fields.
    Call,
}

/// What lowering writes for `method`, when the compiler implements it.
pub fn op(db: &Db, method: DefId) -> Option<BuiltinOp> {
    if method == db.lang.call.method {
        return Some(BuiltinOp::Call);
    }
    if method == db.lang.empty.method {
        return Some(BuiltinOp::Empty);
    }
    if method == db.lang.from.method {
        return Some(BuiltinOp::Identity);
    }
    let op = OpTrait::ALL
        .into_iter()
        .find(|&op| db.lang.operator(op).method == method)?;
    Some(match op {
        OpTrait::Add => BuiltinOp::Binary(BinOp::Add),
        OpTrait::Sub => BuiltinOp::Binary(BinOp::Sub),
        OpTrait::Mul => BuiltinOp::Binary(BinOp::Mul),
        OpTrait::Div => BuiltinOp::Binary(BinOp::Div),
        OpTrait::Rem => BuiltinOp::Binary(BinOp::Rem),
        OpTrait::BitAnd => BuiltinOp::Binary(BinOp::BitAnd),
        OpTrait::BitOr => BuiltinOp::Binary(BinOp::BitOr),
        OpTrait::BitXor => BuiltinOp::Binary(BinOp::BitXor),
        OpTrait::Shl => BuiltinOp::Binary(BinOp::Shl),
        OpTrait::Shr => BuiltinOp::Binary(BinOp::Shr),
        OpTrait::Neg => BuiltinOp::Unary(UnOp::Neg),
        OpTrait::BitNot => BuiltinOp::Unary(UnOp::BitNot),
        OpTrait::Eq => BuiltinOp::Equal,
        OpTrait::Ord => BuiltinOp::Order,
    })
}

/// Checks that every method of every trait the compiler implements without
/// a body of `core`'s has an operation (`op`), and that `ControlFlow`, which
/// `try` reads, is a union of the two variants `proceed` and `exit`. The
/// first that does not, described, otherwise.
pub fn validate(db: &mut Db) -> Result<(), String> {
    let mut traits: Vec<DefId> = Vec::new();
    for name in auto::traits() {
        if auto::body(name, &db.lang).is_some() {
            continue;
        }
        match db.core_root(name) {
            Some(def) => traits.push(def),
            None => return Err(format!("`core` has no trait `{name}`")),
        }
    }
    traits.push(db.lang.call.def);
    for def in traits {
        for method in db.trait_def(def).methods.clone() {
            if op(db, method).is_none() {
                let name = crate::sema::display::def_name(db, method);
                let owner = crate::sema::display::def_name(db, def);
                return Err(format!("`{owner}::{name}` has no operation the compiler writes"));
            }
        }
    }
    let flow = db.lang.control_flow;
    if (flow.proceed > 1) || (flow.exit > 1) || (flow.proceed == flow.exit) {
        return Err("`ControlFlow` is not a union of `proceed` and `exit`".to_string());
    }
    Ok(())
}
