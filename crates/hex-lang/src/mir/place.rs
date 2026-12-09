//! Places: the locations MIR reads, writes and borrows. A place starts at
//! a base and follows projections from left to right, so `(*_1).2[_3]`
//! is the base `_1`, then `Deref`, `Field(2)` and `Index(_3)`.
//!
//! A projection is only valid on the type it expects (see
//! `types::project`). Two of them carry a precondition that lowering
//! establishes first: `Payload(i)` follows a test that variant `i` is the
//! active one, and `Present` follows a test that the optional is not
//! `null`. A place with a `Payload` projection is never borrowed, because
//! references into union payloads do not exist.
//!
//! A place's projections are a `List` in its body's projection arena
//! (`Body::project`, `Body::projs`), so places are `Copy` and making one
//! allocates nothing. The arena stores each distinct list once, so equal
//! places of one body compare equal.

use super::{body::Local, instance::InstanceId};
use crate::{list::List, sema::ty::TyId};

/// Where a place starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    Local(Local),
    /// A constant, as immutable static data. Constants of generic items
    /// differ per instance, so this names the instance.
    Const(InstanceId),
    /// A constant of type `.0` whose instance only an instance of the body
    /// knows, in a generic body lowered for the move check: read-only like
    /// any constant, so moving out of it is still an error. Like
    /// `Rvalue::Abstract`, it is never in a body that runs.
    AbstractConst(TyId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub base: Base,
    /// The projections, in the body's arena; read them with `Body::projs`.
    pub proj: List<Proj>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Proj {
    /// Field `i` of a struct, a tuple, or a closure's captured values.
    Field(u32),
    /// What a reference or raw pointer points at.
    Deref,
    /// The element of an array or a slice at the index held in a
    /// local of type `int`. Lowering puts the bounds check before it.
    Index(Local),
    /// The payload of union variant `i`; only after testing that variant
    /// `i` is active, and never borrowed.
    Payload(u32),
    /// The value inside a `?T`; only after testing that it is not `null`.
    Present,
}

impl Place {
    /// The local itself.
    pub fn local(local: Local) -> Place {
        Place { base: Base::Local(local), proj: List::default() }
    }

    /// The constant of `instance` itself.
    pub fn constant(instance: InstanceId) -> Place {
        Place { base: Base::Const(instance), proj: List::default() }
    }

    /// A constant of type `ty` only an instance knows, itself.
    pub fn abstract_const(ty: TyId) -> Place {
        Place {
            base: Base::AbstractConst(ty),
            proj: List::default(),
        }
    }

    /// The local, when the place is a local with no projections.
    pub fn as_local(&self) -> Option<Local> {
        match (self.base, self.proj.is_empty()) {
            (Base::Local(local), true) => Some(local),
            _ => None,
        }
    }
}
