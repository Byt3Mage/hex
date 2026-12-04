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

use super::{body::Local, instance::InstanceId};

/// Where a place starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    Local(Local),
    /// A constant, as immutable static data. Constants of generic items
    /// differ per instance, so this names the instance.
    Const(InstanceId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub base: Base,
    /// An empty list does not allocate, so a bare local costs nothing.
    pub proj: Box<[Proj]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Proj {
    /// Field `i` of a struct, a tuple, or a closure's captured values.
    Field(u32),
    /// What a reference or raw pointer points at.
    Deref,
    /// The element of an array, a slice or a `Vec` at the index held in a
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
        Place { base: Base::Local(local), proj: Box::new([]) }
    }

    /// This place followed by one more projection.
    pub fn project(&self, proj: Proj) -> Place {
        let projs = self.proj.iter().copied().chain(std::iter::once(proj)).collect();
        Place { base: self.base, proj: projs }
    }

    /// The local, when the place is a local with no projections.
    pub fn as_local(&self) -> Option<Local> {
        match (self.base, self.proj.is_empty()) {
            (Base::Local(local), true) => Some(local),
            _ => None,
        }
    }

    /// Whether some projection reaches into a union's payload.
    pub fn in_payload(&self) -> bool {
        self.proj.iter().any(|proj| matches!(proj, Proj::Payload(_)))
    }
}
