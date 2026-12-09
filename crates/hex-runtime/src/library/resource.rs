//! Resources (spec 12.3): what a library holds outside the VM, released once.
//!
//! A resource's Hexlang type is an opaque `#[resource]` struct, which Hexlang
//! code reaches only through references. Its state is the payload, a plain
//! Rust value of a type implementing [`Resource`], kept in the resource's
//! cell on the heap with an open flag (`gc`'s documentation has the layout).
//! [`ResourceRef`] is the Rust type of `&R` and `&mut R`: the cell's address.
//!
//! A payload leaves its cell by value only as an [`Owned`], which only the
//! runtime makes, once per cell: `Memory::take_resource`, which closes the
//! resource, or finalization, when the collector finds it dead while open.
//! A library releases what a payload names only from an `Owned`, so the
//! release happens at most once, however many references Hexlang code holds.

use core::{marker::PhantomData, num::NonZeroU64};

use hex_vm::{
    Trap,
    abi::{self, Ty},
    word,
};

use super::shapes::LibraryTypes;
use crate::types::{Bytes, BytesMut, HexType, Words, WordsMut, invalid};

/// A resource's payload: plain data, holding no heap address, of the
/// resource whose Hexlang type is at `PATH`, such as `fs::File`. The payload
/// type is named after it, `#[hex(name = "fs::File")]`, which gives `PATH`.
pub trait Resource: HexType {
    /// The path of the resource's `#[resource]` struct.
    const PATH: &'static str = match *Self::TY {
        Ty::Named(name, _) => name,
        _ => panic!("a resource's payload type is named after its resource"),
    };
}

/// The key the libraries' shape table finds the cells of `P` by: the tag of
/// the type its path names, which no other type has.
pub(crate) const fn key<P: Resource>() -> u64 {
    abi::tag(&Ty::Named(P::PATH, &abi::VOID))
}

/// `&R` or `&mut R`, for the resource `R` whose payload is `P`: the address
/// of its cell.
#[derive(Debug, PartialEq, Eq)]
pub struct ResourceRef<P> {
    addr: NonZeroU64,
    of: PhantomData<fn() -> P>,
}

impl<P> Clone for ResourceRef<P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P> Copy for ResourceRef<P> {}

impl<P> ResourceRef<P> {
    /// The reference to the cell at `addr`, or `None` for 0.
    pub fn from_addr(addr: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| ResourceRef { addr, of: PhantomData })
    }

    /// The reference to the cell at the non-zero address `addr`.
    pub fn from_nonzero(addr: NonZeroU64) -> Self {
        ResourceRef { addr, of: PhantomData }
    }

    /// The address of the cell.
    pub fn addr(self) -> u64 {
        self.addr.get()
    }
}

/// An address of the type at `P::PATH`. A tag reads only a named pointee's
/// name, so this matches `&R` and `&mut R` in a Hexlang declaration.
impl<P: Resource> HexType for ResourceRef<P> {
    const TY: &'static Ty<'static> = &Ty::Addr(&Ty::Named(P::PATH, &abi::VOID));
    const NULLABLE: bool = true;

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        Self::from_addr(regs.word(0)?).ok_or_else(invalid)
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(0, self.addr.get())
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        Self::from_addr(bytes.word(0)?).ok_or_else(invalid)
    }

    fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
        self.addr.get().write(bytes)
    }

    fn addrs(&self, each: &mut impl FnMut(word)) {
        each(self.addr.get());
    }

    /// Objects holding a reference; the cell itself is allocated only with
    /// `Memory::alloc_resource`.
    fn reach(types: &mut LibraryTypes) {
        types.object::<Self>();
    }
}

/// A payload that has left its cell, to release what it names. Neither
/// `Copy` nor `Clone`, and made only by the runtime, once per cell.
#[must_use = "an owned payload is released by its library"]
pub struct Owned<P>(P);

impl<P> Owned<P> {
    pub(crate) fn new(payload: P) -> Self {
        Owned(payload)
    }

    /// The payload, to release.
    pub fn into_inner(self) -> P {
        self.0
    }
}
