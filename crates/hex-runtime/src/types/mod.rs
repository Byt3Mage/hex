//! Rust types that are Hexlang types.
//!
//! A Rust type implements [`HexType`] by saying which ABI type it is
//! (`hex_vm::abi::Ty`) and by moving its values in and out of the two forms
//! the VM holds them in: registers, by the calling convention, and bytes in
//! VM memory. Each field goes to an offset or register fixed at compile
//! time, so no Rust value is ever reinterpreted as VM bytes, and nothing
//! walks a description at run time.
//!
//! A value coming from the VM is checked as it becomes a Rust value: a
//! `bool` is 0 or 1, a `char` is a Unicode scalar value, an enum holds one
//! of its values, a union's tag names a variant, and a reference is not
//! null. A failed check traps with `ABORT_INVALID`.
//!
//! References are handles, not Rust references: [`Ref`], [`RefMut`],
//! [`Str`], [`Slice`] and [`SliceMut`] hold the address (and length) of a
//! value in VM memory, and reading or writing through one goes through
//! [`crate::library::Memory`], which checks bounds and applies the write
//! barrier. A handle is valid only during the call that received it.
//!
//! `#[derive(HexType)]` implements the trait for structs and enums; `impls`
//! holds the built-in implementations and the handle types.

mod impls;
#[cfg(test)]
mod tests;

pub use hex_derive::HexType;
use hex_vm::{
    Trap,
    abi::{self, Form, Signature, Ty},
    word,
};

pub(crate) use self::impls::EMPTY_BUFFER;
pub use self::impls::{HexList, HexString, Ref, RefMut, Slice, SliceMut, Str};
use crate::{ABORT_INVALID, library::shapes::LibraryTypes};

/// A Rust type whose values are values of the ABI type `TY`.
///
/// `load` and `store` see exactly the value's `FORM.words` registers, and
/// `read` and `write` exactly its `FORM.layout.size` bytes. A value passed
/// in memory is never loaded or stored.
pub trait HexType: Copy + 'static {
    const TY: &'static Ty<'static>;
    /// The pointee of an address of this type: `TY`, or for a named type
    /// its name alone, `Named(name, &VOID)`. A tag reads no more of a
    /// pointee than its name, and stopping there lets a type refer to
    /// itself through a reference.
    const POINTEE: &'static Ty<'static> = Self::TY;
    const FORM: Form = abi::form(Self::TY);
    /// Whether `?Self` is `Self`'s own address, 0 meaning `null`.
    const NULLABLE: bool = false;

    /// The value in its register form, checked.
    fn load(regs: &[word]) -> Result<Self, Trap>;
    fn store(&self, regs: &mut [word]);
    /// The value in its bytes, checked.
    fn read(bytes: &[u8]) -> Result<Self, Trap>;
    fn write(&self, bytes: &mut [u8]);
    /// Every heap address the value holds, for keeping objects alive.
    fn addrs(&self, _each: &mut impl FnMut(word)) {}
    /// Adds this type, and every type a syscall handler or native may allocate through
    /// it, to `types`.
    fn reach(types: &mut LibraryTypes) {
        types.object::<Self>();
    }
}

/// Something done to each value of a [`HexValues`], by its own type.
pub trait Visit {
    fn visit<T: HexType>(&mut self, value: &T);
}

/// A list of values: `()` for none, one value, or a tuple of two to eight.
/// A call's arguments, and the values an allocation keeps alive.
pub trait HexValues {
    /// The types of the values, in order.
    const TYS: &'static [Ty<'static>];
    fn each(&self, visit: &mut impl Visit);
}

/// One value, or none for `void`.
impl<T: HexType> HexValues for T {
    const TYS: &'static [Ty<'static>] = if is_void(T::TY) { &[] } else { core::slice::from_ref(T::TY) };

    fn each(&self, visit: &mut impl Visit) {
        if !is_void(T::TY) {
            visit.visit(self);
        }
    }
}

macro_rules! tuple_values {
    ($($ty:ident),*) => {
        impl<$($ty: HexType),*> HexValues for ($($ty,)*) {
            const TYS: &'static [Ty<'static>] = &[$(*$ty::TY),*];

            fn each(&self, visit: &mut impl Visit) {
                #[allow(non_snake_case)]
                let ($($ty,)*) = self;
                $(visit.visit($ty);)*
            }
        }
    };
}

tuple_values!(A, B);
tuple_values!(A, B, C);
tuple_values!(A, B, C, D);
tuple_values!(A, B, C, D, E);
tuple_values!(A, B, C, D, E, F);
tuple_values!(A, B, C, D, E, F, G);
tuple_values!(A, B, C, D, E, F, G, H);

/// Whether `ty` is `void`, the empty anonymous struct.
const fn is_void(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct([]))
}

/// The signature tag of a function taking `params` and giving `result`.
pub const fn signature(params: &[Ty], result: &Ty) -> u64 {
    let mut sig = Signature::new();
    let mut index = 0;
    while index < params.len() {
        sig.param().ty(&params[index]);
        index += 1;
    }
    sig.result().ty(result);
    sig.finish()
}

/// Whether a value of `ty` holds a heap address anywhere, so writing it
/// into the heap needs the write barrier.
pub const fn traced(ty: &Ty) -> bool {
    match abi::unnamed(ty) {
        Ty::Int(_) | Ty::Float(_) => false,
        Ty::Addr(_) => true,
        Ty::Struct(parts) | Ty::Union(parts) => {
            let mut index = 0;
            while index < parts.len() {
                if traced(&parts[index]) {
                    return true;
                }
                index += 1;
            }
            false
        }
        Ty::Array(elem, len) => (*len > 0) && traced(elem),
        Ty::Unsized(_) | Ty::Named(..) => unreachable!(),
    }
}

/// The trap for a value from the VM that is not valid for its type.
#[doc(hidden)]
pub fn invalid() -> Trap {
    Trap::Abort(ABORT_INVALID)
}

/// The first eight bytes of `bytes`, little-endian.
#[doc(hidden)]
pub fn word_at(bytes: &[u8]) -> word {
    u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes"))
}

/// The `size` bytes at `addr` in `memory`.
pub(crate) fn span(memory: &[u8], addr: u64, size: u64) -> Result<&[u8], Trap> {
    let start = usize::try_from(addr).map_err(|_| Trap::MemoryOOB)?;
    let end = start.checked_add(size as usize).ok_or(Trap::MemoryOOB)?;
    memory.get(start..end).ok_or(Trap::MemoryOOB)
}

/// The `size` bytes at `addr` in `memory`, to write.
pub(crate) fn span_mut(memory: &mut [u8], addr: u64, size: u64) -> Result<&mut [u8], Trap> {
    let start = usize::try_from(addr).map_err(|_| Trap::MemoryOOB)?;
    let end = start.checked_add(size as usize).ok_or(Trap::MemoryOOB)?;
    memory.get_mut(start..end).ok_or(Trap::MemoryOOB)
}
