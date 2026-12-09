//! The built-in `HexType` implementations: the primitives, arrays,
//! optionals, and the handle types that stand for references, `List(T)` and
//! `String`.
//!
//! A handle holds the words the Hexlang value is made of. Handles to sized
//! values and slices are never null, so `Option<Ref<T>>`, `Option<Str>` and
//! the rest are `?&T`, `?&str` and so on, with `None` as address 0. Any
//! other `Option<T>` is `?T`: a `u32` tag, 0 for `null` and 1 for a value,
//! then the value.

use core::{marker::PhantomData, num::NonZeroU64};

use hex_vm::{
    Trap,
    abi::{Float, Int, Ty, VOID, payload_offset},
    word,
};

use super::{Bytes, BytesMut, HexType, Words, WordsMut, invalid};
use crate::library::LibraryTypes;

macro_rules! ints {
    ($($ty:ty => $int:ident),* $(,)?) => {
        $(
            impl HexType for $ty {
                const TY: &'static Ty<'static> = &Ty::Int(Int::$int);

                // A register holds the integer extended to 64 bits, so its
                // low bytes are the value.
                fn load(regs: Words<'_>) -> Result<Self, Trap> {
                    Ok(regs.word(0)? as $ty)
                }

                fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
                    regs.set(0, Int::$int.extend(*self as u64))
                }

                fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
                    bytes.array(0).map(<$ty>::from_le_bytes)
                }

                fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
                    bytes.put(0, &self.to_le_bytes())
                }
            }
        )*
    };
}

ints! {
    i8 => I8, i16 => I16, i32 => I32, i64 => I64,
    u8 => U8, u16 => U16, u32 => U32, u64 => U64,
}

impl HexType for () {
    const TY: &'static Ty<'static> = &VOID;

    fn load(_: Words<'_>) -> Result<Self, Trap> {
        Ok(())
    }

    fn store(&self, _: WordsMut<'_>) -> Result<(), Trap> {
        Ok(())
    }

    fn read(_: Bytes<'_>) -> Result<Self, Trap> {
        Ok(())
    }

    fn write(&self, _: BytesMut<'_>) -> Result<(), Trap> {
        Ok(())
    }
}

/// The `bool` a word holds: 0 or 1, and nothing else.
fn bool_of(word: word) -> Result<bool, Trap> {
    match word {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(invalid()),
    }
}

/// `bool` is a `u8` holding 0 or 1.
impl HexType for bool {
    const TY: &'static Ty<'static> = &Ty::Int(Int::U8);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        bool_of(regs.word(0)?)
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(0, u64::from(*self))
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        bool_of(u64::from(u8::read(bytes)?))
    }

    fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
        u8::from(*self).write(bytes)
    }
}

/// `char` is a `u32` holding a Unicode scalar value.
impl HexType for char {
    const TY: &'static Ty<'static> = &Ty::Int(Int::U32);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        u32::try_from(regs.word(0)?)
            .ok()
            .and_then(char::from_u32)
            .ok_or_else(invalid)
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(0, u64::from(u32::from(*self)))
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        char::from_u32(u32::read(bytes)?).ok_or_else(invalid)
    }

    fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
        u32::from(*self).write(bytes)
    }
}

/// An `f32` register holds its bits zero-extended.
impl HexType for f32 {
    const TY: &'static Ty<'static> = &Ty::Float(Float::F32);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        Ok(f32::from_bits(regs.word(0)? as u32))
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(0, u64::from(self.to_bits()))
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        Ok(f32::from_bits(u32::read(bytes)?))
    }

    fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
        self.to_bits().write(bytes)
    }
}

impl HexType for f64 {
    const TY: &'static Ty<'static> = &Ty::Float(Float::F64);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        Ok(f64::from_bits(regs.word(0)?))
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(0, self.to_bits())
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        Ok(f64::from_bits(bytes.word(0)?))
    }

    fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
        self.to_bits().write(bytes)
    }
}

/// `[T; N]`: `N` values back to back, and in registers one after another.
impl<T: HexType, const N: usize> HexType for [T; N] {
    const TY: &'static Ty<'static> = &Ty::Array(T::TY, N as u64);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        let width = usize::from(T::FORM.words.unwrap_or(0));
        items(|index| regs.load(index * width))
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        let width = usize::from(T::FORM.words.unwrap_or(0));
        for (index, item) in self.iter().enumerate() {
            regs.store(index * width, item)?;
        }
        Ok(())
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        let stride = T::FORM.layout.size as usize;
        items(|index| bytes.read(index * stride))
    }

    fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
        let stride = T::FORM.layout.size as usize;
        for (index, item) in self.iter().enumerate() {
            bytes.write(index * stride, item)?;
        }
        Ok(())
    }

    fn addrs(&self, each: &mut impl FnMut(word)) {
        for item in self {
            item.addrs(each);
        }
    }

    fn reach(types: &mut LibraryTypes) {
        if types.object::<Self>() {
            T::reach(types);
        }
    }
}

/// `N` items, each made by `item` from its index, in order; the first
/// trap stops it. The first item fills the array until the rest are made,
/// so no item is ever missing; with no items, the array is the empty one.
fn items<T: Copy, const N: usize>(mut item: impl FnMut(usize) -> Result<T, Trap>) -> Result<[T; N], Trap> {
    let mut array: Option<[T; N]> = None;
    for index in 0..N {
        let value = item(index)?;
        array.get_or_insert([value; N])[index] = value;
    }
    match array {
        Some(array) => Ok(array),
        // `N` is 0, the one length the loop makes no array for.
        None => <[T; N]>::try_from(&[][..]).map_err(|_| invalid()),
    }
}

/// `?T`: `T`'s own address when `T` is a handle that is never null,
/// otherwise a union of `null` (tag 0) and the value (tag 1).
impl<T: HexType> HexType for Option<T> {
    const TY: &'static Ty<'static> = if T::NULLABLE { T::TY } else { &Ty::Union(&[VOID, *T::TY]) };

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        match (T::NULLABLE, regs.word(0)?) {
            (true, 0) | (false, 0) => Ok(None),
            (true, _) => T::load(regs).map(Some),
            (false, 1) => regs.load(1).map(Some),
            (false, _) => Err(invalid()),
        }
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        match (T::NULLABLE, self) {
            (_, None) => regs.set(0, 0),
            (true, Some(value)) => value.store(regs),
            (false, Some(value)) => {
                regs.set(0, 1)?;
                regs.store(1, value)
            }
        }
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        let payload = const { if T::NULLABLE { 0 } else { payload_offset(Self::TY) as usize } };
        let tag = if T::NULLABLE { bytes.word(0)? } else { u64::from(u32::read(bytes)?) };
        match (T::NULLABLE, tag) {
            (_, 0) => Ok(None),
            (true, _) | (false, 1) => bytes.read(payload).map(Some),
            (false, _) => Err(invalid()),
        }
    }

    fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
        let payload = const { if T::NULLABLE { 0 } else { payload_offset(Self::TY) as usize } };
        match (T::NULLABLE, self) {
            (true, None) => 0u64.write(bytes),
            (true, Some(value)) => value.write(bytes),
            (false, None) => 0u32.write(bytes),
            (false, Some(value)) => {
                bytes.write(0, &1u32)?;
                bytes.write(payload, value)
            }
        }
    }

    fn addrs(&self, each: &mut impl FnMut(word)) {
        if let Some(value) = self {
            value.addrs(each);
        }
    }

    fn reach(types: &mut LibraryTypes) {
        if types.object::<Self>() {
            T::reach(types);
        }
    }
}

/// Implements `Clone` and `Copy` without requiring them of `T`, which a
/// handle only names.
macro_rules! copy_handle {
    ($($name:ident$(<$t:ident>)?),*) => {
        $(
            impl$(<$t>)? Clone for $name$(<$t>)? {
                fn clone(&self) -> Self {
                    *self
                }
            }
            impl$(<$t>)? Copy for $name$(<$t>)? {}
        )*
    };
}

/// `&T`: the address of a `T` in VM memory.
#[derive(Debug, PartialEq, Eq)]
pub struct Ref<T> {
    addr: NonZeroU64,
    of: PhantomData<fn() -> T>,
}

/// `&mut T`: the address of a `T` in VM memory, which may be written.
#[derive(Debug, PartialEq, Eq)]
pub struct RefMut<T> {
    addr: NonZeroU64,
    of: PhantomData<fn() -> T>,
}

/// `&str`: the address and byte length of UTF-8 text in VM memory.
#[derive(Debug, PartialEq, Eq)]
pub struct Str {
    addr: NonZeroU64,
    len: u64,
}

/// `&[T]`: the address and length of `T`s in VM memory.
#[derive(Debug, PartialEq, Eq)]
pub struct Slice<T> {
    addr: NonZeroU64,
    len: u64,
    of: PhantomData<fn() -> T>,
}

/// `&mut [T]`.
#[derive(Debug, PartialEq, Eq)]
pub struct SliceMut<T> {
    addr: NonZeroU64,
    len: u64,
    of: PhantomData<fn() -> T>,
}

/// `List(T)`: `{ buf, cap, len }`, the buffer `&mut [T]` (its first
/// element's address and its length, the capacity), then the number of
/// elements in use. An empty buffer is at `EMPTY_BUFFER`, never 0.
#[derive(Debug, PartialEq, Eq)]
pub struct HexList<T> {
    pub(crate) buf: u64,
    pub(crate) cap: u64,
    pub(crate) len: u64,
    of: PhantomData<fn() -> T>,
}

/// `String`: a `List(u8)` holding UTF-8.
#[derive(Debug, PartialEq, Eq)]
pub struct HexString {
    pub(crate) buf: u64,
    pub(crate) cap: u64,
    pub(crate) len: u64,
}

/// The address of a buffer of no elements: not 0, and not in the heap.
pub(crate) const EMPTY_BUFFER: u64 = 8;

copy_handle!(Ref<T>, RefMut<T>, Str, Slice<T>, SliceMut<T>, HexList<T>, HexString);

impl<T> Ref<T> {
    /// The handle for address `addr`, or `None` for 0.
    pub fn from_addr(addr: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| Ref { addr, of: PhantomData })
    }

    pub fn addr(self) -> u64 {
        self.addr.get()
    }
}

impl<T> RefMut<T> {
    /// The handle for address `addr`, or `None` for 0.
    pub fn from_addr(addr: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| RefMut { addr, of: PhantomData })
    }

    /// The handle for the non-zero address `addr`.
    pub fn from_nonzero(addr: NonZeroU64) -> Self {
        RefMut { addr, of: PhantomData }
    }

    pub fn addr(self) -> u64 {
        self.addr.get()
    }

    /// The same address, to read through.
    pub fn as_ref(self) -> Ref<T> {
        Ref { addr: self.addr, of: PhantomData }
    }
}

impl Str {
    /// The handle for `len` bytes at `addr`, or `None` when `addr` is 0.
    pub fn from_parts(addr: u64, len: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| Str { addr, len })
    }

    pub fn addr(self) -> u64 {
        self.addr.get()
    }

    /// The length in bytes.
    pub fn len(self) -> u64 {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

impl<T> Slice<T> {
    /// The handle for `len` elements at `addr`, or `None` when `addr` is 0.
    pub fn from_parts(addr: u64, len: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| Slice { addr, len, of: PhantomData })
    }

    pub fn addr(self) -> u64 {
        self.addr.get()
    }

    pub fn len(self) -> u64 {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

impl<T> SliceMut<T> {
    /// The handle for `len` elements at `addr`, or `None` when `addr` is 0.
    pub fn from_parts(addr: u64, len: u64) -> Option<Self> {
        NonZeroU64::new(addr).map(|addr| SliceMut { addr, len, of: PhantomData })
    }

    pub fn addr(self) -> u64 {
        self.addr.get()
    }

    pub fn len(self) -> u64 {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// The same elements, to read.
    pub fn as_slice(self) -> Slice<T> {
        Slice { addr: self.addr, len: self.len, of: PhantomData }
    }
}

impl<T> HexList<T> {
    pub(crate) fn from_words(buf: u64, cap: u64, len: u64) -> Self {
        HexList { buf, cap, len, of: PhantomData }
    }

    pub fn len(self) -> u64 {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    pub fn capacity(self) -> u64 {
        self.cap
    }
}

impl HexString {
    /// The length in bytes.
    pub fn len(self) -> u64 {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// The address in `word`, which must not be 0.
fn nonzero(word: word) -> Result<NonZeroU64, Trap> {
    NonZeroU64::new(word).ok_or_else(invalid)
}

/// Implements `HexType` for a reference handle: one address, never null.
macro_rules! reference {
    ($name:ident) => {
        impl<T: HexType> HexType for $name<T> {
            const TY: &'static Ty<'static> = &Ty::Addr(T::POINTEE);
            const NULLABLE: bool = true;

            fn load(regs: Words<'_>) -> Result<Self, Trap> {
                Ok($name { addr: nonzero(regs.word(0)?)?, of: PhantomData })
            }

            fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
                regs.set(0, self.addr.get())
            }

            fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
                Ok($name { addr: nonzero(bytes.word(0)?)?, of: PhantomData })
            }

            fn write(&self, bytes: BytesMut<'_>) -> Result<(), Trap> {
                self.addr.get().write(bytes)
            }

            fn addrs(&self, each: &mut impl FnMut(word)) {
                each(self.addr.get());
            }

            fn reach(types: &mut LibraryTypes) {
                if types.object::<Self>() {
                    T::reach(types);
                }
            }
        }
    };
}

reference!(Ref);
reference!(RefMut);

/// Implements `HexType` for a slice handle: an address, never null, then a
/// length.
macro_rules! slice {
    ($name:ident$(<$t:ident>)?, $elem:ty, $ty:expr) => {
        impl$(<$t: HexType>)? HexType for $name$(<$t>)? {
            const TY: &'static Ty<'static> = $ty;
            const NULLABLE: bool = true;

            fn load(regs: Words<'_>) -> Result<Self, Trap> {
                Ok($name { addr: nonzero(regs.word(0)?)?, len: regs.word(1)?, $(of: PhantomData::<fn() -> $t>)? })
            }

            fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
                regs.set(0, self.addr.get())?;
                regs.set(1, self.len)
            }

            fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
                Ok($name { addr: nonzero(bytes.word(0)?)?, len: bytes.word(8)?, $(of: PhantomData::<fn() -> $t>)? })
            }

            fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
                bytes.write(0, &self.addr.get())?;
                bytes.write(8, &self.len)
            }

            fn addrs(&self, each: &mut impl FnMut(word)) {
                each(self.addr.get());
            }

            fn reach(types: &mut LibraryTypes) {
                if types.object::<Self>() {
                    types.buffer::<$elem>();
                    <$elem>::reach(types);
                }
            }
        }
    };
}

slice!(
    Str,
    u8,
    &Ty::Struct(&[
        Ty::Addr(&Ty::Named("str", &Ty::Unsized(&Ty::Int(Int::U8)))),
        Ty::Int(Int::U64)
    ])
);
slice!(
    Slice<T>,
    T,
    &Ty::Struct(&[Ty::Addr(&Ty::Unsized(T::POINTEE)), Ty::Int(Int::U64)])
);
slice!(
    SliceMut<T>,
    T,
    &Ty::Struct(&[Ty::Addr(&Ty::Unsized(T::POINTEE)), Ty::Int(Int::U64)])
);

/// Implements `HexType` for a growable handle: `{ buf, cap, len }`, where
/// `buf` may be `EMPTY_BUFFER`, which the collector ignores.
macro_rules! growable {
    ($name:ident$(<$t:ident>)?, $elem:ty, $ty:expr) => {
        impl$(<$t: HexType>)? HexType for $name$(<$t>)? {
            const TY: &'static Ty<'static> = $ty;

            fn load(regs: Words<'_>) -> Result<Self, Trap> {
                Ok($name { buf: regs.word(0)?, cap: regs.word(1)?, len: regs.word(2)?, $(of: PhantomData::<fn() -> $t>)? })
            }

            fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
                regs.set(0, self.buf)?;
                regs.set(1, self.cap)?;
                regs.set(2, self.len)
            }

            fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
                Ok($name { buf: bytes.word(0)?, cap: bytes.word(8)?, len: bytes.word(16)?, $(of: PhantomData::<fn() -> $t>)? })
            }

            fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
                bytes.write(0, &self.buf)?;
                bytes.write(8, &self.cap)?;
                bytes.write(16, &self.len)
            }

            fn addrs(&self, each: &mut impl FnMut(word)) {
                each(self.buf);
            }

            fn reach(types: &mut LibraryTypes) {
                if types.object::<Self>() {
                    types.buffer::<$elem>();
                    <$elem>::reach(types);
                }
            }
        }
    };
}

// `List(T)` is described by its structure, `{ buf: &mut [T], len: int }`,
// since a generic Rust type cannot build the name `List(T)` at compile time.
// `String` is a struct like any other, described by its name, so a `String`
// never passes for a `List(u8)` and its bytes stay valid UTF-8.
growable!(
    HexList<T>,
    T,
    &Ty::Struct(&[
        Ty::Struct(&[Ty::Addr(&Ty::Unsized(T::POINTEE)), Ty::Int(Int::U64)]),
        Ty::Int(Int::I64)
    ])
);
growable!(
    HexString,
    u8,
    &Ty::Named(
        "String",
        &Ty::Struct(&[
            Ty::Struct(&[Ty::Addr(&Ty::Unsized(&Ty::Int(Int::U8))), Ty::Int(Int::U64)]),
            Ty::Int(Int::I64)
        ])
    )
);
