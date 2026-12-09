//! The registers and bytes one value is made of, as a `HexType` sees them.
//!
//! A value's `load` and `store` see its registers through [`Words`] and
//! [`WordsMut`], and its `read` and `write` see its bytes through [`Bytes`]
//! and [`BytesMut`]. Each part of the value is reached at its register or
//! byte offset, as the ABI lays it out (`hex_vm::abi`), and every access is
//! checked: a part that does not lie inside the view is a trap, never a
//! panic. The runtime gives each value exactly its `FORM.words` registers
//! or `FORM.layout.size` bytes, so an implementation that follows its own
//! `TY` never meets one; a hand-written one that does not stops the program
//! instead of the host.

use hex_vm::{Trap, word};

use super::HexType;

/// The trap for a part of a value that does not lie inside its view.
fn outside() -> Trap {
    Trap::MemoryOOB
}

/// The registers a value of `T` takes: none for a value passed in memory,
/// which is never loaded or stored.
const fn words_of<T: HexType>() -> usize {
    match T::FORM.words {
        Some(words) => words as usize,
        None => 0,
    }
}

/// The registers of a value, to read.
#[derive(Clone, Copy, Debug)]
pub struct Words<'a>(&'a [word]);

impl<'a> Words<'a> {
    pub fn new(words: &'a [word]) -> Self {
        Words(words)
    }

    /// Register `at`.
    pub fn word(self, at: usize) -> Result<word, Trap> {
        self.0.get(at).copied().ok_or_else(outside)
    }

    /// The value of `T` in the registers from `at` on.
    pub fn load<T: HexType>(self, at: usize) -> Result<T, Trap> {
        let end = at.checked_add(words_of::<T>()).ok_or_else(outside)?;
        T::load(Words(self.0.get(at..end).ok_or_else(outside)?))
    }
}

/// The registers of a value, to write.
#[derive(Debug)]
pub struct WordsMut<'a>(&'a mut [word]);

impl<'a> WordsMut<'a> {
    pub fn new(words: &'a mut [word]) -> Self {
        WordsMut(words)
    }

    /// Sets register `at` to `value`.
    pub fn set(&mut self, at: usize, value: word) -> Result<(), Trap> {
        *self.0.get_mut(at).ok_or_else(outside)? = value;
        Ok(())
    }

    /// Stores `value` of `T` in the registers from `at` on.
    pub fn store<T: HexType>(&mut self, at: usize, value: &T) -> Result<(), Trap> {
        let end = at.checked_add(words_of::<T>()).ok_or_else(outside)?;
        value.store(WordsMut(self.0.get_mut(at..end).ok_or_else(outside)?))
    }
}

/// The bytes of a value, to read.
#[derive(Clone, Copy, Debug)]
pub struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Bytes(bytes)
    }

    /// The `N` bytes at `at`.
    pub fn array<const N: usize>(self, at: usize) -> Result<[u8; N], Trap> {
        let bytes = self.0.get(at..).and_then(|rest| rest.first_chunk::<N>());
        bytes.copied().ok_or_else(outside)
    }

    /// The little-endian word at `at`.
    pub fn word(self, at: usize) -> Result<word, Trap> {
        self.array(at).map(u64::from_le_bytes)
    }

    /// The value of `T` in the bytes from `at` on.
    pub fn read<T: HexType>(self, at: usize) -> Result<T, Trap> {
        let end = at.checked_add(T::FORM.layout.size as usize).ok_or_else(outside)?;
        T::read(Bytes(self.0.get(at..end).ok_or_else(outside)?))
    }
}

/// The bytes of a value, to write.
#[derive(Debug)]
pub struct BytesMut<'a>(&'a mut [u8]);

impl<'a> BytesMut<'a> {
    pub fn new(bytes: &'a mut [u8]) -> Self {
        BytesMut(bytes)
    }

    /// Writes `bytes` at `at`.
    pub fn put(&mut self, at: usize, bytes: &[u8]) -> Result<(), Trap> {
        let end = at.checked_add(bytes.len()).ok_or_else(outside)?;
        self.0.get_mut(at..end).ok_or_else(outside)?.copy_from_slice(bytes);
        Ok(())
    }

    /// Writes `value` of `T` in the bytes from `at` on.
    pub fn write<T: HexType>(&mut self, at: usize, value: &T) -> Result<(), Trap> {
        let end = at.checked_add(T::FORM.layout.size as usize).ok_or_else(outside)?;
        value.write(BytesMut(self.0.get_mut(at..end).ok_or_else(outside)?))
    }
}
