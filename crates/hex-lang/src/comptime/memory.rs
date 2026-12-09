//! The interpreter's memory: a list of objects, each a run of bytes laid
//! out exactly as `layout` lays out its value, so a value has the same
//! bytes at compile time as at run time.
//!
//! An address names an object and a byte offset in it, packed in one word
//! the way a pointer is stored in memory: the object's index plus one in
//! the high 32 bits and the offset in the low 32. Address 0 is no object,
//! which is how `null` and an empty `List`'s missing buffer are written.
//!
//! Every access is checked: one through address 0, to no object, or past
//! the end of its object is refused with a `Fault` instead of reading or
//! writing anything. A program checked and lowered as the compiler does
//! never makes such an access. Each address it holds was made by the
//! machine itself, as the address of an object and an offset inside it
//! (a reference to a place, an `@alloc` or `allocn` object, a loaded
//! constant, a string); a value is never read before it is written (the
//! move check); and `bitcast` keeps each scalar's kind, so no integer
//! becomes an address. Indexes and subslices are checked against their
//! lengths before they are used (`place`, `rvalue`). So a `Fault` is a
//! compiler bug, which the machine stops at with an internal error.

use crate::sema::ty::TyId;

/// An object's position in `Memory::objects`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObjectId(pub u32);

/// A packed address: see the module documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Address(pub u64);

impl Address {
    pub const NULL: Address = Address(0);

    pub fn new(object: ObjectId, offset: u64) -> Address {
        Address(((u64::from(object.0) + 1) << 32) | offset)
    }

    /// The object, or `None` for address 0.
    pub fn object(self) -> Option<ObjectId> {
        match self.0 >> 32 {
            0 => None,
            index => Some(ObjectId((index - 1) as u32)),
        }
    }

    pub fn offset(self) -> u64 {
        self.0 & 0xFFFF_FFFF
    }

    /// The address `bytes` further on in the same object. The offset
    /// stops at the largest one an address holds rather than reaching into
    /// the next object's bits, so an access there is refused as past the
    /// object's end.
    pub fn plus(self, bytes: u64) -> Address {
        let offset = self.offset().saturating_add(bytes).min(0xFFFF_FFFF);
        Address((self.0 & !0xFFFF_FFFF) | offset)
    }
}

/// What an object holds, beyond its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObjectKind {
    /// A local of one call.
    Local,
    /// An object from `@alloc` or a `List` buffer.
    Heap,
    /// A string literal, a constant's value or a `TypeInfo`: never
    /// written after it is built.
    Static,
    /// The vtable of `ty` seen as `any`, which is `any(X)` or the bare
    /// `any` (`mir::vtable`). Its bytes are empty: what it holds lives here
    /// instead.
    Vtable {
        ty: TyId,
        any: TyId,
        words: Box<[crate::mir::vtable::Word]>,
    },
}

/// What the bytes of an object hold, so a constant's result can be
/// followed through the objects it reaches (see `extract`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObjectTy {
    /// One value of this type, at offset 0.
    Value(TyId),
    /// Values of `elem` back to back, after a count word when `header`
    /// is set: a `List` buffer has one, a reflected slice does not.
    Elements { elem: TyId, header: bool },
    /// Bytes that hold no address: a string's text, a scratch object, or
    /// nothing at all.
    Bytes,
}

#[derive(Clone, Debug)]
pub struct Object {
    pub bytes: Vec<u8>,
    pub kind: ObjectKind,
    pub ty: ObjectTy,
}

/// An access `Memory` refused: through address 0, to no object, or past
/// the end of an object (see the module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault;

pub struct Memory {
    objects: Vec<Object>,
    /// What every object made so far costs, apart from those made over:
    /// its bytes and `OBJECT_COST`.
    allocated: u64,
    /// Locals nothing can reach any more, last released first, whose
    /// objects the next locals take over with their bytes' storage.
    released: Vec<ObjectId>,
}

/// What each object costs beyond its bytes. Counting it keeps the number
/// of objects within `MEMORY_LIMIT / OBJECT_COST`, 2^24, so an object's
/// index always fits the 32 bits an address gives it, however many objects
/// of no bytes a program makes.
pub const OBJECT_COST: u64 = 16;

impl Default for Memory {
    /// Memory holding only `EMPTY`.
    fn default() -> Memory {
        let empty = Object {
            bytes: Vec::new(),
            kind: ObjectKind::Static,
            ty: ObjectTy::Bytes,
        };
        Memory {
            objects: vec![empty],
            allocated: OBJECT_COST,
            released: Vec::new(),
        }
    }
}

impl Memory {
    /// A static object with no bytes, made with the memory, whose address
    /// empty slices and strings use: a reference is never 0, which is
    /// `null`.
    pub const EMPTY: ObjectId = ObjectId(0);

    /// A new object of `size` zero bytes, or `None` when what it costs
    /// would go past `MEMORY_LIMIT`. A local takes over a released local's
    /// object when there is one, which costs only the bytes it grows by.
    pub fn alloc(&mut self, size: u64, kind: ObjectKind, ty: ObjectTy) -> Option<ObjectId> {
        let bytes = usize::try_from(size).ok()?;
        if kind == ObjectKind::Local
            && let Some(&id) = self.released.last()
        {
            let old = self.objects[id.0 as usize].bytes.len() as u64;
            let total = (self.allocated - old).checked_add(size)?;
            if total > super::MEMORY_LIMIT {
                return None;
            }
            self.released.pop();
            let object = &mut self.objects[id.0 as usize];
            object.bytes.clear();
            object.bytes.resize(bytes, 0);
            object.ty = ty;
            self.allocated = total;
            return Some(id);
        }
        let total = self.allocated.checked_add(size)?.checked_add(OBJECT_COST)?;
        if total > super::MEMORY_LIMIT {
            return None;
        }
        // Fewer than 2^24 objects, as `OBJECT_COST` says.
        let id = ObjectId(self.objects.len() as u32);
        self.objects.push(Object { bytes: vec![0; bytes], kind, ty });
        self.allocated = total;
        Some(id)
    }

    /// Gives back the local `id`, whose address nothing holds, for a later
    /// local to take over.
    pub fn release(&mut self, id: ObjectId) {
        self.released.push(id);
    }

    /// The object `id`, or `None` when there is no such object.
    pub fn object(&self, id: ObjectId) -> Option<&Object> {
        self.objects.get(id.0 as usize)
    }

    /// The object at `at`, and the range of `len` bytes from it, when the
    /// range lies inside the object.
    fn range(&self, at: Address, len: u64) -> Result<(usize, std::ops::Range<usize>), Fault> {
        let index = at.object().ok_or(Fault)?.0 as usize;
        let object = self.objects.get(index).ok_or(Fault)?;
        let start = usize::try_from(at.offset()).map_err(|_| Fault)?;
        let end = start
            .checked_add(usize::try_from(len).map_err(|_| Fault)?)
            .ok_or(Fault)?;
        match end <= object.bytes.len() {
            true => Ok((index, start..end)),
            false => Err(Fault),
        }
    }

    /// The `len` bytes at `at`. Reading no bytes reads nothing, so needs
    /// no object.
    pub fn read(&self, at: Address, len: u64) -> Result<&[u8], Fault> {
        if len == 0 {
            return Ok(&[]);
        }
        let (index, range) = self.range(at, len)?;
        Ok(&self.objects[index].bytes[range])
    }

    pub fn write(&mut self, at: Address, bytes: &[u8]) -> Result<(), Fault> {
        if bytes.is_empty() {
            return Ok(());
        }
        let (index, range) = self.range(at, bytes.len() as u64)?;
        self.objects[index].bytes[range].copy_from_slice(bytes);
        Ok(())
    }

    /// The little-endian word of `len` bytes, at most 8, at `at`,
    /// zero-extended.
    pub fn read_word(&self, at: Address, len: u64) -> Result<u64, Fault> {
        Ok(word(self.read(at, len.min(8))?))
    }

    pub fn write_word(&mut self, at: Address, len: u64, value: u64) -> Result<(), Fault> {
        let bytes = value.to_le_bytes();
        self.write(at, &bytes[..(len.min(8) as usize)])
    }
}

/// Little-endian bytes as a word, zero-extended: the first 8 of them,
/// which is all of a scalar's.
pub fn word(bytes: &[u8]) -> u64 {
    let len = bytes.len().min(8);
    let mut out = [0u8; 8];
    out[..len].copy_from_slice(&bytes[..len]);
    u64::from_le_bytes(out)
}

/// The low `len` bytes of `value`, little-endian, `len` at most 8: a
/// scalar's bytes.
pub fn bytes_of(value: u64, len: u64) -> Vec<u8> {
    value.to_le_bytes()[..(len.min(8) as usize)].to_vec()
}
