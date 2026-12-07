//! The interpreter's memory: a list of objects, each a run of bytes laid
//! out exactly as `layout` lays out its value, so a value has the same
//! bytes at compile time as at run time.
//!
//! An address names an object and a byte offset in it, packed in one word
//! the way a pointer is stored in memory: the object's index plus one in
//! the high 32 bits and the offset in the low 32. Address 0 is no object,
//! which is how `null` and an empty `List`'s missing buffer are written.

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

    /// The address `bytes` further on in the same object.
    pub fn plus(self, bytes: u64) -> Address {
        Address(self.0 + bytes)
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

#[derive(Default)]
pub struct Memory {
    objects: Vec<Object>,
    /// The bytes of every object made so far, apart from those made over.
    allocated: u64,
    /// Locals nothing can reach any more, last released first, whose
    /// objects the next locals take over with their bytes' storage.
    released: Vec<ObjectId>,
}

impl Memory {
    /// A new object of `size` zero bytes. A local takes over a released
    /// local's object when there is one.
    pub fn alloc(&mut self, size: u64, kind: ObjectKind, ty: ObjectTy) -> ObjectId {
        if kind == ObjectKind::Local
            && let Some(id) = self.released.pop()
        {
            let object = &mut self.objects[id.0 as usize];
            object.bytes.clear();
            object.bytes.resize(size as usize, 0);
            object.ty = ty;
            return id;
        }
        let id = ObjectId(u32::try_from(self.objects.len()).expect("fewer than 2^32 objects"));
        self.objects.push(Object { bytes: vec![0; size as usize], kind, ty });
        self.allocated += size;
        id
    }

    /// Gives back the local `id`, whose address nothing holds, for a later
    /// local to take over.
    pub fn release(&mut self, id: ObjectId) {
        debug_assert_eq!(
            self.objects[id.0 as usize].kind,
            ObjectKind::Local,
            "only locals are released"
        );
        self.released.push(id);
    }

    /// Whether `size` more bytes stay within `MEMORY_LIMIT`. Objects whose
    /// size a program chooses, the buffers of `allocn`, are made only when
    /// they do; the others are as large as a type.
    pub fn has_room(&self, size: u64) -> bool {
        self.allocated.saturating_add(size) <= super::MEMORY_LIMIT
    }

    pub fn object(&self, id: ObjectId) -> &Object {
        &self.objects[id.0 as usize]
    }

    /// The `len` bytes at `at`. MIR only reads inside the objects it
    /// reaches, so an access outside one is a compiler bug.
    pub fn read(&self, at: Address, len: u64) -> &[u8] {
        if len == 0 {
            return &[];
        }
        let object = at.object().expect("a read through a null address");
        let start = at.offset() as usize;
        &self.objects[object.0 as usize].bytes[start..(start + (len as usize))]
    }

    pub fn write(&mut self, at: Address, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        let object = at.object().expect("a write through a null address");
        let start = at.offset() as usize;
        self.objects[object.0 as usize].bytes[start..(start + bytes.len())].copy_from_slice(bytes);
    }

    /// The little-endian word of `len` bytes at `at`, zero-extended.
    pub fn read_word(&self, at: Address, len: u64) -> u64 {
        word(self.read(at, len))
    }

    pub fn write_word(&mut self, at: Address, len: u64, value: u64) {
        let bytes = value.to_le_bytes();
        self.write(at, &bytes[..(len as usize)]);
    }
}

/// Little-endian bytes as a word, zero-extended.
pub fn word(bytes: &[u8]) -> u64 {
    let mut out = [0u8; 8];
    out[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(out)
}

/// The low `len` bytes of `value`, little-endian.
pub fn bytes_of(value: u64, len: u64) -> Vec<u8> {
    value.to_le_bytes()[..(len as usize)].to_vec()
}
