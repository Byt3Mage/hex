//! Units as bytes: what a library file keeps of a compiled package.
//! [`Unit::encode`] writes a unit; [`Unit::decode`] reads one back and
//! checks that the bytes are a whole unit, though not that its module is
//! valid code, which verification checks when it is linked. The writer and
//! reader here also write and read library files (`library`).
//!
//! Every number is little-endian. A string is its length as a `u32` and its
//! UTF-8 bytes; a list is its length as a `u32` and its items.
//!
//! ```text
//! unit:        [magic "HXUN"][version: u16] module shapes [sites: u32*] [resources: str*]
//!              [type ids: (u64, str)*]
//! module:      [name: str] [instructions: u32*] [functions] [imports] [exports] [syscalls]
//!              [data: u8*] [relocations]
//! function:    [kind: u8 = 0 bytecode, 1 import] [entry_pc: u64 | import: u16]
//!              [narg: u8] [nret: u8] [nreg: u8]
//! import:      [module: str] [name: str] [sig: u64]
//! export:      [name: str] [function: u16] [sig: u64]
//! syscall:     [name: str] [sig: u64] [narg: u8] [nret: u8]
//! relocation:  [offset: u32] [kind: u8 = 0 data, 1 function] [offset: u32 | function: u16]
//! shape:       [kind: u8 = 0 leaf, 1 struct, 2 array]
//!              struct: [size: u64] [pointers: u64*] [unions: ([tag: u64] [payload: u64] [variants: u16*])*]
//!                      [arrays: ([offset: u64] [count: u64] [stride: u64] [elem: u16])*]
//!              array:  [elem: u16] [stride: u64]
//! ```

use alloc::{boxed::Box, string::String, vec::Vec};

use hex_vm::{RelocTarget, Relocation};

use crate::{
    module::{ExportBuf, FnKind, FunctionBuf, ImportBuf, ModuleBuf, SyscallBuf},
    shape::{ArrayShape, Shape, ShapeId, UnionShape},
    unit::Unit,
};

/// The first bytes of an encoded unit.
const MAGIC: &[u8; 4] = b"HXUN";

/// The version of the encoding, which changes whenever its layout does.
pub const VERSION: u16 = 3;

/// Why bytes are not an encoded unit or library file.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DecodeError {
    /// The bytes do not start as the format named does.
    #[error("the bytes are not an encoded {0}")]
    Magic(&'static str),
    /// The bytes are in another version of the format.
    #[error("the bytes are encoded in version {found}, not {supported}")]
    Version { found: u16, supported: u16 },
    #[error("the bytes end early")]
    Truncated,
    #[error("the bytes go on past their end")]
    Trailing,
    #[error("the bytes hold text that is not UTF-8")]
    Text,
    #[error("the bytes hold an unknown kind {kind} of {what}")]
    Kind { what: &'static str, kind: u8 },
    #[error("the bytes hold a code address past what this machine can address")]
    Address,
}

/// Why a unit cannot be written as bytes.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EncodeError {
    #[error("a list or string holds 2^32 items or more, more than the format records")]
    TooLong,
}

impl Unit {
    /// The unit as bytes, or `EncodeError::TooLong` when a list or string
    /// is too long for the format.
    pub fn encode(&self) -> Result<Vec<u8>, EncodeError> {
        let mut w = Writer::default();
        w.bytes.extend_from_slice(MAGIC);
        w.u16(VERSION);
        w.unit(self);
        w.finish()
    }

    /// The unit `bytes` encode.
    pub fn decode(bytes: &[u8]) -> Result<Unit, DecodeError> {
        let mut r = Reader::new(bytes);
        r.magic(MAGIC, "unit")?;
        r.version(VERSION)?;
        let unit = r.unit()?;
        r.end()?;
        Ok(unit)
    }
}

/// Bytes being written.
#[derive(Default)]
pub(crate) struct Writer {
    pub(crate) bytes: Vec<u8>,
    /// Whether a length did not fit its `u32`; the bytes are then not
    /// given out.
    too_long: bool,
}

impl Writer {
    pub(crate) fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub(crate) fn u16(&mut self, value: u16) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    /// A length, which every list and string of a unit fits in 32 bits.
    fn len(&mut self, len: usize) {
        let len = u32::try_from(len).unwrap_or_else(|_| {
            self.too_long = true;
            0
        });
        self.u32(len);
    }

    /// The bytes written, unless a length did not fit.
    pub(crate) fn finish(self) -> Result<Vec<u8>, EncodeError> {
        match self.too_long {
            true => Err(EncodeError::TooLong),
            false => Ok(self.bytes),
        }
    }

    pub(crate) fn str(&mut self, text: &str) {
        self.len(text.len());
        self.bytes.extend_from_slice(text.as_bytes());
    }

    pub(crate) fn list<T>(&mut self, items: &[T], mut item: impl FnMut(&mut Writer, &T)) {
        self.len(items.len());
        for value in items {
            item(self, value);
        }
    }

    pub(crate) fn u128(&mut self, value: u128) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn unit(&mut self, unit: &Unit) {
        self.module(&unit.module);
        self.list(&unit.shapes, Writer::shape);
        self.list(&unit.shape_sites, |w, &site| w.u32(site));
        self.list(&unit.resources, |w, path| w.str(path));
        self.list(&unit.type_ids, |w, (id, name)| {
            w.u64(*id);
            w.str(name);
        });
    }

    fn module(&mut self, module: &ModuleBuf) {
        self.str(&module.name);
        self.list(&module.instructions, |w, &instruction| w.u32(instruction));
        self.list(&module.functions, Writer::function);
        self.list(&module.imports, |w, import| {
            w.str(&import.module);
            w.str(&import.name);
            w.u64(import.sig);
        });
        self.list(&module.exports, |w, export| {
            w.str(&export.name);
            w.u16(export.function);
            w.u64(export.sig);
        });
        self.list(&module.syscalls, |w, syscall| {
            w.str(&syscall.name);
            w.u64(syscall.sig);
            w.u8(syscall.narg);
            w.u8(syscall.nret);
        });
        self.list(&module.data, |w, &byte| w.u8(byte));
        self.list(&module.relocations, |w, relocation| {
            w.u32(relocation.offset);
            match relocation.target {
                RelocTarget::Data { offset } => {
                    w.u8(0);
                    w.u32(offset);
                }
                RelocTarget::Function { function } => {
                    w.u8(1);
                    w.u16(function);
                }
            }
        });
    }

    fn function(&mut self, function: &FunctionBuf) {
        match function.kind {
            FnKind::Bytecode { entry_pc } => {
                self.u8(0);
                self.u64(entry_pc as u64);
            }
            FnKind::Import { import } => {
                self.u8(1);
                self.u16(import);
            }
        }
        self.u8(function.narg);
        self.u8(function.nret);
        self.u8(function.nreg);
    }

    fn shape(&mut self, shape: &Shape) {
        match shape {
            Shape::Leaf => self.u8(0),
            Shape::Struct { size, pointers, unions, arrays } => {
                self.u8(1);
                self.u64(*size);
                self.list(pointers, |w, &offset| w.u64(offset));
                self.list(unions, |w, union| {
                    w.u64(union.tag);
                    w.u64(union.payload);
                    w.list(&union.variants, |w, variant| w.u16(variant.0));
                });
                self.list(arrays, |w, array| {
                    w.u64(array.offset);
                    w.u64(array.count);
                    w.u64(array.stride);
                    w.u16(array.elem.0);
                });
            }
            Shape::Array { elem, stride } => {
                self.u8(2);
                self.u16(elem.0);
                self.u64(*stride);
            }
        }
    }
}

/// Bytes being read, from `at`.
pub(crate) struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> Reader<'b> {
    pub(crate) fn new(bytes: &'b [u8]) -> Reader<'b> {
        Reader { bytes, at: 0 }
    }

    /// Reads `magic`, the first bytes of the format `what`.
    pub(crate) fn magic(&mut self, magic: &[u8; 4], what: &'static str) -> Result<(), DecodeError> {
        match self.take(magic.len()) {
            Ok(found) if found == magic => Ok(()),
            _ => Err(DecodeError::Magic(what)),
        }
    }

    /// Reads the format's version, which must be `supported`.
    pub(crate) fn version(&mut self, supported: u16) -> Result<(), DecodeError> {
        let found = self.u16()?;
        match found == supported {
            true => Ok(()),
            false => Err(DecodeError::Version { found, supported }),
        }
    }

    /// Checks that every byte was read.
    pub(crate) fn end(&self) -> Result<(), DecodeError> {
        match self.at == self.bytes.len() {
            true => Ok(()),
            false => Err(DecodeError::Trailing),
        }
    }

    pub(crate) fn u128(&mut self) -> Result<u128, DecodeError> {
        Ok(u128::from_le_bytes(self.array()?))
    }

    pub(crate) fn unit(&mut self) -> Result<Unit, DecodeError> {
        Ok(Unit {
            module: self.module()?,
            shapes: self.list(Reader::shape)?,
            shape_sites: self.list(Reader::u32)?,
            resources: self.list(Reader::str)?,
            type_ids: self.list(|r| Ok((r.u64()?, r.str()?)))?,
        })
    }

    fn take(&mut self, count: usize) -> Result<&'b [u8], DecodeError> {
        let end = self.at.checked_add(count).ok_or(DecodeError::Truncated)?;
        let taken = self.bytes.get(self.at..end).ok_or(DecodeError::Truncated)?;
        self.at = end;
        Ok(taken)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        Ok(self.take(N)?.try_into().expect("`take` gives `N` bytes"))
    }

    pub(crate) fn u8(&mut self) -> Result<u8, DecodeError> {
        Ok(self.array::<1>()?[0])
    }

    pub(crate) fn u16(&mut self) -> Result<u16, DecodeError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    pub(crate) fn u32(&mut self) -> Result<u32, DecodeError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, DecodeError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub(crate) fn str(&mut self) -> Result<String, DecodeError> {
        let len = self.u32()? as usize;
        let bytes = self.take(len)?;
        core::str::from_utf8(bytes)
            .map(String::from)
            .map_err(|_| DecodeError::Text)
    }

    /// A list of items read by `item`. Its length is not trusted to
    /// reserve room: each item reads at least one byte, so a length past
    /// the bytes left fails as truncated before anything is allocated.
    pub(crate) fn list<T>(
        &mut self,
        mut item: impl FnMut(&mut Reader<'b>) -> Result<T, DecodeError>,
    ) -> Result<Vec<T>, DecodeError> {
        let len = self.u32()? as usize;
        if len > (self.bytes.len() - self.at) {
            return Err(DecodeError::Truncated);
        }
        let mut items = Vec::with_capacity(len);
        for _ in 0..len {
            items.push(item(self)?);
        }
        Ok(items)
    }

    fn module(&mut self) -> Result<ModuleBuf, DecodeError> {
        Ok(ModuleBuf {
            name: self.str()?,
            instructions: self.list(Reader::u32)?,
            functions: self.list(Reader::function)?,
            imports: self.list(|r| Ok(ImportBuf { module: r.str()?, name: r.str()?, sig: r.u64()? }))?,
            exports: self.list(|r| Ok(ExportBuf { name: r.str()?, function: r.u16()?, sig: r.u64()? }))?,
            syscalls: self.list(|r| {
                Ok(SyscallBuf {
                    name: r.str()?,
                    sig: r.u64()?,
                    narg: r.u8()?,
                    nret: r.u8()?,
                })
            })?,
            data: self.list(Reader::u8)?,
            relocations: self.list(|r| {
                let offset = r.u32()?;
                let target = match r.u8()? {
                    0 => RelocTarget::Data { offset: r.u32()? },
                    1 => RelocTarget::Function { function: r.u16()? },
                    kind => return Err(DecodeError::Kind { what: "relocation", kind }),
                };
                Ok(Relocation { offset, target })
            })?,
        })
    }

    fn function(&mut self) -> Result<FunctionBuf, DecodeError> {
        let kind = match self.u8()? {
            0 => FnKind::Bytecode {
                entry_pc: usize::try_from(self.u64()?).map_err(|_| DecodeError::Address)?,
            },
            1 => FnKind::Import { import: self.u16()? },
            kind => return Err(DecodeError::Kind { what: "function", kind }),
        };
        Ok(FunctionBuf {
            kind,
            narg: self.u8()?,
            nret: self.u8()?,
            nreg: self.u8()?,
        })
    }

    fn shape(&mut self) -> Result<Shape, DecodeError> {
        Ok(match self.u8()? {
            0 => Shape::Leaf,
            1 => {
                let size = self.u64()?;
                let pointers: Vec<u64> = self.list(Reader::u64)?;
                let unions: Vec<UnionShape> = self.list(|r| {
                    let tag = r.u64()?;
                    let payload = r.u64()?;
                    let variants: Vec<ShapeId> = r.list(|r| Ok(ShapeId(r.u16()?)))?;
                    Ok(UnionShape {
                        tag,
                        payload,
                        variants: variants.into_boxed_slice(),
                    })
                })?;
                let arrays: Vec<ArrayShape> = self.list(|r| {
                    Ok(ArrayShape {
                        offset: r.u64()?,
                        count: r.u64()?,
                        stride: r.u64()?,
                        elem: ShapeId(r.u16()?),
                    })
                })?;
                Shape::Struct {
                    size,
                    pointers: pointers.into_boxed_slice(),
                    unions: Box::from(unions),
                    arrays: Box::from(arrays),
                }
            }
            2 => Shape::Array { elem: ShapeId(self.u16()?), stride: self.u64()? },
            kind => return Err(DecodeError::Kind { what: "shape", kind }),
        })
    }
}
