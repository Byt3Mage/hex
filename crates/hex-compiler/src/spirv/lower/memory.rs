//! Reads, writes, and copies. A copy between two variables goes leaf by leaf, and one from or to
//! what has addresses goes part by part, as the type is laid out there.

use hex_syntax::{index::Idx, symbol::Symbol};

use super::{Constant, Field, Lower, Lowering, ObjectId, Pointer, Root, Shape, Spot, Which};
use crate::{
    eval::{DataId, info::Form},
    mir::{ConstKind, Operand},
    spirv::{
        module::{Id, Outside, SHARED, Ty, capability, decoration, op, storage},
        shape::{Int, Kind, Leaf, Told},
    },
    types::ty::{TyId, TyKind},
};

/// What is said of each access of memory of the GPU, beside `SHARED`: how it is aligned
const ALIGNED: u32 = 0x2;

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // Operands

    /// Writes the operand, of the type `ty`, to `to`.
    pub(super) fn put(&mut self, ty: TyId, from: Operand, to: Spot) -> Lowering<()> {
        let shape = self.shape(ty)?;
        if shape.leaves.is_empty() {
            return Ok(());
        }
        match from {
            Operand::Copy(place) | Operand::Move(place) => {
                let from = self.place(place)?.spot;
                self.copy(ty, from, to)
            }
            Operand::Const(_) => match shape.kind() {
                Some(Kind::Pointer) => {
                    let pointer = self.pointer_of(from)?;
                    self.write_pointer(to, pointer)
                }
                Some(kind) => {
                    let (number, _) = self.number_of(from)?;
                    self.write_number(to, kind, number)
                }
                None => {
                    let from = self.constant_spot(from)?;
                    self.copy(ty, from, to)
                }
            },
        }
    }

    /// Where the operand is. A number or a pointer that is a constant is nowhere.
    pub(super) fn spot_of(&mut self, from: Operand) -> Lowering<Spot> {
        match from {
            Operand::Copy(place) | Operand::Move(place) => Ok(self.place(place)?.spot),
            Operand::Const(_) => self.constant_spot(from),
        }
    }

    fn constant_spot(&mut self, from: Operand) -> Lowering<Spot> {
        let Operand::Const(slot) = from else { return self.mistake("a constant") };
        let ty = self.operand_ty(from);
        match self.whole.data[slot.index()] {
            Some(data) => self.data_spot(data, ty, 0),
            None => self.mistake("a constant that is no data"),
        }
    }

    /// The number that the operand is, and its kind
    pub(super) fn number_of(&mut self, from: Operand) -> Lowering<(Id, Kind)> {
        let ty = self.operand_ty(from);
        let kind = self.kind(ty)?;
        let Operand::Const(slot) = from else {
            let from = self.spot_of(from)?;
            let number = match self.shape(ty)?.info.form {
                Form::Union(_) => self.read_tag(ty, from)?,
                _ => self.read_number(kind, from)?,
            };
            return Ok((number, kind));
        };
        let own = self.whole.body.tables[slot];
        let bits = match own.kind {
            ConstKind::Int(value) => value as u64,
            ConstKind::Float(bits) if kind == Kind::Float(Ty::F32) => (f64::from_bits(bits) as f32).to_bits().into(),
            ConstKind::Float(bits) => bits,
            ConstKind::TypeId(ty) => self.db.type_id(ty),
            ConstKind::Type(ty) => ty.to_bits(),
            _ => {
                let from = self.constant_spot(from)?;
                return Ok((self.read_number(kind, from)?, kind));
            }
        };
        Ok((self.number(kind, bits), kind))
    }

    /// A number that is known
    pub(super) fn number(&mut self, kind: Kind, bits: u64) -> Id {
        let bits = match kind {
            Kind::Int(int) => int.kept(bits),
            _ => bits,
        };
        self.module.number(self.ty_of(kind), bits)
    }

    /// The pointer that the operand is
    pub(super) fn pointer_of(&mut self, from: Operand) -> Lowering<Pointer> {
        let ty = self.operand_ty(from);
        let Operand::Const(slot) = from else {
            let from = self.spot_of(from)?;
            return self.read_pointer(ty, from);
        };
        match self.whole.body.tables[slot].kind {
            ConstKind::Str(text) => {
                let len = self.db.text(text).len() as u32;
                self.text(text, len, len)
            }
            ConstKind::CStr(text) => {
                let len = self.db.text(text).len() as u32;
                self.text(text, len + 1, len + 1)
            }
            ConstKind::Item { by_ref: true, .. } | ConstKind::Computed { by_ref: true, .. } => {
                let (Some(data), Some(to)) = (self.whole.data[slot.index()], self.pointee(ty)) else {
                    return self.mistake("a reference to a constant without a value");
                };
                let spot = self.data_spot(data, to, 0)?;
                self.pointer(spot, None)
            }
            _ => {
                let from = self.constant_spot(from)?;
                self.read_pointer(ty, from)
            }
        }
    }

    // ---------------------------------------------------------------------
    // Data that is known

    /// A pointer to `text`, with a zero after it when `size` counts one more
    pub(super) fn text(&mut self, text: Symbol, size: u32, len: u32) -> Lowering<Pointer> {
        let len = self.u32(len);
        if size == 0 {
            return Ok(Pointer { root: Root::Nothing, at: len, len: Some(len) });
        }
        let byte = self.byte_ty();
        let own = self.db.text(text).len() as u32;
        let (id, start, is_new) = self.among_constants(Constant::Text(text, size > own), byte, size)?;
        if is_new {
            let bytes: Vec<u64> = self.db.text(text).bytes().map(u64::from).collect();
            self.set_values(id, 0, start, &bytes);
        }
        let at = self.u32(start);
        self.pointer(Spot::Object { id, leaf: 0, at }, Some(len))
    }

    /// The object with all constants of the type `ty`, where `constant` begins in it, and whether it
    /// was put there now, with zeros in its `count` places.
    fn among_constants(&mut self, constant: Constant, ty: TyId, count: u32) -> Lowering<(ObjectId, u32, bool)> {
        let id = self.object(Which::Constants, ty, 0)?;
        if let Some(&start) = self.starts.get(&(constant, ty)) {
            return Ok((id, start, false));
        }
        let object = &mut self.objects[id.0 as usize];
        object.storage = storage::PRIVATE;
        let start = object.count;
        object.count += count;
        let leaves = &object.shape.leaves;
        let values = object.values.get_or_insert_with(|| vec![Vec::new(); leaves.len()]);
        for (values, leaf) in values.iter_mut().zip(leaves) {
            values.resize((object.count * leaf.count) as usize, 0);
        }
        self.starts.insert((constant, ty), start);
        // A variable that is there already is too small.
        self.facts.changed = true;
        Ok((id, start, true))
    }

    /// Writes the numbers in `leaf` of the constant that begins at `start`.
    fn set_values(&mut self, id: ObjectId, leaf: usize, start: u32, values: &[u64]) {
        let object = &mut self.objects[id.0 as usize];
        let first = (start * object.shape.leaves[leaf].count) as usize;
        if let Some(all) = &mut object.values {
            all[leaf][first..(first + values.len())].copy_from_slice(values);
        }
    }

    pub(super) fn byte_ty(&mut self) -> TyId {
        self.db.types.intern(TyKind::Int { signed: false, bits: 8 })
    }

    /// The `T` that is `at` bytes from the start of `data`, for the type `ty`. All of the data is
    /// taken for an array of these.
    pub(super) fn data_spot(&mut self, data: DataId, ty: TyId, at: u64) -> Lowering<Spot> {
        let shape = self.shape(ty)?;
        if shape.leaves.is_empty() {
            return Ok(Spot::Nowhere);
        }
        let (size, all) = (shape.info.size, self.db.data(data).bytes().len() as u64);
        if !at.is_multiple_of(size) {
            return self.wrong("a shader cannot have a pointer into a constant as one to another type");
        }
        let count = (all / size) as u32;
        let (id, start, is_new) = self.among_constants(Constant::Data(data), ty, count)?;
        if is_new {
            let mut values = vec![Vec::new(); shape.leaves.len()];
            for index in 0..u64::from(count) {
                self.data_values(id, data, ty, index * size, 0, &mut values)?;
            }
            for (leaf, values) in values.iter().enumerate() {
                self.set_values(id, leaf, start, values);
            }
        }
        let at = self.u32(start + ((at / size) as u32));
        Ok(Spot::Object { id, leaf: 0, at })
    }

    /// Adds the numbers of the value of the type `ty` at `at` in `data` to `values`, from the leaf
    /// `first` on. What has no value there is 0.
    fn data_values(
        &mut self,
        id: ObjectId,
        data: DataId,
        ty: TyId,
        at: u64,
        first: u32,
        values: &mut [Vec<u64>],
    ) -> Lowering<()> {
        let shape = self.shape(ty)?;
        let number =
            |this: &Self, at: u64, bytes: u64| this.db.data(data).number(at as usize, bytes as usize).unwrap_or(0);
        if let Some(kind) = shape.kind() {
            let bits = match kind {
                Kind::Pointer => {
                    let to = self.pointee(ty);
                    let Some(to) = to else { return self.mistake("what a pointer leads to") };
                    let to = match self.shape(to)?.info.form {
                        Form::Slice(ref elem) => elem.ty,
                        Form::Str => self.byte_ty(),
                        _ => to,
                    };
                    let (spot, len) = self.db.behind(crate::eval::Spot::from(data).plus(at));
                    if let Form::Wide(_) = shape.info.form {
                        values[(first + 1) as usize].push(len);
                    }
                    match spot.place() {
                        Some((to_data, at)) => match self.data_spot(to_data, to, at)? {
                            Spot::Object { id: to, leaf, at } => {
                                self.lead(id, first, Root::Object(to, leaf))?;
                                self.module.known(at).unwrap_or(0)
                            }
                            _ => 0,
                        },
                        None => 0,
                    }
                }
                Kind::Int(int) => int.kept(number(self, at, int.bytes)),
                Kind::Bool => number(self, at, 1),
                Kind::Float(ty) => number(self, at, ty.bytes().into()),
            };
            values[first as usize].push(bits);
            return Ok(());
        }
        match &shape.info.form {
            Form::Array { elem, len } | Form::Vector { lane: elem, len } => {
                for index in 0..*len {
                    self.data_values(id, data, elem.ty, at + (index * elem.size), first, values)?;
                }
            }
            Form::Packed(bits) => {
                let whole = number(self, at, shape.info.size);
                for ((&held, &part), bits) in shape.held.iter().zip(&shape.parts).zip(bits) {
                    if let Kind::Int(int) = self.kind(held)? {
                        let own = Int { bits: bits.width, ..int };
                        values[(first + part) as usize].push(own.kept(whole >> bits.from));
                    } else {
                        values[(first + part) as usize].push((whole >> bits.from) & 1);
                    }
                }
            }
            Form::Union(tags) => {
                let tag = Shape::tag(tags);
                match shape.told(tags) {
                    Told::Never => {}
                    Told::Stored(own) => values[first as usize].push(tag.kept(number(self, at, own.bytes))),
                    Told::Unused { offset, bytes, none } => {
                        // Null in data is a pointer, and it has no number.
                        let held = self.db.data(data).number((at + offset) as usize, bytes as usize);
                        let index = if held == Some(none) { tags.none } else { tags.some };
                        values[first as usize].push(tag.kept(tags.values[index as usize]));
                    }
                }
                self.data_parts(id, data, ty, at, first, values)?;
            }
            _ => self.data_parts(id, data, ty, at, first, values)?,
        }
        Ok(())
    }

    fn data_parts(
        &mut self,
        id: ObjectId,
        data: DataId,
        ty: TyId,
        at: u64,
        first: u32,
        values: &mut [Vec<u64>],
    ) -> Lowering<()> {
        let shape = self.shape(ty)?;
        for (index, (&held, &part)) in shape.held.iter().zip(&shape.parts).enumerate() {
            let at = at + shape.info.offset(index as u32);
            self.data_values(id, data, held, at, first + part, values)?;
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Variables

    /// The variable for `leaf` of an object
    fn variable(&mut self, id: ObjectId, leaf: u32) -> Id {
        let object = &self.objects[id.0 as usize];
        if let Some(known) = object.variables[leaf as usize] {
            return known;
        }
        let Leaf { kind, count } = object.shape.leaves[leaf as usize];
        let (count, storage, is_vector) = (count * object.count, object.storage, object.is_vector);
        let values = object.values.as_ref().map(|values| values[leaf as usize].clone());
        let root = object.roots[leaf as usize];
        let decorations = object.decorations.clone();
        let ty = match (kind, root) {
            (Kind::Pointer, Root::Memory) => Ty::U64,
            _ => self.ty_of(kind),
        };
        let whole = match (count, is_vector) {
            (1, _) => self.module.ty(ty),
            (_, true) => self.module.vector(ty, count),
            (_, false) => self.module.array(ty, count),
        };
        let outside = self
            .outside_of
            .get(&id)
            .map(|&(name, ty)| Outside { name, storage, ty, leaf });
        let known = outside.and_then(|outside| self.module.outside.get(&outside).copied());
        let made = if storage == storage::FUNCTION {
            self.new_variable(whole)
        } else if let Some(known) = known {
            // Another phase has it, too.
            self.interface.push(known);
            known
        } else if self.objects[id.0 as usize].is_zero {
            let zeros = self.module.zeros(whole);
            let made = self.module.variable(storage, whole, Some(zeros));
            self.interface.push(made);
            made
        } else if let (storage::INPUT, [(decoration::BUILT_IN, number)]) = (storage, &decorations[..])
            && let [number] = number[..]
        {
            let made = self.module.built_in(number, whole);
            self.interface.push(made);
            made
        } else {
            let value = values.map(|values| {
                let parts: Vec<Id> = values.iter().map(|&bits| self.module.number(ty, bits)).collect();
                match parts[..] {
                    [one] => one,
                    _ => self.module.composite(whole, &parts),
                }
            });
            let made = self.module.variable(storage, whole, value);
            self.interface.push(made);
            for (number, operands) in decorations.iter() {
                self.module.decorate(made, *number, operands);
            }
            made
        };
        self.module.outside.extend(outside.map(|outside| (outside, made)));
        self.objects[id.0 as usize].variables[leaf as usize] = Some(made);
        made
    }

    /// The pointer to the number `index` of those that `leaf` has
    pub(super) fn leaf_at(&mut self, id: ObjectId, leaf: u32, index: Id) -> Id {
        let variable = self.variable(id, leaf);
        let object = &self.objects[id.0 as usize];
        let (Leaf { kind, count }, storage) = (object.shape.leaves[leaf as usize], object.storage);
        if (count * object.count) == 1 {
            return variable;
        }
        let ty = match (kind, object.roots[leaf as usize]) {
            (Kind::Pointer, Root::Memory) => Ty::U64,
            _ => self.ty_of(kind),
        };
        let ty = self.module.ty(ty);
        let pointer = self.module.pointer(storage, ty);
        self.make_of(op::ACCESS_CHAIN, pointer, &[variable, index])
    }

    fn read_leaf(&mut self, id: ObjectId, leaf: u32, index: Id) -> Id {
        let object = &self.objects[id.0 as usize];
        let kind = object.shape.leaves[leaf as usize].kind;
        let ty = match (kind, object.roots[leaf as usize]) {
            (Kind::Pointer, Root::Memory) => Ty::U64,
            _ => self.ty_of(kind),
        };
        let known = match &object.values {
            Some(values) => {
                let values = &values[leaf as usize];
                let index = if values.len() == 1 { Some(0) } else { self.module.known(index) };
                index.and_then(|index| values.get(index as usize)).copied()
            }
            None => self.constants.get(&(id, leaf)).copied(),
        };
        if let Some(bits) = known {
            return self.module.number(ty, bits);
        }
        if object.storage == storage::WORKGROUP {
            let pointer = self.leaf_at(id, leaf, index);
            return self.load_shared(ty, pointer, SHARED, None);
        }
        let key = self.key(id, leaf, index);
        if let Some(&held) = key.and_then(|key| self.held.get(&key)) {
            return held;
        }
        let pointer = self.leaf_at(id, leaf, index);
        let value = self.make(op::LOAD, ty, &[pointer]);
        self.held.extend(key.map(|key| (key, value)));
        value
    }

    /// The variable of a leaf and the index in it, if that is known
    fn key(&mut self, id: ObjectId, leaf: u32, index: Id) -> Option<(Id, u64)> {
        let variable = self.variable(id, leaf);
        let object = &self.objects[id.0 as usize];
        match object.shape.leaves[leaf as usize].count * object.count {
            1 => Some((variable, 0)),
            _ => self.module.known(index).map(|index| (variable, index)),
        }
    }

    fn write_leaf(&mut self, id: ObjectId, leaf: u32, index: Id, value: Id) {
        let object = &self.objects[id.0 as usize];
        let count = object.shape.leaves[leaf as usize].count * object.count;
        if self.objects[id.0 as usize].is_fixed
            && let Some(copied) = &mut self.copied
        {
            copied.push(id);
        }
        if (count == 1)
            && self.objects[id.0 as usize].is_fixed
            && let Some(bits) = self.module.known(value)
        {
            self.constants.insert((id, leaf), bits);
        }
        if self.objects[id.0 as usize].storage == storage::OUTPUT {
            self.leave();
        }
        let pointer = self.leaf_at(id, leaf, index);
        if self.objects[id.0 as usize].storage == storage::WORKGROUP {
            // Others see it in the next phase, which does not begin when a check failed.
            self.act(op::STORE, &[pointer.0, value.0, SHARED]);
            return;
        }
        self.act(op::STORE, &[pointer.0, value.0]);
        match self.key(id, leaf, index) {
            Some(key) => _ = self.held.insert(key, value),
            None => {
                let variable = self.variable(id, leaf);
                self.held.retain(|&(own, _), _| own != variable);
            }
        }
    }

    // ---------------------------------------------------------------------
    // Numbers

    /// The number at `from`, of this kind
    pub(super) fn read_number(&mut self, kind: Kind, from: Spot) -> Lowering<Id> {
        let ty = self.ty_of(kind);
        Ok(match from {
            // Nothing is known of what is read behind a pointer that leads nowhere.
            Spot::Nowhere => self.module.number(ty, 0),
            Spot::Object { id, leaf, at } => {
                let own = self.objects[id.0 as usize].shape.leaves[leaf as usize].kind;
                match (own, kind) {
                    _ if own == kind => self.read_leaf(id, leaf, at),
                    // One that differs only in which of its values are used, or in what it is called
                    (Kind::Int(a), Kind::Int(b)) if a.bytes == b.bytes => {
                        let made = self.read_leaf(id, leaf, at);
                        self.cut(b, made)
                    }
                    (Kind::Int(int), Kind::Float(_)) if int.bytes == u64::from(ty.bytes()) => {
                        let made = self.read_leaf(id, leaf, at);
                        self.make(op::BITCAST, ty, &[made])
                    }
                    (Kind::Float(own), Kind::Int(int)) if int.bytes == u64::from(own.bytes()) => {
                        let made = self.read_leaf(id, leaf, at);
                        let made = self.make(op::BITCAST, ty, &[made]);
                        self.cut(int, made)
                    }
                    _ => return self.wrong(OTHER_TYPE),
                }
            }
            Spot::Packed(index) => {
                let Field { whole, int, bits } = self.packed[index];
                let value = self.read_number(Kind::Int(int), whole)?;
                let by = self.module.number(int.ty(), bits.from.into());
                let value = self.int(op::SHIFT_RIGHT_LOGICAL, int.ty(), value, by);
                self.field_of(value, int.ty(), kind, bits.width)
            }
            _ => {
                let (bytes, signed) = match kind {
                    Kind::Bool => (1, false),
                    Kind::Int(int) => (int.bytes, int.signed),
                    Kind::Float(ty) => (ty.bytes().into(), false),
                    Kind::Pointer => return self.mistake("a pointer as a number"),
                };
                match from {
                    Spot::Memory { base, offset } => {
                        let own = match kind {
                            Kind::Float(ty) => ty,
                            _ => Ty::uint(bytes),
                        };
                        let made = self.read_memory(own, base, offset);
                        match kind {
                            Kind::Bool => {
                                let (made, zero) = (self.make(op::U_CONVERT, Ty::U32, &[made]), self.u32(0));
                                self.compare_int(op::I_NOT_EQUAL, Ty::U32, made, zero)
                            }
                            Kind::Int(_) if own.bytes() < 4 => {
                                let op = if signed { op::S_CONVERT } else { op::U_CONVERT };
                                self.make(op, Ty::U32, &[made])
                            }
                            _ => made,
                        }
                    }
                    _ => {
                        let bits = self.read_words(from, bytes)?;
                        match kind {
                            Kind::Bool => {
                                let zero = self.u32(0);
                                self.compare_int(op::I_NOT_EQUAL, Ty::U32, bits, zero)
                            }
                            Kind::Int(int) => self.cut(Int { bits: (8 * bytes) as u32, ..int }, bits),
                            _ => self.make(op::BITCAST, ty, &[bits]),
                        }
                    }
                }
            }
        })
    }

    /// Writes `value`, of this kind, to `to`.
    pub(super) fn write_number(&mut self, to: Spot, kind: Kind, value: Id) -> Lowering<()> {
        let ty = self.ty_of(kind);
        match to {
            Spot::Nowhere => {}
            Spot::Object { id, leaf, at } => {
                let own = self.objects[id.0 as usize].shape.leaves[leaf as usize].kind;
                let value = match (own, kind) {
                    _ if own == kind => value,
                    (Kind::Int(a), Kind::Int(b)) if a.bytes == b.bytes => self.cut(a, value),
                    (Kind::Int(int), Kind::Float(_)) if int.bytes == u64::from(ty.bytes()) => {
                        self.make(op::BITCAST, int.ty(), &[value])
                    }
                    (Kind::Float(own), Kind::Int(int)) if int.bytes == u64::from(own.bytes()) => {
                        self.make(op::BITCAST, own, &[value])
                    }
                    _ => return self.wrong(OTHER_TYPE),
                };
                self.write_leaf(id, leaf, at, value);
            }
            Spot::Memory { base, offset } => {
                let (own, value) = match kind {
                    Kind::Bool => {
                        let (one, zero) = (self.u32(1), self.u32(0));
                        let value = self.select(value, Ty::U32, one, zero);
                        (Ty::U8, self.make(op::U_CONVERT, Ty::U8, &[value]))
                    }
                    Kind::Int(int) if int.bytes < 4 => {
                        let own = Ty::uint(int.bytes);
                        (own, self.make(op::U_CONVERT, own, &[value]))
                    }
                    Kind::Pointer => return self.mistake("a pointer as a number"),
                    _ => (ty, value),
                };
                self.leave();
                self.write_memory(own, base, offset, value);
            }
            Spot::Packed(index) => {
                let Field { whole, int, bits } = self.packed[index];
                let own = int.ty();
                let value = self.field_bits(value, kind, own, bits.width);
                let by = self.module.number(own, bits.from.into());
                let value = self.int(op::SHIFT_LEFT_LOGICAL, own, value, by);
                let field = (u64::MAX >> (64 - bits.width.clamp(1, 64))) << bits.from;
                let others = self.module.number(own, !field);
                let before = self.read_number(Kind::Int(int), whole)?;
                let before = self.int(op::BITWISE_AND, own, before, others);
                let value = self.int(op::BITWISE_OR, own, before, value);
                self.write_number(whole, Kind::Int(int), value)?;
            }
            Spot::Given { .. } => return self.wrong("a shader cannot change what the CPU gives it; keep a copy"),
            Spot::Bits { index, offset } => {
                let (bytes, value) = match kind {
                    Kind::Bool => {
                        let (one, zero) = (self.u32(1), self.u32(0));
                        (1, self.select(value, Ty::U32, one, zero))
                    }
                    Kind::Int(int) => (int.bytes, value),
                    Kind::Float(Ty::F64) => (8, self.make(op::BITCAST, Ty::U64, &[value])),
                    Kind::Float(_) => (4, self.make(op::BITCAST, Ty::U32, &[value])),
                    Kind::Pointer => return self.wrong("a shader cannot have the bits of a pointer"),
                };
                self.write_bits(index, offset, bytes, value);
            }
        }
        Ok(())
    }

    /// The number at `pointer`, in memory that others use, too. `access` says how it is read, and
    /// `align` how it is aligned if that says so.
    fn load_shared(&mut self, ty: Ty, pointer: Id, access: u32, align: Option<u32>) -> Id {
        let made = self.module.id();
        let own = self.module.ty(ty);
        let words = [own.0, made.0, pointer.0, access, align.unwrap_or(0)];
        self.act(op::LOAD, &words[..(4 + usize::from(align.is_some()))]);
        made
    }

    /// The number of the type `ty` so many bytes after an address. No other thread writes it now, but
    /// where threads wait for each other (`Lower::forget`).
    fn read_memory(&mut self, ty: Ty, base: Id, offset: u64) -> Id {
        let known = self
            .remembered
            .iter()
            .find(|&&(own, at, other, _)| (own, at, other) == (base, offset, ty));
        if let (Some(&(_, _, _, value)), 0) = (known, self.access) {
            return value;
        }
        if (self.access != 0) || self.may_wait(ty, base, offset) {
            self.write_waiting();
        }
        let pointer = self.address(ty, base, offset);
        let access = ALIGNED | SHARED | self.access;
        let made = self.load_shared(ty, pointer, access, Some(ty.bytes()));
        if self.access == 0 {
            self.remembered.push((base, offset, ty, made));
        }
        made
    }

    /// Whether a number that is still to be written may be at this address
    fn may_wait(&self, ty: Ty, base: Id, offset: u64) -> bool {
        self.waiting
            .iter()
            .any(|&(other, at, own, _)| (other != base) || meets((at, own), (offset, ty)))
    }

    fn write_memory(&mut self, ty: Ty, base: Id, offset: u64, value: Id) {
        if self.access != 0 {
            self.write_waiting();
            self.remembered.clear();
            return self.write_now((base, offset, ty, value), self.access);
        }
        // What is reached by another address may be the same.
        self.remembered
            .retain(|&(other, at, own, _)| (other == base) && !meets((at, own), (offset, ty)));
        self.remembered.push((base, offset, ty, value));
        let same = self
            .waiting
            .iter_mut()
            .find(|&&mut (own, at, other, _)| (own, at, other) == (base, offset, ty));
        match same {
            Some(same) => same.3 = value,
            None => {
                if self.may_wait(ty, base, offset) {
                    self.write_waiting();
                }
                self.waiting.push((base, offset, ty, value));
            }
        }
    }

    /// Writes all that waits, in order.
    pub(super) fn write_waiting(&mut self) {
        for own in std::mem::take(&mut self.waiting) {
            self.write_now(own, 0);
        }
    }

    fn write_now(&mut self, (base, offset, ty, value): (Id, u64, Ty, Id), access: u32) {
        self.writes = true;
        let pointer = self.address(ty, base, offset);
        self.act(op::STORE, &[pointer.0, value.0, ALIGNED | SHARED | access, ty.bytes()]);
    }

    /// The pointer of SPIR-V to a number of the type `ty` so many bytes after an address
    pub(super) fn address(&mut self, ty: Ty, base: Id, offset: u64) -> Id {
        match ty {
            Ty::U8 => self.module.need(capability::STORAGE_8),
            Ty::U16 => self.module.need(capability::STORAGE_16),
            _ => {}
        }
        let offset = self.module.number(Ty::U64, offset);
        let address = self.int(op::I_ADD, Ty::U64, base, offset);
        let ty = self.module.ty(ty);
        let pointer = self.module.pointer(storage::PHYSICAL, ty);
        self.make_of(op::CONVERT_U_TO_PTR, pointer, &[address])
    }

    // ---------------------------------------------------------------------
    // Words, for what the CPU gives and for bits that are taken as another type

    /// The lowest bits of the word, or of the two, that the `bytes` at `from` are, without what is
    /// above them for fewer than four
    fn read_words(&mut self, from: Spot, bytes: u64) -> Lowering<Id> {
        if bytes == 8 {
            let (low, high) = (self.word(from)?, self.word(from.plus(4))?);
            return Ok(self.join_words(low, high));
        }
        // Where in its word it is
        let (from, shift) = match from {
            Spot::Bits { index, offset } => (
                Spot::Bits { index, offset: offset & !3 },
                self.u32((8 * (offset % 4)) as u32),
            ),
            Spot::Given { base: None, offset } => (
                Spot::Given { base: None, offset: offset & !3 },
                self.u32((8 * (offset % 4)) as u32),
            ),
            Spot::Given { base: Some(base), offset } if bytes < 4 => {
                let offset = self.u32(offset as u32);
                let (all, three) = (self.int(op::I_ADD, Ty::U32, base, offset), self.u32(3));
                let in_word = self.int(op::BITWISE_AND, Ty::U32, all, three);
                (
                    Spot::Given { base: Some(all), offset: 0 },
                    self.int(op::SHIFT_LEFT_LOGICAL, Ty::U32, in_word, three),
                )
            }
            _ => (from, self.u32(0)),
        };
        let word = self.word(from)?;
        let word = self.int(op::SHIFT_RIGHT_LOGICAL, Ty::U32, word, shift);
        Ok(match bytes {
            4 => word,
            _ => {
                let mask = self.u32((1 << (8 * bytes)) - 1);
                self.int(op::BITWISE_AND, Ty::U32, word, mask)
            }
        })
    }

    /// The word that `from` is in
    fn word(&mut self, from: Spot) -> Lowering<Id> {
        match from {
            Spot::Bits { index, offset } => {
                let zero = self.u32(0);
                Ok(self.bits[index].get((offset / 4) as usize).copied().unwrap_or(zero))
            }
            Spot::Given { base, offset } => {
                let Some((_, given)) = self.module.given else { return self.mistake("what the CPU gives") };
                let ty = self.module.ty(Ty::U32);
                let pointer = self.module.pointer(storage::PUSH_CONSTANT, ty);
                let index = match base {
                    Some(base) => {
                        let offset = self.u32(offset as u32);
                        let (all, two) = (self.int(op::I_ADD, Ty::U32, base, offset), self.u32(2));
                        self.int(op::SHIFT_RIGHT_LOGICAL, Ty::U32, all, two)
                    }
                    None => self.u32((offset / 4) as u32),
                };
                let zero = self.u32(0);
                let pointer = self.make_of(op::ACCESS_CHAIN, pointer, &[given, zero, index]);
                Ok(self.make(op::LOAD, Ty::U32, &[pointer]))
            }
            _ => self.mistake("a word of what has none"),
        }
    }

    fn write_bits(&mut self, index: usize, offset: u64, bytes: u64, value: Id) {
        if bytes == 8 {
            let (low, high) = self.split_words(value);
            self.write_bits(index, offset, 4, low);
            return self.write_bits(index, offset + 4, 4, high);
        }
        let mask = self.u32((u32::MAX) >> (32 - (8 * bytes)));
        let shift = self.u32((8 * (offset % 4)) as u32);
        let value = self.int(op::BITWISE_AND, Ty::U32, value, mask);
        let value = self.int(op::SHIFT_LEFT_LOGICAL, Ty::U32, value, shift);
        let word = (offset / 4) as usize;
        let value = self.int(op::BITWISE_OR, Ty::U32, self.bits[index][word], value);
        self.bits[index][word] = value;
    }

    /// Writes the operand to `to` as if its bits were a value of the type `ty`.
    pub(super) fn bitcast(&mut self, from: Operand, ty: TyId, to: Spot) -> Lowering<()> {
        let own = self.operand_ty(from);
        let (from_shape, shape) = (self.shape(own)?, self.shape(ty)?);
        if let (Some(Kind::Pointer), Some(Kind::Pointer)) = (from_shape.kind(), shape.kind()) {
            let pointer = self.pointer_of(from)?;
            return self.write_pointer(to, pointer);
        }
        let zero = self.u32(0);
        let index = self.bits.len();
        self.bits.push(vec![zero; from_shape.info.size.div_ceil(4) as usize]);
        let bits = Spot::Bits { index, offset: 0 };
        self.put(own, from, bits)?;
        self.copy(ty, bits, to)
    }

    // ---------------------------------------------------------------------
    // Pointers

    /// The pointer of the type `ty` at `from`
    pub(super) fn read_pointer(&mut self, ty: TyId, from: Spot) -> Lowering<Pointer> {
        let is_wide = matches!(self.shape(ty)?.info.form, Form::Wide(_));
        let zero = self.u32(0);
        Ok(match from {
            Spot::Nowhere => Pointer {
                root: Root::Nothing,
                at: zero,
                len: is_wide.then_some(zero),
            },
            Spot::Object { id, leaf, at } => {
                let object = &self.objects[id.0 as usize];
                if object.shape.leaves[leaf as usize].kind != Kind::Pointer {
                    return self.wrong(OTHER_TYPE);
                }
                let root = object.roots[leaf as usize];
                let len = is_wide.then(|| self.read_leaf(id, leaf + 1, at));
                Pointer { root, at: self.read_leaf(id, leaf, at), len }
            }
            _ => return self.wrong("memory of the GPU has a reference in it, and only a `Ptr` can lead from there"),
        })
    }

    pub(super) fn write_pointer(&mut self, to: Spot, pointer: Pointer) -> Lowering<()> {
        match to {
            Spot::Nowhere => Ok(()),
            Spot::Object { id, leaf, at } => {
                if self.objects[id.0 as usize].shape.leaves[leaf as usize].kind != Kind::Pointer {
                    return self.wrong(OTHER_TYPE);
                }
                let root = self.lead(id, leaf, pointer.root)?;
                let value = self.pointer_as(root, pointer);
                self.write_leaf(id, leaf, at, value);
                if let Some(len) = pointer.len {
                    self.write_leaf(id, leaf + 1, at, len);
                }
                Ok(())
            }
            _ => self.wrong(
                "a reference would be kept in memory of the GPU, where nothing could tell what it leads to; keep an \
                 index, or a `Ptr`",
            ),
        }
    }

    /// The number that stands for `pointer` where pointers lead to `root`
    fn pointer_as(&mut self, root: Root, pointer: Pointer) -> Id {
        match (pointer.root, root) {
            (Root::Nothing, Root::Memory) => self.module.number(Ty::U64, 0),
            _ => pointer.at,
        }
    }

    // ---------------------------------------------------------------------
    // Copies

    /// Copies a value of the type `ty`. The two places are the same or apart.
    pub(super) fn copy(&mut self, ty: TyId, from: Spot, to: Spot) -> Lowering<()> {
        let shape = self.shape(ty)?;
        if shape.leaves.is_empty() || (from == to) {
            return Ok(());
        }
        match (from, to) {
            (Spot::Nowhere, _) | (_, Spot::Nowhere) => Ok(()),
            (Spot::Object { id: a, leaf: from, at: from_at }, Spot::Object { id: b, leaf: to, at: to_at }) => {
                for (index, &leaf) in shape.leaves.iter().enumerate() {
                    let index = index as u32;
                    self.copy_leaf(leaf, (a, from + index, from_at), (b, to + index, to_at))?;
                }
                Ok(())
            }
            _ => self.copy_parts(ty, from, to),
        }
    }

    fn copy_leaf(
        &mut self,
        leaf: Leaf,
        (a, from, from_at): (ObjectId, u32, Id),
        (b, to, to_at): (ObjectId, u32, Id),
    ) -> Lowering<()> {
        let own = |this: &Self, id: ObjectId, index: u32| {
            let object = &this.objects[id.0 as usize];
            let found = object.shape.leaves.get(index as usize).copied();
            found.map(|leaf| (leaf.kind, leaf.count * object.count))
        };
        let (Some((from_kind, from_count)), Some((to_kind, to_count))) = (own(self, a, from), own(self, b, to)) else {
            return self.wrong(OTHER_TYPE);
        };
        if leaf.kind == Kind::Pointer {
            let root = self.objects[a.0 as usize].roots[from as usize];
            let root = self.lead(b, to, root)?;
            if root != self.objects[a.0 as usize].roots[from as usize] {
                // The one that is copied leads nowhere, and it is written as the others are.
                return self.repeat(leaf.count, |this, index| {
                    let index = this.within(to_at, leaf.count, index);
                    let none = Pointer { root: Root::Nothing, at: this.u32(0), len: None };
                    let value = this.pointer_as(root, none);
                    this.write_leaf(b, to, index, value);
                    Ok(())
                });
            }
        }
        let is_whole = (from_count == leaf.count) && (to_count == leaf.count);
        let is_shared = [a, b]
            .iter()
            .any(|own| self.objects[own.0 as usize].storage == storage::WORKGROUP);
        if (leaf.count > 1)
            && is_whole
            && !is_shared
            && (from_kind == leaf.kind)
            && (to_kind == leaf.kind)
            && !self.objects[a.0 as usize].is_vector
            && !self.objects[b.0 as usize].is_vector
        {
            let (from, to) = (self.variable(a, from), self.variable(b, to));
            self.act(op::COPY_MEMORY, &[to.0, from.0]);
            self.held.retain(|&(own, _), _| own != to);
            return Ok(());
        }
        self.repeat(leaf.count, |this, index| {
            let (from_at, to_at) = (
                this.within(from_at, leaf.count, index),
                this.within(to_at, leaf.count, index),
            );
            let (from, to) = (
                Spot::Object { id: a, leaf: from, at: from_at },
                Spot::Object { id: b, leaf: to, at: to_at },
            );
            if leaf.kind == Kind::Pointer {
                let Spot::Object { id, leaf, at } = from else { return Ok(()) };
                let value = this.read_leaf(id, leaf, at);
                let Spot::Object { id, leaf, at } = to else { return Ok(()) };
                this.write_leaf(id, leaf, at, value);
                return Ok(());
            }
            let value = this.read_number(leaf.kind, from)?;
            this.write_number(to, leaf.kind, value)
        })
    }

    /// The number `index` of the `count` that the value number `at` has
    fn within(&mut self, at: Id, count: u32, index: Id) -> Id {
        let count = self.u32(count);
        let first = self.int(op::I_MUL, Ty::U32, at, count);
        self.int(op::I_ADD, Ty::U32, first, index)
    }

    /// Copies a value of the type `ty` where one of the places has bytes.
    fn copy_parts(&mut self, ty: TyId, from: Spot, to: Spot) -> Lowering<()> {
        let shape = self.shape(ty)?;
        match (shape.kind(), &shape.info.form) {
            (Some(Kind::Pointer), _) => {
                let pointer = self.read_pointer(ty, from)?;
                self.write_pointer(to, pointer)
            }
            (Some(kind), _) => {
                let value = self.read_number(kind, from)?;
                self.write_number(to, kind, value)
            }
            (None, Form::Array { len, .. } | Form::Vector { len, .. }) => {
                let (Form::Array { elem, .. } | Form::Vector { lane: elem, .. }) = &shape.info.form else {
                    return self.mistake("an array");
                };
                let elem = elem.ty;
                let is_known = [from, to].iter().any(|spot| matches!(spot, Spot::Bits { .. }));
                let each = |this: &mut Self, index: Id| {
                    let (from, to) = (this.element_of(ty, from, index)?, this.element_of(ty, to, index)?);
                    this.copy(elem, from, to)
                };
                match is_known {
                    true => {
                        for index in 0..*len {
                            let index = self.u32(index as u32);
                            each(self, index)?;
                        }
                        Ok(())
                    }
                    false => {
                        if let Spot::Memory { .. } = to {
                            self.leave();
                        }
                        self.quietly(|this| this.repeat(*len as u32, each))
                    }
                }
            }
            (None, Form::Packed(bits)) => {
                let size = shape.info.size;
                let whole = Int {
                    signed: false,
                    bits: (8 * size) as u32,
                    bytes: size,
                };
                let (kind, ty) = (Kind::Int(whole), whole.ty());
                match (from, to) {
                    (_, Spot::Object { id, leaf, at }) => {
                        let value = self.read_number(kind, from)?;
                        for ((&held, &part), bits) in shape.held.iter().zip(&shape.parts).zip(bits) {
                            if self.shape(held)?.leaves.is_empty() {
                                continue;
                            }
                            let own = self.kind(held)?;
                            let by = self.module.number(ty, bits.from.into());
                            let value = self.int(op::SHIFT_RIGHT_LOGICAL, ty, value, by);
                            let value = self.field_of(value, ty, own, bits.width);
                            self.write_number(Spot::Object { id, leaf: leaf + part, at }, own, value)?;
                        }
                        Ok(())
                    }
                    (Spot::Object { id, leaf, at }, _) => {
                        let mut value = self.module.number(ty, 0);
                        for ((&held, &part), bits) in shape.held.iter().zip(&shape.parts).zip(bits) {
                            if self.shape(held)?.leaves.is_empty() {
                                continue;
                            }
                            let own = self.kind(held)?;
                            let part = self.read_number(own, Spot::Object { id, leaf: leaf + part, at })?;
                            let part = self.field_bits(part, own, ty, bits.width);
                            let by = self.module.number(ty, bits.from.into());
                            let part = self.int(op::SHIFT_LEFT_LOGICAL, ty, part, by);
                            value = self.int(op::BITWISE_OR, ty, value, part);
                        }
                        self.write_number(to, kind, value)
                    }
                    _ => {
                        let value = self.read_number(kind, from)?;
                        self.write_number(to, kind, value)
                    }
                }
            }
            (None, Form::Union(_)) => self.copy_union(ty, from, to),
            _ => {
                for (index, &held) in shape.held.iter().enumerate() {
                    let index = index as u32;
                    let (from, to) = (self.part(&shape, from, index)?, self.part(&shape, to, index)?);
                    self.copy(held, from, to)?;
                }
                Ok(())
            }
        }
    }

    fn copy_union(&mut self, ty: TyId, from: Spot, to: Spot) -> Lowering<()> {
        let shape = self.shape(ty)?;
        let Form::Union(tags) = &shape.info.form else { return self.mistake("a union") };
        let tag = Shape::tag(tags);
        let told = shape.told(tags);
        let Spot::Object { .. } = to else {
            let Spot::Object { .. } = from else {
                // By way of a variable
                let between = self.temporary(ty)?;
                self.copy(ty, from, between)?;
                return self.copy(ty, between, to);
            };
            // Only what the variant has is written, since what is there else is not known.
            let own = self.read_tag(ty, from)?;
            for (index, &held) in shape.held.iter().enumerate() {
                if self.shape(held)?.leaves.is_empty() {
                    continue;
                }
                let value = self.module.number(tag.ty(), tag.kept(tags.values[index]));
                let is_own = match told {
                    Told::Never => self.module.number(Ty::Bool, 1),
                    _ => self.compare_int(op::I_EQUAL, tag.ty(), own, value),
                };
                self.leave();
                self.when(is_own, |this| {
                    this.quietly(|this| {
                        let index = index as u32;
                        let (from, to) = (this.part(&shape, from, index)?, this.part(&shape, to, index)?);
                        this.copy(held, from, to)
                    })
                })?;
            }
            return match told {
                Told::Never => Ok(()),
                Told::Stored(int) => self.write_number(to, Kind::Int(int), own),
                Told::Unused { offset, bytes, none } => {
                    let int = self.unsigned(bytes);
                    let value = self.module.number(tag.ty(), tag.kept(tags.values[tags.none as usize]));
                    let is_none = self.compare_int(op::I_EQUAL, tag.ty(), own, value);
                    let none = self.module.number(int.ty(), none);
                    self.leave();
                    self.when(is_none, |this| {
                        this.quietly(|this| this.write_number(to.plus(offset), Kind::Int(int), none))
                    })
                }
            };
        };
        if !matches!(told, Told::Never) {
            let value = self.read_tag(ty, from)?;
            self.write_number(to, Kind::Int(tag), value)?;
        }
        for (index, &held) in shape.held.iter().enumerate() {
            let index = index as u32;
            let (from, to) = (self.part(&shape, from, index)?, self.part(&shape, to, index)?);
            self.copy(held, from, to)?;
        }
        Ok(())
    }

    /// `to`, or a variable for as long as the operands are read, when one of them is in what `to`
    /// is in
    pub(super) fn apart(&mut self, ty: TyId, parts: &[Operand], to: Spot) -> Lowering<Spot> {
        for &part in parts {
            let (Operand::Copy(place) | Operand::Move(place)) = part else { continue };
            let own = self.place_ty(place);
            if self.shape(own)?.leaves.is_empty() {
                continue;
            }
            let is_same = match (self.place(place)?.spot, to) {
                (Spot::Object { id: a, .. }, Spot::Object { id: b, .. }) => a == b,
                (Spot::Memory { .. }, Spot::Memory { .. }) => true,
                _ => false,
            };
            if is_same {
                return self.temporary(ty);
            }
        }
        Ok(to)
    }

    /// Writes the elements of the array `a` and then those of `b` to `to`, of the type `ty`.
    pub(super) fn join(&mut self, ty: TyId, a: Operand, b: Operand, to: Spot) -> Lowering<()> {
        let made = self.apart(ty, &[a, b], to)?;
        let mut first = 0;
        for part in [a, b] {
            let own = self.operand_ty(part);
            let Form::Array { elem, len } = &self.shape(own)?.info.form.clone() else {
                return self.mistake("a part of an array");
            };
            if self.shape(own)?.leaves.is_empty() {
                continue;
            }
            let from = self.spot_of(part)?;
            let start = self.u32(first);
            if let Spot::Memory { .. } = made {
                self.leave();
            }
            self.quietly(|this| {
                this.repeat(*len as u32, |this, index| {
                    let to_index = this.int(op::I_ADD, Ty::U32, start, index);
                    let (from, to) = (this.element_of(own, from, index)?, this.element_of(ty, made, to_index)?);
                    this.copy(elem.ty, from, to)
                })
            })?;
            first += *len as u32;
        }
        self.copy(ty, made, to)
    }

    /// The byte `index` of the text or the bytes at `from`
    pub(super) fn byte(&mut self, from: Spot, index: Id) -> Lowering<Id> {
        let byte = self.byte_ty();
        let from = self.element(byte, from, index)?;
        self.read_number(Kind::Int(Int { signed: false, bits: 8, bytes: 1 }), from)
    }

    /// What a value of the type `ty`, a pointer, is to
    pub(super) fn pointee(&self, ty: TyId) -> Option<TyId> {
        match self.db.types.kind(ty) {
            TyKind::Ref { to, .. } | TyKind::Raw { to, .. } | TyKind::Own(to) => Some(to),
            _ => None,
        }
    }
}

/// Whether two numbers with the same base have a byte in common
fn meets((a, a_ty): (u64, Ty), (b, b_ty): (u64, Ty)) -> bool {
    (a < (b + u64::from(b_ty.bytes()))) && (b < (a + u64::from(a_ty.bytes())))
}

const OTHER_TYPE: &str = "a value of the thread is read or written as one of another type through a pointer, and it \
                          has no bytes on a GPU; convert it with `core::bitcast`";
