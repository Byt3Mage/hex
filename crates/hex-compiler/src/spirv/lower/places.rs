//! Where a place of the body is, objects, and the checks of indexes.

use hex_syntax::index::Idx;

use super::{Field, Found, Lower, Lowering, Object, ObjectId, Pointer, Root, Spot, Which};
use crate::{
    eval::info::{Bits, Form},
    mir::{Operand, PlaceId, Step, Trap},
    spirv::{
        Checks,
        module::{Id, Ty, math, op, storage},
        shape::{Int, Kind, Shape, Told},
    },
    types::ty::{TyId, TyKind},
};

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // Objects

    /// The object `which`, with `count` values of the type `ty`
    pub(super) fn object(&mut self, which: Which, ty: TyId, count: u32) -> Lowering<ObjectId> {
        if let Some(&known) = self.ids.get(&(which, ty)) {
            return Ok(known);
        }
        let shape = self.shape(ty)?;
        let id = ObjectId(self.objects.len() as u32);
        self.objects.push(Object {
            count,
            storage: storage::FUNCTION,
            is_vector: false,
            roots: vec![Root::Nothing; shape.leaves.len()],
            values: None,
            is_zero: false,
            variables: vec![None; shape.leaves.len()],
            decorations: [].into(),
            is_fixed: match which {
                Which::Local(local) => self.fixed[local.index()],
                Which::Temporary(_) => true,
                _ => false,
            },
            shape,
        });
        self.ids.insert((which, ty), id);
        Ok(id)
    }

    /// A variable for a value of the type `ty` that is only needed for a moment
    pub(super) fn temporary(&mut self, ty: TyId) -> Lowering<Spot> {
        self.temporaries += 1;
        let id = self.object(Which::Temporary(self.temporaries), ty, 1)?;
        Ok(self.start_of(id))
    }

    pub(super) fn start_of(&mut self, id: ObjectId) -> Spot {
        let at = self.u32(0);
        Spot::Object { id, leaf: 0, at }
    }

    /// Says that a pointer in this leaf leads to `root`, too.
    pub(super) fn lead(&mut self, id: ObjectId, leaf: u32, root: Root) -> Lowering<Root> {
        let known = self.objects[id.0 as usize].roots[leaf as usize];
        if (known == root) || (root == Root::Nothing) {
            return Ok(known);
        }
        if known == Root::Nothing {
            self.objects[id.0 as usize].roots[leaf as usize] = root;
            self.facts.changed = true;
            return Ok(root);
        }
        let what = match (known, root) {
            (Root::Object(..), Root::Object(..)) => {
                "a reference may lead to one variable of the thread or to another, and a GPU has no addresses for \
                 these; copy the value, or keep both in one array and choose the index"
            }
            _ => {
                "a reference may lead to memory of the GPU or to a value of the thread, which are reached in \
                 different ways; copy the value instead"
            }
        };
        self.wrong(what)
    }

    // ---------------------------------------------------------------------
    // Places

    pub(super) fn place(&mut self, place: PlaceId) -> Lowering<Found> {
        let own = self.whole.body[place];
        let ty = self.place_ty(place);
        let sized = |spot: Spot| Found { spot, len: None };
        let Some(parent) = own.parent else {
            let local = match own.step {
                Step::Local(local) => local,
                Step::Static(def) => {
                    let what = format!("a shader cannot use `{}`, which is a static", self.db.path(def));
                    return self.wrong(what);
                }
                _ => return self.mistake("a place without the one it is in"),
            };
            let id = self.object(Which::Local(local), ty, 1)?;
            return Ok(sized(self.start_of(id)));
        };
        let above = self.place_ty(parent);
        Ok(match own.step {
            Step::Field(index) => {
                let (shape, from) = (self.shape(above)?, self.place(parent)?.spot);
                sized(self.part(&shape, from, index)?)
            }
            Step::Payload(index) => {
                let (shape, from) = (self.shape(above)?, self.place(parent)?.spot);
                sized(self.part(&shape, from, index)?)
            }
            Step::Deref => {
                if let TyKind::Raw { .. } = self.db.types.kind(above) {
                    self.promised();
                }
                let from = self.place(parent)?.spot;
                let pointer = self.read_pointer(above, from)?;
                self.behind(pointer)
            }
            Step::Index(local) => {
                let index = match self.indexes.get(&place) {
                    Some(&[Some(checked), _]) => self.load(checked, Ty::U32),
                    _ => self.local_number(local)?,
                };
                let from = self.place(parent)?.spot;
                sized(self.element_of(above, from, index)?)
            }
            Step::FromStart(index) => {
                let from = self.place(parent)?.spot;
                let index = self.u32(index);
                sized(self.element_of(above, from, index)?)
            }
            Step::FromEnd { back, .. } => {
                let (from, len) = (self.place(parent)?.spot, self.len(parent)?);
                let back = self.u32(back);
                let index = self.int(op::I_SUB, Ty::U32, len, back);
                sized(self.element_of(above, from, index)?)
            }
            Step::Range { start, end } => {
                let (start, end) = match self.indexes.get(&place) {
                    Some(&[Some(start), Some(end)]) => (self.load(start, Ty::U32), self.load(end, Ty::U32)),
                    _ => (self.local_number(start)?, self.local_number(end)?),
                };
                let from = self.place(parent)?.spot;
                let len = self.int(op::I_SUB, Ty::U32, end, start);
                Found {
                    spot: self.element_of(above, from, start)?,
                    len: Some(len),
                }
            }
            Step::Middle { front, back } => {
                let (from, len) = (self.place(parent)?.spot, self.len(parent)?);
                let start = self.u32(front);
                let spot = self.element_of(above, from, start)?;
                match self.shape(ty)?.info.form {
                    // It is an array itself, whose elements are counted from its first one.
                    Form::Array { .. } => sized(self.as_array(ty, spot)?),
                    _ => {
                        let apart = self.u32(front + back);
                        Found {
                            spot,
                            len: Some(self.int(op::I_SUB, Ty::U32, len, apart)),
                        }
                    }
                }
            }
            Step::Local(_) | Step::Static(_) => return self.mistake("a local in another place"),
        })
    }

    /// The field, or what the variant holds, number `index` of a value with `shape`
    pub(super) fn part(&mut self, shape: &Shape, from: Spot, index: u32) -> Lowering<Spot> {
        let info = &shape.info;
        match info.form {
            Form::Array { ref elem, .. } | Form::Vector { lane: ref elem, .. } => {
                let (from, index) = (self.first_element(shape, from), self.u32(index));
                return self.element(elem.ty, from, index);
            }
            Form::Packed(ref fields) if !matches!(from, Spot::Object { .. } | Spot::Nowhere) => {
                let bits = fields[index as usize];
                let field = match from {
                    Spot::Packed(outer) => {
                        let outer = self.packed[outer];
                        Field {
                            bits: Bits { from: outer.bits.from + bits.from, ..bits },
                            ..outer
                        }
                    }
                    _ => Field { whole: from, int: self.unsigned(info.size), bits },
                };
                self.packed.push(field);
                return Ok(Spot::Packed(self.packed.len() - 1));
            }
            _ => {}
        }
        let part = shape.parts.get(index as usize).copied().unwrap_or(0);
        Ok(match from {
            Spot::Object { id, leaf, at } => Spot::Object { id, leaf: leaf + part, at },
            _ => from.plus(info.offset(index)),
        })
    }

    /// The value of the type `ty` that is `index` of them after the one at `from`
    pub(super) fn element(&mut self, ty: TyId, from: Spot, index: Id) -> Lowering<Spot> {
        let shape = self.shape(ty)?;
        let known = self.module.known(index);
        Ok(match from {
            Spot::Nowhere => Spot::Nowhere,
            Spot::Object { .. } if shape.leaves.is_empty() => Spot::Nowhere,
            Spot::Object { id, leaf, at } => Spot::Object {
                id,
                leaf,
                at: self.int(op::I_ADD, Ty::U32, at, index),
            },
            Spot::Bits { .. } | Spot::Packed(_) => match known {
                Some(index) => from.plus(index * shape.info.size),
                None => return self.mistake("an index into bits"),
            },
            _ if known.is_some() => from.plus(known.unwrap_or(0) * shape.info.size),
            Spot::Memory { base, offset } => {
                let index = self.widen(index, false);
                let size = self.module.number(Ty::U64, shape.info.size);
                let by = self.int(op::I_MUL, Ty::U64, index, size);
                Spot::Memory {
                    base: self.int(op::I_ADD, Ty::U64, base, by),
                    offset,
                }
            }
            Spot::Given { base, offset } => {
                let size = self.u32(shape.info.size as u32);
                let by = self.int(op::I_MUL, Ty::U32, index, size);
                let base = match base {
                    Some(base) => self.int(op::I_ADD, Ty::U32, base, by),
                    None => by,
                };
                Spot::Given { base: Some(base), offset }
            }
        })
    }

    pub(super) fn behind(&mut self, pointer: Pointer) -> Found {
        let Pointer { root, at, len } = pointer;
        let spot = match root {
            Root::Nothing => Spot::Nowhere,
            Root::Memory => Spot::Memory { base: at, offset: 0 },
            Root::Given => match self.module.known(at) {
                Some(offset) => Spot::Given { base: None, offset },
                None => Spot::Given { base: Some(at), offset: 0 },
            },
            Root::Object(id, leaf) => Spot::Object { id, leaf, at },
        };
        Found { spot, len }
    }

    /// The pointer to a place
    pub(super) fn pointer_to(&mut self, place: PlaceId) -> Lowering<Pointer> {
        let Found { spot, len } = self.place(place)?;
        self.pointer(spot, len)
    }

    pub(super) fn pointer(&mut self, spot: Spot, len: Option<Id>) -> Lowering<Pointer> {
        let zero = self.u32(0);
        let (root, at) = match spot {
            Spot::Nowhere => (Root::Nothing, zero),
            Spot::Object { id, leaf, at } => (Root::Object(id, leaf), at),
            Spot::Memory { base, offset } => {
                let offset = self.module.number(Ty::U64, offset);
                (Root::Memory, self.int(op::I_ADD, Ty::U64, base, offset))
            }
            Spot::Given { base, offset } => {
                let offset = self.u32(offset as u32);
                (Root::Given, self.int(op::I_ADD, Ty::U32, base.unwrap_or(zero), offset))
            }
            Spot::Bits { .. } | Spot::Packed(_) => return self.mistake("a pointer to bits"),
        };
        Ok(Pointer { root, at, len })
    }

    /// How many elements the array, the slice, or the `str` in `place` has
    pub(super) fn len(&mut self, place: PlaceId) -> Lowering<Id> {
        let ty = self.place_ty(place);
        if let Form::Array { len, .. } | Form::Vector { len, .. } = self.shape(ty)?.info.form {
            return Ok(self.u32(len as u32));
        }
        match self.place(place)?.len {
            Some(len) => Ok(len),
            None => self.mistake("the length of what has none"),
        }
    }

    pub(super) fn local_number(&mut self, local: crate::mir::LocalId) -> Lowering<Id> {
        let ty = self.whole.body.tables[self.whole.body[local].ty];
        let id = self.object(Which::Local(local), ty, 1)?;
        let from = self.start_of(id);
        let kind = self.kind(ty)?;
        self.read_number(kind, from)
    }

    // ---------------------------------------------------------------------
    // Checks of indexes

    /// Checks the last step of `place`. An index past the end is taken for that of the last
    /// element, and the thread leaves later. It leaves at once where there is no element.
    pub(super) fn bounds(&mut self, place: PlaceId) -> Lowering<()> {
        let own = self.whole.body[place];
        let (Some(parent), true) = (own.parent, self.checks != Checks::None) else { return Ok(()) };
        match own.step {
            Step::Index(local) => {
                let index = self.local_number(local)?;
                self.bound(place, parent, index)
            }
            Step::FromStart(index) => {
                let index = self.u32(index);
                let len = self.len(parent)?;
                let is_past = self.compare_int(op::U_GREATER_EQUAL, Ty::U32, index, len);
                self.leave_if(is_past, Trap::Bounds);
                Ok(())
            }
            Step::Range { start, end } => {
                let (start, end) = (self.local_number(start)?, self.local_number(end)?);
                let len = self.len(parent)?;
                let is_turned = self.compare_int(op::U_GREATER, Ty::U32, start, end);
                let is_past = self.compare_int(op::U_GREATER, Ty::U32, end, len);
                let is_wrong = self.either(is_turned, is_past);
                let ty = self.place_ty(parent);
                if let Form::Str = self.shape(ty)?.info.form {
                    self.leave_if(is_wrong, Trap::Bounds);
                    let from = self.place(parent)?.spot;
                    self.leave_inside_character(from, start, len)?;
                    return self.leave_inside_character(from, end, len);
                }
                if self.module.known(is_wrong) == Some(0) {
                    return Ok(());
                }
                self.check(is_wrong, Trap::Bounds);
                if self.checks == Checks::Report {
                    self.keep_indexes(place, [start, end]);
                    return Ok(());
                }
                // No elements at all, from the start on
                let zero = self.u32(0);
                let start = self.select(is_wrong, Ty::U32, zero, start);
                let end = self.select(is_wrong, Ty::U32, zero, end);
                self.keep_indexes(place, [start, end]);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn bound(&mut self, place: PlaceId, parent: PlaceId, index: Id) -> Lowering<()> {
        let len = self.len(parent)?;
        let is_past = self.compare_int(op::U_GREATER_EQUAL, Ty::U32, index, len);
        if self.checks == Checks::Report {
            // No thread goes on with an index that is past the end.
            self.leave_if(is_past, Trap::Bounds);
            self.keep_indexes(place, [index]);
            return Ok(());
        }
        let (zero, one) = (self.u32(0), self.u32(1));
        if self.module.known(len).is_none() {
            let is_empty = self.compare_int(op::I_EQUAL, Ty::U32, len, zero);
            self.leave_if(is_empty, Trap::Bounds);
        } else if self.module.known(len) == Some(0) {
            let always = self.module.number(Ty::Bool, 1);
            self.leave_if(always, Trap::Bounds);
            return Ok(());
        }
        if self.module.known(is_past) == Some(0) {
            return Ok(());
        }
        self.check(is_past, Trap::Bounds);
        let last = self.int(op::I_SUB, Ty::U32, len, one);
        let index = self.math(math::U_MIN, Ty::U32, &[index, last]);
        self.keep_indexes(place, [index]);
        Ok(())
    }

    fn keep_indexes<const N: usize>(&mut self, place: PlaceId, indexes: [Id; N]) {
        let mut kept = self.indexes.get(&place).copied().unwrap_or([None; 2]);
        for (index, kept) in indexes.into_iter().zip(&mut kept) {
            let variable = match *kept {
                Some(known) => known,
                None => {
                    let ty = self.module.ty(Ty::U32);
                    let id = self.new_variable(ty);
                    *kept.insert(id)
                }
            };
            self.store(variable, index);
        }
        self.indexes.insert(place, kept);
    }

    /// Ends the thread if the byte `index` of the text at `from` is one of a character but its
    /// first.
    fn leave_inside_character(&mut self, from: Spot, index: Id, len: Id) -> Lowering<()> {
        let is_in = self.compare_int(op::U_LESS, Ty::U32, index, len);
        self.when(is_in, |this| {
            let byte = this.byte(from, index)?;
            let (mask, more) = (this.u32(0xc0), this.u32(0x80));
            let start = this.int(op::BITWISE_AND, Ty::U32, byte, mask);
            let is_inside = this.compare_int(op::I_EQUAL, Ty::U32, start, more);
            this.leave_if(is_inside, Trap::CharBoundary);
            Ok(())
        })
    }

    // ---------------------------------------------------------------------
    // Arrays and their elements

    /// The element `index` of what is at `from`, an array, a slice, or a `str` of the type `ty`
    pub(super) fn element_of(&mut self, ty: TyId, from: Spot, index: Id) -> Lowering<Spot> {
        let shape = self.shape(ty)?;
        match &shape.info.form {
            // One of an array without elements, which a check finds
            Form::Array { .. } if shape.leaves.is_empty() => Ok(Spot::Nowhere),
            Form::Array { elem, .. } | Form::Vector { lane: elem, .. } => {
                let from = self.first_element(&shape, from);
                self.element(elem.ty, from, index)
            }
            Form::Slice(elem) => self.element(elem.ty, from, index),
            Form::Str => {
                let byte = self.byte_ty();
                self.element(byte, from, index)
            }
            _ => self.mistake("an element of what has none"),
        }
    }

    /// The first element of the array with `shape` at `from`
    pub(super) fn first_element(&mut self, shape: &Shape, from: Spot) -> Spot {
        let (Form::Array { len, .. } | Form::Vector { len, .. }) = shape.info.form else { return from };
        match from {
            Spot::Object { id, leaf, at } => {
                let len = self.u32(len as u32);
                Spot::Object {
                    id,
                    leaf,
                    at: self.int(op::I_MUL, Ty::U32, at, len),
                }
            }
            _ => from,
        }
    }

    /// The array of the type `ty` whose first element is at `from`. In an object, arrays are
    /// counted in arrays, so it must be one of these.
    pub(super) fn as_array(&mut self, ty: TyId, from: Spot) -> Lowering<Spot> {
        let (Form::Array { len, .. }, Spot::Object { id, leaf, at }) = (&self.shape(ty)?.info.form, from) else {
            return Ok(from);
        };
        let (len, known) = (*len, self.module.known(at));
        match known {
            _ if len == 1 => Ok(from),
            Some(at) if (len > 0) && at.is_multiple_of(len) => {
                let at = self.u32((at / len) as u32);
                Ok(Spot::Object { id, leaf, at })
            }
            _ => self
                .wrong("a shader cannot have a part of an array as an array; take it as a slice, or name the elements"),
        }
    }

    // ---------------------------------------------------------------------
    // Unions

    /// The tag of the union of the type `ty` at `from`, as its own type has it
    pub(super) fn read_tag(&mut self, ty: TyId, from: Spot) -> Lowering<Id> {
        let shape = self.shape(ty)?;
        let Form::Union(tags) = &shape.info.form else { return self.mistake("the tag of what has none") };
        let tag = Shape::tag(tags);
        let value = |index: u32| tag.kept(tags.values.get(index as usize).copied().unwrap_or(0));
        let told = shape.told(tags);
        if let Told::Never = told {
            return Ok(self.module.number(tag.ty(), value(0)));
        }
        if let Spot::Object { .. } | Spot::Nowhere = from {
            return self.read_number(Kind::Int(tag), from);
        }
        match told {
            Told::Unused { offset, bytes, none } => {
                let own = self.unsigned(bytes);
                let held = self.read_number(Kind::Int(own), from.plus(offset))?;
                let none = self.module.number(own.ty(), none);
                let is_none = self.compare_int(op::I_EQUAL, own.ty(), held, none);
                let yes = self.module.number(tag.ty(), value(tags.none));
                let no = self.module.number(tag.ty(), value(tags.some));
                Ok(self.select(is_none, tag.ty(), yes, no))
            }
            Told::Stored(own) => self.read_number(Kind::Int(own), from),
            Told::Never => self.mistake("a tag that is not stored"),
        }
    }

    /// The integer type of so many bytes, without a sign
    pub(super) fn unsigned(&self, bytes: u64) -> Int {
        Int { signed: false, bits: (8 * bytes) as u32, bytes }
    }

    /// Writes the variant `index` of a union with `shape` to `to`.
    pub(super) fn write_variant(&mut self, shape: &Shape, index: u32, payload: Operand, to: Spot) -> Lowering<()> {
        let own = self.operand_ty(payload);
        if let Form::Union(tags) = &shape.info.form {
            let tag = Shape::tag(tags);
            let value = tag.kept(tags.values.get(index as usize).copied().unwrap_or(0));
            let is_addressed = !matches!(to, Spot::Object { .. });
            match shape.told(tags) {
                Told::Never => {}
                Told::Unused { offset, bytes, none } if is_addressed => {
                    if index == tags.none {
                        let own = self.unsigned(bytes);
                        let none = self.module.number(own.ty(), none);
                        return self.write_number(to.plus(offset), Kind::Int(own), none);
                    }
                }
                Told::Stored(own) if is_addressed => {
                    let value = self.module.number(tag.ty(), value);
                    self.write_number(to, Kind::Int(own), value)?;
                }
                _ => {
                    let value = self.module.number(tag.ty(), value);
                    self.write_number(to, Kind::Int(tag), value)?;
                }
            }
        }
        if self.shape(own)?.leaves.is_empty() {
            return Ok(());
        }
        let to = self.part(shape, to, index)?;
        self.put(own, payload, to)
    }
}

impl Spot {
    /// So many bytes further, for what has bytes
    pub fn plus(self, by: u64) -> Spot {
        match self {
            Spot::Nowhere | Spot::Object { .. } | Spot::Packed(_) => self,
            Spot::Memory { base, offset } => Spot::Memory { base, offset: offset + by },
            Spot::Given { base, offset } => Spot::Given { base, offset: offset + by },
            Spot::Bits { index, offset } => Spot::Bits { index, offset: offset + by },
        }
    }
}
