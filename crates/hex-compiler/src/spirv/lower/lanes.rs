//! Vectors and masks (`mir::lanes`), one lane after another. A GPU runs many threads as the lanes
//! of its own vectors, so nothing is gained by more. A `Mask` holds a vector whose lanes have all
//! bits set or none, as everywhere.

use super::{Lower, Lowering, Spot};
use crate::{
    bodies::tree::FnRef,
    eval::info::Form,
    mir::{
        BinOp, Compare, Operand, PlaceId, UnOp,
        instance::Intrinsic,
        lanes::{Lanes as What, Reduce},
    },
    spirv::{
        module::{Id, Ty, op},
        shape::{Int, Kind},
    },
    types::ty::TyId,
};

/// The lanes of a vector, or of that in a mask
#[derive(Clone, Copy, Debug)]
pub(super) struct Lanes {
    pub kind: Kind,
    pub count: u32,
}

impl Lower<'_> {
    /// The lanes of the operand, if it is a vector or a mask
    pub(super) fn lanes_of(&mut self, operand: Operand) -> Lowering<Option<Lanes>> {
        let ty = self.operand_ty(operand);
        let shape = self.shape(ty)?;
        match shape.info.form {
            Form::Vector { .. } => Ok(shape
                .leaves
                .first()
                .map(|leaf| Lanes { kind: leaf.kind, count: leaf.count })),
            _ => Ok(None),
        }
    }

    /// Those of a value of the type `ty`, a vector or a mask
    fn lanes_in(&mut self, ty: TyId) -> Lowering<Lanes> {
        match self.shape(ty)?.leaves[..] {
            [leaf] => Ok(Lanes { kind: leaf.kind, count: leaf.count }),
            _ => self.mistake("the lanes of what has none"),
        }
    }

    /// The numbers in an operand, a vector, a mask, or one number
    fn read_lanes(&mut self, operand: Operand) -> Lowering<(Lanes, Vec<Id>)> {
        let ty = self.operand_ty(operand);
        let lanes = self.lanes_in(ty)?;
        if lanes.count == 1 {
            let (value, _) = self.number_of_leaf(operand, lanes.kind)?;
            return Ok((lanes, vec![value]));
        }
        let from = self.spot_of(operand)?;
        let mut values = Vec::with_capacity(lanes.count as usize);
        for index in 0..lanes.count {
            let at = self.lane_at(lanes, from, index)?;
            values.push(self.read_number(lanes.kind, at)?);
        }
        Ok((lanes, values))
    }

    fn number_of_leaf(&mut self, operand: Operand, kind: Kind) -> Lowering<(Id, Kind)> {
        let ty = self.operand_ty(operand);
        match self.shape(ty)?.kind() {
            Some(_) => self.number_of(operand),
            None => {
                let from = self.spot_of(operand)?;
                Ok((self.read_number(kind, from)?, kind))
            }
        }
    }

    /// Where the lane `index` of the vector at `spot` is
    fn lane_at(&mut self, lanes: Lanes, spot: Spot, index: u32) -> Lowering<Spot> {
        Ok(match spot {
            Spot::Nowhere => Spot::Nowhere,
            Spot::Object { id, leaf, at } => {
                let (count, index) = (self.u32(lanes.count), self.u32(index));
                let first = self.int(op::I_MUL, Ty::U32, at, count);
                Spot::Object {
                    id,
                    leaf,
                    at: self.int(op::I_ADD, Ty::U32, first, index),
                }
            }
            _ => {
                let bytes = match lanes.kind {
                    Kind::Int(int) => int.bytes,
                    kind => self.ty_of(kind).bytes().into(),
                };
                spot.plus(u64::from(index) * bytes)
            }
        })
    }

    fn write_lanes(&mut self, to: Spot, lanes: Lanes, values: &[Id]) -> Lowering<()> {
        for (index, &value) in values.iter().enumerate() {
            let at = self.lane_at(lanes, to, index as u32)?;
            self.write_number(at, lanes.kind, value)?;
        }
        Ok(())
    }

    /// Writes what `act` gives for each lane of `a`, with that of `b` if there is one.
    pub(super) fn each_lane(
        &mut self,
        lanes: Lanes,
        to: Spot,
        mut act: impl FnMut(&mut Self, [(Id, Kind); 2]) -> Lowering<(Id, Kind)>,
        a: Operand,
        b: Option<Operand>,
    ) -> Lowering<()> {
        let (_, x) = self.read_lanes(a)?;
        let (by, y) = match b {
            Some(b) => self.read_lanes(b)?,
            None => (lanes, x.clone()),
        };
        let mut made = Vec::with_capacity(x.len());
        let mut kind = lanes.kind;
        for (index, &x) in x.iter().enumerate() {
            let (value, own) = act(self, [(x, lanes.kind), (y[index % y.len()], by.kind)])?;
            made.push(value);
            kind = own;
        }
        self.write_lanes(to, Lanes { kind, ..lanes }, &made)
    }

    /// `a op b` of two vectors, for a result of the type `ty`
    pub(super) fn binary_lanes(
        &mut self,
        lanes: Lanes,
        op: BinOp,
        a: Operand,
        b: Operand,
        ty: TyId,
        to: Spot,
    ) -> Lowering<()> {
        let result = self.lanes_in(ty)?;
        self.each_lane(
            lanes,
            to,
            |this, [x, y]| {
                let made = this.lane_op(op, x, y)?;
                match op {
                    BinOp::Compare(_) => Ok((this.mask(made.0, result.kind), result.kind)),
                    _ => Ok(made),
                }
            },
            a,
            Some(b),
        )
    }

    /// An operator on two lanes. Those of bits are for floats, too.
    fn lane_op(&mut self, op: BinOp, (a, kind): (Id, Kind), (b, by): (Id, Kind)) -> Lowering<(Id, Kind)> {
        match (op, kind) {
            (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, Kind::Float(_)) => {
                let (a, b) = (self.bits_of(a, kind), self.bits_of(b, kind));
                let (made, _) = self.binary(op, a, b)?;
                Ok((self.lane_of(made, kind), kind))
            }
            _ => self.binary(op, (a, kind), (b, by)),
        }
    }

    /// The bits of a lane, as an integer
    fn bits_of(&mut self, value: Id, kind: Kind) -> (Id, Kind) {
        match kind {
            Kind::Float(ty) => {
                let bytes = u64::from(ty.bytes());
                let int = Int { signed: false, bits: 8 * ty.bytes(), bytes };
                (self.make(op::BITCAST, int.ty(), &[value]), Kind::Int(int))
            }
            _ => (value, kind),
        }
    }

    fn lane_of(&mut self, bits: Id, kind: Kind) -> Id {
        match kind {
            Kind::Float(ty) => self.make(op::BITCAST, ty, &[bits]),
            _ => bits,
        }
    }

    /// A lane of a mask of this kind
    fn mask(&mut self, is_set: Id, kind: Kind) -> Id {
        let ty = self.ty_of(kind);
        let ones = match kind {
            Kind::Int(int) => int.kept(u64::MAX),
            _ => u64::MAX,
        };
        let (ones, zero) = (self.module.number(ty, ones), self.module.number(ty, 0));
        self.select(is_set, ty, ones, zero)
    }

    /// Whether a lane of a mask is set
    fn is_set(&mut self, value: Id, kind: Kind) -> Id {
        let (bits, kind) = self.bits_of(value, kind);
        let ty = self.ty_of(kind);
        let zero = self.module.number(ty, 0);
        self.compare_int(op::I_NOT_EQUAL, ty, bits, zero)
    }

    /// The lesser or the greater of two, as the methods of numbers have it: with a NaN, the other
    fn least(&mut self, how: Compare, (a, kind): (Id, Kind), b: Id) -> Id {
        let ty = self.ty_of(kind);
        let is_first = self.compare(how, kind, a, b);
        let made = self.select(is_first, ty, a, b);
        match kind {
            Kind::Float(_) => {
                let is_nan = self.compare(Compare::Ne, kind, b, b);
                self.select(is_nan, ty, a, made)
            }
            _ => made,
        }
    }

    pub(super) fn intrinsic_of_lanes(
        &mut self,
        lanes: Lanes,
        intrinsic: Intrinsic,
        args: &[Operand],
        to: Spot,
    ) -> Lowering<()> {
        let mut given = Vec::with_capacity(args.len());
        for &arg in args {
            given.push(self.read_lanes(arg)?);
        }
        let mut made = Vec::with_capacity(lanes.count as usize);
        for index in 0..(lanes.count as usize) {
            let own: Vec<(Id, Kind)> = given
                .iter()
                .map(|(lanes, values)| (values[index % values.len()], lanes.kind))
                .collect();
            made.push(self.number_intrinsic(intrinsic, &own, lanes.kind)?);
        }
        self.write_lanes(to, lanes, &made)
    }

    pub(super) fn lanes(&mut self, what: What, of: FnRef, args: &[Operand], to: PlaceId) -> Lowering<()> {
        let ty = self.place_ty(to);
        let result = self.lanes_in(ty)?;
        let to = self.place(to)?.spot;
        let (own, first) = self.read_lanes(args[0])?;
        let made: Vec<Id> = match what {
            What::Splat => vec![first[0]; result.count as usize],
            What::Unary(op) => {
                let mut made = Vec::with_capacity(first.len());
                for &x in &first {
                    made.push(match (op, own.kind) {
                        (UnOp::Not, Kind::Float(_)) => {
                            let bits = self.bits_of(x, own.kind);
                            let (turned, _) = self.unary(op, bits)?;
                            self.lane_of(turned, own.kind)
                        }
                        _ => self.unary(op, (x, own.kind))?.0,
                    });
                }
                made
            }
            What::Binary(op) => return self.binary_lanes(own, op, args[0], args[1], ty, to),
            What::Convert => {
                let mut made = Vec::with_capacity(first.len());
                for &x in &first {
                    made.push(self.convert_number((x, own.kind), result.kind)?.0);
                }
                made
            }
            What::Least | What::Greatest => {
                let how = if what == What::Least { Compare::Lt } else { Compare::Gt };
                let (_, second) = self.read_lanes(args[1])?;
                first
                    .iter()
                    .zip(&second)
                    .map(|(&x, &y)| self.least(how, (x, own.kind), y))
                    .collect()
            }
            What::Select => {
                let ((_, yes), (_, no)) = (self.read_lanes(args[1])?, self.read_lanes(args[2])?);
                let ty = self.ty_of(result.kind);
                let lanes = first.iter().zip(yes.iter().zip(&no));
                lanes
                    .map(|(&mask, (&yes, &no))| {
                        let is_set = self.is_set(mask, own.kind);
                        self.select(is_set, ty, yes, no)
                    })
                    .collect()
            }
            What::CastMask => first
                .iter()
                .map(|&mask| {
                    let is_set = self.is_set(mask, own.kind);
                    self.mask(is_set, result.kind)
                })
                .collect(),
            What::Shuffle => {
                let Some(from) = self.db.shuffled(of) else { return self.mistake("the indexes of a shuffle") };
                let (_, second) = self.read_lanes(args[1])?;
                let all = [first, second].concat();
                from.iter().map(|&index| all[index as usize]).collect()
            }
            What::Lookup => {
                let (by, indexes) = self.read_lanes(args[1])?;
                let ty = self.ty_of(own.kind);
                let index_ty = self.ty_of(by.kind);
                let mut made = Vec::with_capacity(indexes.len());
                for &index in &indexes {
                    let mut found = self.module.number(ty, 0);
                    for (at, &lane) in first.iter().enumerate() {
                        let at = self.module.number(index_ty, at as u64);
                        let is_this = self.compare_int(op::I_EQUAL, index_ty, index, at);
                        found = self.select(is_this, ty, lane, found);
                    }
                    made.push(found);
                }
                made
            }
            What::Any | What::All => {
                let is_all = what == What::All;
                let mut all = self.module.number(Ty::Bool, is_all.into());
                for &mask in &first {
                    let is_set = self.is_set(mask, own.kind);
                    all = if is_all { self.both(all, is_set) } else { self.either(all, is_set) };
                }
                vec![all]
            }
            What::ToBits => {
                let mut bits = self.module.number(Ty::U64, 0);
                for (index, &mask) in first.iter().enumerate() {
                    let is_set = self.is_set(mask, own.kind);
                    let (bit, zero) = (self.module.number(Ty::U64, 1 << index), self.module.number(Ty::U64, 0));
                    let bit = self.select(is_set, Ty::U64, bit, zero);
                    bits = self.int(op::BITWISE_OR, Ty::U64, bits, bit);
                }
                vec![bits]
            }
            What::FromBits => {
                let zero = self.module.number(Ty::U64, 0);
                (0..result.count)
                    .map(|index| {
                        let bit = self.module.number(Ty::U64, 1 << index);
                        let bit = self.int(op::BITWISE_AND, Ty::U64, first[0], bit);
                        let is_set = self.compare_int(op::I_NOT_EQUAL, Ty::U64, bit, zero);
                        self.mask(is_set, result.kind)
                    })
                    .collect()
            }
            What::Reduce(how) => {
                // The first half with the second, until one is left, as everywhere
                let mut left = first;
                while left.len() > 1 {
                    let (low, high) = left.split_at(left.len() / 2);
                    let mut made = Vec::with_capacity(low.len());
                    for (&x, &y) in low.iter().zip(high) {
                        made.push(match how {
                            Reduce::By(op) => self.lane_op(op, (x, own.kind), (y, own.kind))?.0,
                            Reduce::Least => self.least(Compare::Lt, (x, own.kind), y),
                            Reduce::Greatest => self.least(Compare::Gt, (x, own.kind), y),
                        });
                    }
                    left = made;
                }
                left
            }
        };
        self.write_lanes(to, result, &made)
    }
}
