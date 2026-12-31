//! The operations on vectors and masks, lane by lane (`mir::lanes`). They define what the
//! faster code of the other back ends must give.

use std::rc::Rc;

use super::{
    Pointer, Run, Stop,
    code::{Argument, Kind, Place},
    info::{Form, Info},
    ops,
    run::Machine,
    values::Given,
};
use crate::{
    bodies::tree::FnRef,
    mir::{
        BinOp, Compare,
        instance::Intrinsic,
        lanes::{Lanes, Reduce},
    },
};

/// A vector in memory, or that of a mask
struct Vector {
    first: Pointer,
    lane: Rc<Info>,
    kind: Kind,
    len: u64,
}

impl Vector {
    fn at(&self, index: u64) -> Pointer {
        self.first.plus(index * self.lane.size)
    }

    /// The lanes as numbers of as many bits, for what is done with bits
    fn bits(self) -> Vector {
        Vector { kind: Kind::bytes(self.lane.size), ..self }
    }
}

impl Machine<'_> {
    /// Does `what`, for the function `of` if there is one, with `given`, which `args` say the
    /// types of. What it gives is of the type `result`, and is at `to` when it is in memory and
    /// this gives nothing.
    pub fn lanes(
        &mut self,
        what: Lanes,
        of: Option<FnRef>,
        given: [Given; 5],
        args: &[Argument],
        result: &Info,
        to: Option<Pointer>,
    ) -> Run<Given> {
        let [a, b, c, ..] = given;
        let own = |index: usize| -> &Info { &args[index].info };
        match what {
            Lanes::Unary(op) => {
                let (a, to) = (self.vector(a, own(0))?, self.made(to, result)?);
                for index in 0..to.len {
                    let found = ops::unary(op, a.kind, self.lane(&a, index)?)?;
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::Binary(op) => {
                let (mut a, mut b) = (self.vector(a, own(0))?, self.vector(b, own(1))?);
                let mut to = self.made(to, result)?;
                match op {
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        (a, b, to) = (a.bits(), b.bits(), to.bits());
                    }
                    BinOp::Compare(_) => to = to.bits(),
                    _ => {}
                }
                for index in 0..to.len {
                    let found = ops::binary(op, a.kind, self.lane(&a, index)?, self.lane(&b, index)?)?;
                    let found = match op {
                        BinOp::Compare(_) => flag(found != 0),
                        _ => found,
                    };
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::Least | Lanes::Greatest => {
                let how = if what == Lanes::Least { Compare::Lt } else { Compare::Gt };
                let (a, b, to) = (self.vector(a, own(0))?, self.vector(b, own(1))?, self.made(to, result)?);
                for index in 0..to.len {
                    let found = ops::least(a.kind, self.lane(&a, index)?, self.lane(&b, index)?, how);
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::Shuffle => {
                let from = self.db.shuffled(of.ok_or(Stop::Failed)?).ok_or(Stop::Failed)?;
                let (a, b) = (self.vector(a, own(0))?, self.vector(b, own(1))?);
                let to = self.made(to, result)?;
                for (index, from) in from.into_iter().enumerate() {
                    let from = u64::from(from);
                    let found = if from < a.len { self.lane(&a, from)? } else { self.lane(&b, from - a.len)? };
                    self.set_lane(&to, index as u64, found)?;
                }
            }
            Lanes::Lookup => {
                let (table, from) = (self.vector(a, own(0))?, self.vector(b, own(1))?.bits());
                let to = self.made(to, result)?;
                for index in 0..to.len {
                    let from = self.lane(&from, index)?;
                    let found = if from < table.len { self.lane(&table, from)? } else { 0 };
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::Convert => {
                let (a, to) = (self.vector(a, own(0))?, self.made(to, result)?);
                for index in 0..to.len {
                    let found = ops::convert(a.kind, to.kind, self.lane(&a, index)?);
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::Splat => {
                let (value, to) = (self.as_number(a, own(0))?, self.made(to, result)?);
                for index in 0..to.len {
                    self.set_lane(&to, index, to.kind.widen(value))?;
                }
            }
            Lanes::Select => {
                let mask = self.vector(a, own(0))?.bits();
                let (yes, no) = (self.vector(b, own(1))?, self.vector(c, own(2))?);
                let to = self.made(to, result)?;
                for index in 0..to.len {
                    let from = if self.lane(&mask, index)? != 0 { &yes } else { &no };
                    let found = self.lane(from, index)?;
                    self.set_lane(&to, index, found)?;
                }
            }
            Lanes::CastMask => {
                let (a, to) = (self.vector(a, own(0))?.bits(), self.made(to, result)?.bits());
                for index in 0..to.len {
                    let found = self.lane(&a, index)?;
                    self.set_lane(&to, index, flag(found != 0))?;
                }
            }
            Lanes::Any | Lanes::All | Lanes::ToBits => {
                let a = self.vector(a, own(0))?.bits();
                let mut bits = 0_u64;
                for index in 0..a.len {
                    bits |= u64::from(self.lane(&a, index)? != 0) << index;
                }
                let all = u64::MAX >> (64 - a.len);
                return Ok(number(match what {
                    Lanes::Any => (bits != 0).into(),
                    Lanes::All => (bits == all).into(),
                    _ => bits,
                }));
            }
            Lanes::FromBits => {
                let (bits, to) = (self.as_number(a, own(0))?, self.made(to, result)?.bits());
                for index in 0..to.len {
                    self.set_lane(&to, index, flag(((bits >> index) & 1) != 0))?;
                }
            }
            Lanes::Reduce(how) => {
                let a = self.vector(a, own(0))?;
                let mut left = Vec::with_capacity(a.len as usize);
                for index in 0..a.len {
                    left.push(self.lane(&a, index)?);
                }
                while left.len() > 1 {
                    let second = left.split_off(left.len() / 2);
                    for (x, y) in left.iter_mut().zip(second) {
                        *x = match how {
                            Reduce::By(op) => ops::binary(op, a.kind, *x, y)?,
                            Reduce::Least => ops::least(a.kind, *x, y, Compare::Lt),
                            Reduce::Greatest => ops::least(a.kind, *x, y, Compare::Gt),
                        };
                    }
                }
                return Ok(number(a.kind.stored(left[0])));
            }
        }
        Ok(Given::Nothing)
    }

    /// Does `which`, a method of numbers, with each lane of `given`.
    pub fn each_lane(
        &mut self,
        which: Intrinsic,
        of: FnRef,
        given: [Given; 5],
        args: &[Argument],
        result: &Info,
        to: Option<Pointer>,
    ) -> Run<Given> {
        let to = self.made(to, result)?;
        let mut vectors = Vec::with_capacity(args.len());
        let mut lanes = Vec::with_capacity(args.len());
        for (given, own) in given.into_iter().zip(args) {
            let own = self.vector(given, &own.info)?;
            lanes.push(Argument {
                info: own.lane.clone(),
                at: Place::Nothing,
                moved: false,
            });
            vectors.push(own);
        }
        for index in 0..to.len {
            let mut given = [Given::Nothing; 5];
            for (given, own) in given.iter_mut().zip(&vectors) {
                let found = self.lane(own, index)?;
                *given = number(own.kind.stored(found));
            }
            let found = self.intrinsic(which, of, given, &lanes, &to.lane, None)?;
            self.store(to.at(index), &to.lane, found)?;
        }
        Ok(Given::Nothing)
    }

    /// The vector that `given`, of the type `info`, is or holds.
    fn vector(&mut self, given: Given, info: &Info) -> Run<Vector> {
        let Given::Memory { pointer, .. } = given else { return Err(Stop::Failed) };
        self.made(Some(pointer), info)
    }

    /// The same of what is at `to`
    fn made(&mut self, to: Option<Pointer>, info: &Info) -> Run<Vector> {
        let first = to.ok_or(Stop::Failed)?;
        match &info.form {
            Form::Vector { lane, len } => {
                let kind = Kind::of(lane).ok_or(Stop::Failed)?;
                Ok(Vector { first, lane: lane.clone(), kind, len: *len })
            }
            Form::Struct => {
                let held = self.db.held(info.ty);
                let own = self.info(*held.first().ok_or(Stop::Failed)?)?;
                self.made(to, &own)
            }
            _ => Err(Stop::Failed),
        }
    }

    /// A lane as a register has it
    fn lane(&mut self, of: &Vector, index: u64) -> Run<u64> {
        let found = self.read_number(of.at(index), of.lane.size, of.lane.align)?;
        Ok(of.kind.widen(found))
    }

    fn set_lane(&mut self, of: &Vector, index: u64, value: u64) -> Run<()> {
        self.store(of.at(index), &of.lane, number(of.kind.stored(value)))
    }
}

/// A lane of a mask
fn flag(is_set: bool) -> u64 {
    if is_set { u64::MAX } else { 0 }
}

fn number(value: u64) -> Given {
    Given::One(Pointer::number(value))
}
