//! Calls, drops, and the operations of `core`.

use std::rc::Rc;

use hex_syntax::list::List;

use super::{Got, Loc, Lower, Lowered, Spot, failure, near};
use crate::{
    bodies::tree::{FnRef, Later},
    eval::{
        Undefined, Why,
        code::{Argument, CallSite, Callee, Class, CoreCall, Failure, LaterCall, Memory, Op, Place, R, Side},
        info::{self, Form, Info},
        pointer::Pointer,
    },
    mir::{
        BinOp, CallSlot, Mode, Operand, Part, PlaceId, UnOp,
        instance::{Code, Glue, Intrinsic, Target},
    },
    types::ty::Arg,
};

/// Where the arguments of a call go.
struct Window {
    at: R,
    classes: Rc<[Class]>,
    /// The register and the memory of each
    places: Vec<(usize, u64)>,
}

impl Lower<'_> {
    // ---------------------------------------------------------------------
    // Calls

    /// Registers and memory for the arguments of a call
    fn window(&mut self, classes: Vec<Class>) -> Window {
        let (mut words, mut room) = (0, 0_u64);
        let mut places = Vec::with_capacity(classes.len());
        for class in &classes {
            places.push((words, room));
            words += class.words();
            room = room.saturating_add(class.room() as u64);
        }
        let next = &mut self.out.room[1];
        *next = (*next).max(usize::try_from(room).unwrap_or(usize::MAX));
        Window {
            at: self.temp(words),
            classes: classes.into(),
            places,
        }
    }

    /// Puts the argument `index` of a call in its place. The result is the one at 0.
    fn put(&mut self, window: &Window, index: usize, got: Got, info: &Rc<Info>) -> Lowered<()> {
        let (word, at) = window.places[index];
        let (next, free) = (self.next, self.free);
        match (window.classes[index], got) {
            (Class::Nothing, _) => {}
            (Class::Memory(_), Got::Memory(from, moved)) => self.copy(Spot::at(Loc::Next(at)), from, info, moved),
            (Class::Memory(_), _) => {
                let beside = self.beside(info.size);
                self.store(beside, info, got)?;
                self.copy(Spot::at(Loc::Next(at)), beside, info, false);
            }
            (class, Got::Words(from)) => self.move_to(window.at + (word as R), from, class.words()),
            _ => return Err(Failure::Reported),
        }
        (self.next, self.free) = (next, free);
        Ok(())
    }

    /// Moves the result of a call to where it goes.
    fn take_result(&mut self, window: &Window, to: PlaceId) -> Lowered<()> {
        let info = self.info(to);
        let got = match window.classes[0] {
            Class::Nothing => return Ok(()),
            Class::Memory(_) => Got::Memory(Spot::at(Loc::Next(0)), false),
            _ => Got::Words(window.at),
        };
        let to = self.place(to)?;
        match (to.bits, got) {
            (Some(_), Got::Memory(from, _)) => {
                let beside = self.beside(info.size);
                self.copy(beside, from, info, false);
                self.store(to, info, Got::Memory(beside, false))
            }
            _ => self.store(to, info, got),
        }
    }

    fn site(&mut self, callee: Callee, window: &Window) -> u32 {
        self.out.calls.push(CallSite {
            callee,
            shape: window.classes.clone(),
            link: Default::default(),
        });
        self.out.calls.len() as u32 - 1
    }

    pub fn call(&mut self, to: PlaceId, callee: CallSlot, args: List<Operand>) -> Lowered<()> {
        let instance = self.instance;
        let args = &instance.body()[args];
        let (first, rest) = match args {
            [] => (None, args),
            [first, rest @ ..] => (Some(*first), rest),
        };
        let first = || first.ok_or(Failure::Reported);
        match instance.target(callee) {
            Target::Intrinsic(which, of) => self.core(which, of, args, to),
            Target::Foreign(def) => Err(Why::Foreign(self.db.name_of(def)).into()),
            Target::Unknown(def) => Err(Why::NotYet(self.db.path(def)).into()),
            Target::Later(what) => self.later(what, args, to),
            Target::Code(code) => {
                let window = self.arguments(&[], args, to)?;
                let index = self.site(Callee::Code(code), &window);
                self.emit(Op::Call { at: window.at, index });
                self.take_result(&window, to)
            }
            Target::Dynamic(of) => {
                let (got, info) = self.operand(first()?)?;
                let (Got::Words(object), Form::Object { .. }) = (got, &info.form) else {
                    return Err(Why::NotYet(self.db.path(of.def)).into());
                };
                let window = self.arguments(&[object], rest, to)?;
                let index = self.short_site(Callee::Method(of), &window)?;
                self.emit(Op::CallMethod { at: window.at, ty: object + 2, index });
                self.take_result(&window, to)
            }
            Target::Pointer { by_ref } => {
                let (got, info) = self.operand(first()?)?;
                let Got::Words(mut callee) = got else { return Err(Failure::Reported) };
                if by_ref {
                    let &Form::Thin(to) = &info.form else { return Err(Failure::Reported) };
                    let own = info::info(self.db, to).map_err(failure)?;
                    let spot = Spot::at(Loc::Behind { pointer: callee, at: 0 });
                    callee = self.load(spot, &own)?;
                }
                let window = self.arguments(&[], rest, to)?;
                let index = self.short_site(Callee::Pointer, &window)?;
                self.emit(Op::CallPointer { at: window.at, callee, index });
                self.take_result(&window, to)
            }
        }
    }

    fn short_site(&mut self, callee: Callee, window: &Window) -> Lowered<u16> {
        let index = self.site(callee, window);
        u16::try_from(index).map_err(|_| Why::NotYet(self.db.show_code(self.instance.code)).into())
    }

    /// Puts the arguments of a call in their places: `pointers`, and then `args`.
    fn arguments(&mut self, pointers: &[R], args: &[Operand], to: PlaceId) -> Lowered<Window> {
        let mut classes = vec![Class::of(self.info(to))];
        classes.extend(pointers.iter().map(|_| Class::Pair));
        for &arg in args {
            let class = match arg.place() {
                Some(place) => Class::of(self.info(place)),
                None => Class::of(&*self.type_of(arg)?),
            };
            classes.push(class);
        }
        let window = self.window(classes);
        for (index, &pointer) in pointers.iter().enumerate() {
            let (word, _) = window.places[index + 1];
            self.move_to(window.at + (word as R), pointer, 2);
        }
        let from = pointers.len() + 1;
        for (index, &arg) in args.iter().enumerate() {
            let next = self.next;
            let (got, info) = self.operand(arg)?;
            self.put(&window, from + index, got, &info)?;
            self.next = next;
        }
        Ok(window)
    }

    pub fn type_of(&mut self, operand: Operand) -> Lowered<Rc<Info>> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(self.info(place).clone()),
            Operand::Const(slot) => info::info(self.db, self.instance.tables[slot].ty).map_err(failure),
        }
    }

    /// `operand` for a rare operation
    fn argument(&mut self, operand: Operand) -> Lowered<Argument> {
        let (got, info) = self.operand(operand)?;
        let (at, moved) = match got {
            Got::Nothing => (Place::Nothing, false),
            Got::Words(first) => (Place::Registers(first), false),
            Got::Memory(spot, moved) => (Place::Memory(self.side(spot)), moved),
        };
        Ok(Argument { info, at, moved })
    }

    fn later(&mut self, what: Later, args: &[Operand], to: PlaceId) -> Lowered<()> {
        let count = match what {
            Later::Apply { places, .. } => places.len(),
            Later::TypeInfo { .. } | Later::Satisfies { .. } => args.len(),
        };
        let (first, rest) = args.split_at(count);
        let mut computed = Vec::with_capacity(count);
        for &operand in first {
            computed.push(self.argument(operand)?);
        }
        let window = self.arguments(&[], rest, to)?;
        let mut given = Vec::with_capacity(rest.len() + 1);
        for index in 0..=rest.len() {
            let info = match index {
                0 => self.info(to).clone(),
                _ => self.type_of(rest[index - 1])?,
            };
            let (word, at) = window.places[index];
            let at = match window.classes[index] {
                Class::Nothing => Place::Nothing,
                Class::Memory(_) => Place::Memory(Side::Next(near(at))),
                _ => Place::Registers(window.at + (word as R)),
            };
            given.push(Argument { info, at, moved: false });
        }
        let result = given.remove(0);
        self.out.laters.push(LaterCall {
            what,
            computed,
            args: given,
            result,
            site: CallSite {
                callee: Callee::Pointer,
                shape: window.classes.clone(),
                link: Default::default(),
            },
        });
        let index = self.out.laters.len() as u32 - 1;
        self.emit(Op::Later { at: window.at, index });
        self.take_result(&window, to)
    }

    pub fn drop_part(&mut self, part: Part) -> Lowered<()> {
        match part {
            Part::Value(place) => {
                let info = self.info(place);
                if !self.db.drops(info.ty) {
                    return Ok(());
                }
                let spot = self.place(place)?;
                let pointer = self.address(spot);
                let class = match (spot.meta, &info.form) {
                    (Some(_), Form::Any) => {
                        let at = self.temp(3);
                        self.move_to(at, pointer, 3);
                        self.emit(Op::DropObject { at });
                        return Ok(());
                    }
                    (Some(_), _) => Class::Triple,
                    (None, _) => Class::Pair,
                };
                let window = self.window(vec![Class::Nothing, class]);
                self.move_to(window.at, pointer, class.words());
                let index = self.site(Callee::Code(Code::Glue(Glue::Drop(info.ty))), &window);
                self.emit(Op::Call { at: window.at, index });
            }
            Part::Block(place) => {
                let info = self.info(place);
                let spot = self.place(place)?;
                let pointer = self.load(spot, info)?;
                self.out.memory.push(Memory { at: Side::Own(0), info: info.clone() });
                let index = self.out.memory.len() as u32 - 1;
                self.emit(Op::Free { pointer, index });
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Operations of `core`

    fn core(&mut self, which: Intrinsic, of: FnRef, args: &[Operand], to: PlaceId) -> Lowered<()> {
        let result = self.info(to);
        if let Some(got) = self.common(which, of, args, result)? {
            if result.size == 0 {
                return Ok(());
            }
            let to = self.place(to)?;
            return self.store(to, result, got);
        }
        self.rare(which, Some(of), args, to)
    }

    /// An operation that `Op::Core` does
    pub fn rare(&mut self, which: Intrinsic, of: Option<FnRef>, args: &[Operand], to: PlaceId) -> Lowered<()> {
        let result = self.info(to);
        let mut given = Vec::with_capacity(args.len());
        for &arg in args {
            given.push(self.argument(arg)?);
        }
        let words = Class::of(result).words();
        let spot = if result.size > 0 { self.place(to)? } else { Spot::at(Loc::Nothing) };
        let own = match (spot.loc, words) {
            (Loc::Nothing, _) => spot,
            (_, 0) if spot.bits.is_some() => self.beside(result.size),
            (_, 0) => spot,
            _ => Spot::at(Loc::Registers(self.temp(words))),
        };
        let at = match own.loc {
            Loc::Nothing => Place::Nothing,
            Loc::Registers(first) => Place::Registers(first),
            _ => Place::Memory(self.side(own)),
        };
        let result_at = Argument { info: result.clone(), at, moved: false };
        self.out
            .cores
            .push(CoreCall { which, of, args: given, result: result_at });
        self.emit(Op::Core(self.out.cores.len() as u32 - 1));
        match own.loc {
            Loc::Registers(first) => self.store(spot, result, Got::Words(first)),
            _ if spot.bits.is_some() => self.store(spot, result, Got::Memory(own, false)),
            _ => Ok(()),
        }
    }

    /// What an operation gives that has instructions of its own. `None` for any other.
    fn common(&mut self, which: Intrinsic, of: FnRef, args: &[Operand], result: &Rc<Info>) -> Lowered<Option<Got>> {
        let math = |mode: BinOp| Some(mode);
        let unchecked = match which {
            Intrinsic::UncheckedAdd => math(BinOp::Add(Mode::Unchecked)),
            Intrinsic::UncheckedSub => math(BinOp::Sub(Mode::Unchecked)),
            Intrinsic::UncheckedMul => math(BinOp::Mul(Mode::Unchecked)),
            Intrinsic::UncheckedDiv => math(BinOp::Div(Mode::Unchecked)),
            Intrinsic::UncheckedRem => math(BinOp::Rem(Mode::Unchecked)),
            Intrinsic::UncheckedShl => math(BinOp::Shl(Mode::Unchecked)),
            Intrinsic::UncheckedShr => math(BinOp::Shr(Mode::Unchecked)),
            _ => None,
        };
        if let (Some(op), &[lhs, rhs]) = (unchecked, args) {
            let (lhs, own) = self.operand(lhs)?;
            let (rhs, other) = self.operand(rhs)?;
            return Ok(Some(Got::Words(self.binary(op, (lhs, &own), (rhs, &other))?)));
        }
        Ok(Some(match (which, args) {
            (Intrinsic::SizeOf, _) => {
                let size = self.type_in(of)?.size;
                Got::Words(self.number(size))
            }
            (Intrinsic::AlignOf | Intrinsic::Dangling, _) => {
                let align = self.type_in(of)?.align;
                match which {
                    Intrinsic::AlignOf => Got::Words(self.number(align)),
                    _ => Got::Words(self.known_pointer(Pointer::number(align))),
                }
            }
            // What is moved into the call is gone.
            (Intrinsic::Leak | Intrinsic::Prefetch, _) => {
                for &arg in args {
                    self.operand(arg)?;
                }
                Got::Nothing
            }
            (Intrinsic::Expect, &[value, ..]) => self.operand(value)?.0,
            (Intrinsic::Unreachable, _) => return Err(Undefined::Unreachable.into()),
            (Intrinsic::Len, &[slice]) => match self.operand(slice)?.0 {
                Got::Words(first) => Got::Words(first + 2),
                _ => return Err(Failure::Reported),
            },
            (Intrinsic::Slice, &[first, len]) => {
                let (Got::Words(first), _) = self.operand(first)? else { return Err(Failure::Reported) };
                let (got, own) = self.operand(len)?;
                let len = self.number_in(got, &own)?;
                let to = self.temp(3);
                self.emit(Op::Move2(to, first));
                self.emit(Op::Move(to + 2, len));
                Got::Words(to)
            }
            (Intrinsic::Offset, &[first, count]) => {
                let Ok(size) = u8::try_from(self.type_in(of)?.size) else { return Ok(None) };
                let (Got::Words(pointer), _) = self.operand(first)? else { return Err(Failure::Reported) };
                let (got, own) = self.operand(count)?;
                let index = self.number_in(got, &own)?;
                let to = self.temp(2);
                self.emit(Op::Offset { size, to, pointer, index });
                Got::Words(to)
            }
            (Intrinsic::Read | Intrinsic::ReadVolatile, &[from]) if result.size > 0 => {
                let (Got::Words(pointer), _) = self.operand(from)? else { return Err(Failure::Reported) };
                let spot = Spot::at(Loc::Behind { pointer, at: 0 });
                match Class::of(result).words() {
                    0 => Got::Memory(spot, false),
                    _ => Got::Words(self.load(spot, result)?),
                }
            }
            (Intrinsic::Write | Intrinsic::WriteVolatile, &[to, value]) if self.type_of(value)?.size > 0 => {
                let (Got::Words(pointer), _) = self.operand(to)? else { return Err(Failure::Reported) };
                let (got, own) = self.operand(value)?;
                self.store(Spot::at(Loc::Behind { pointer, at: 0 }), &own, got)?;
                Got::Nothing
            }
            (Intrinsic::Cast, &[value]) => {
                let (got, own) = self.operand(value)?;
                Got::Words(self.convert_number(got, &own, result)?)
            }
            (Intrinsic::UncheckedNeg, &[value]) => {
                let (got, own) = self.operand(value)?;
                Got::Words(self.unary(UnOp::Neg(Mode::Unchecked), got, &own)?)
            }
            _ => return Ok(None),
        }))
    }

    /// The first type among the arguments of `of`
    fn type_in(&mut self, of: FnRef) -> Lowered<Rc<Info>> {
        let args = self.db.types.list(of.args).iter();
        let ty = args.copied().find_map(Arg::as_ty).ok_or(Failure::Reported)?;
        info::info(self.db, ty).map_err(failure)
    }
}
