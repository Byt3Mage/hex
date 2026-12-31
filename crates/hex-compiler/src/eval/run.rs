//! Runs the code that `lower` makes.

use std::rc::Rc;

use hex_syntax::{span::Span, stack};

use super::{
    Limits, Pointer, Run, Stop, To, Undefined, Why,
    code::{Argument, CallSite, Callee, Class, Compiled, Failure, Kind, LaterCall, Op, Place, R, Side},
    info::{self, Form, Info},
    later::Done,
    lower::lower,
    memory::{At, AtMut, Memory, Top},
    ops,
    pointer::Base,
    values::{Given, Meta, cut},
};
use crate::{
    bodies::tree::FnRef,
    db::Db,
    mir::{
        BinOp, Compare,
        instance::{self, Code, Glue, Target},
    },
    resolve::DefId,
    source::FileId,
    types::ty::{Arg, TyId},
};

pub struct Machine<'a> {
    pub db: &'a mut Db,
    /// Those of every call that runs. The arguments of a call are in the registers of its
    /// caller too.
    pub registers: Vec<u64>,
    /// Every call that runs, outermost first. They stay as they are when one stops.
    pub frames: Vec<Frame>,
    pub limits: Limits,
    /// How many steps were taken.
    pub steps: u64,
    /// The text of the note that is being written.
    pub note: String,
}

/// A call that runs
pub struct Frame {
    pub code: Rc<Compiled>,
    /// The instruction after the one that it is at
    next: usize,
    /// Its first register
    base: usize,
    /// Where its own memory starts.
    memory: usize,
    /// The stack before it
    top: Top,
}

impl<'a> Machine<'a> {
    pub fn new(db: &'a mut Db) -> Machine<'a> {
        let limits = db.eval.limits;
        Machine {
            db,
            registers: Vec::new(),
            frames: Vec::new(),
            limits,
            steps: 0,
            note: String::new(),
        }
    }

    pub fn info(&mut self, ty: TyId) -> Run<Rc<Info>> {
        info::info(self.db, ty)
    }

    /// Runs `code`, which takes nothing. Gives a pointer to a block that has its result.
    pub fn run_whole(&mut self, code: Code) -> Run<(Pointer, Rc<Info>)> {
        let compiled = self.compiled(code)?;
        let compiled = self.db.eval.compiled[compiled as usize].clone();
        let info = compiled.result.clone();
        let memory = self.db.eval.memory.top().end();
        self.enter(compiled, 0, memory)?;
        stack::deep(|| self.run())?;
        let result = match Class::of(&info) {
            Class::Memory(_) => self.db.eval.memory.block(memory, info.size as usize, info.align),
            _ => {
                let own = self.push(&info)?;
                let given = self.given(0, &info);
                self.store(own, &info, given)?;
                own
            }
        };
        Ok((result, info))
    }

    /// The number of the code of `code`, which is made when nothing ran it before.
    fn compiled(&mut self, code: Code) -> Run<u32> {
        if let Some(&known) = self.db.eval.numbers.get(&code) {
            return Ok(known);
        }
        if let Some((file, span, _)) = self.at() {
            self.db.use_at(code, (file, span));
        }
        let made = lower(self.db, code)?;
        self.db.eval.compiled.push(Rc::new(made));
        let number = self.db.eval.compiled.len() as u32 - 1;
        self.db.eval.numbers.insert(code, number);
        Ok(number)
    }

    // ---------------------------------------------------------------------
    // Calls

    /// Starts a call whose registers start at `base`, and its own memory at `memory`.
    fn enter(&mut self, code: Rc<Compiled>, base: usize, memory: usize) -> Run<()> {
        let top = self.db.eval.memory.top();
        if code.room != [0, 0] {
            self.db.eval.memory.enter(memory, code.room, code.given.clone())?;
        }
        if self.frames.len() >= self.limits.calls {
            return Err(Why::Calls(self.limits.calls).into());
        }
        let end = base + code.registers;
        if end > self.registers.len() {
            self.registers.resize(end.next_power_of_two().max(256), 0);
        }
        if !code.blocks.is_empty() {
            let first = base + (code.first_block as usize);
            self.registers[first..(first + code.blocks.len())].fill(0);
        }
        self.frames.push(Frame { code, next: 0, base, memory, top });
        Ok(())
    }

    /// The code that a call runs, once it is found that it takes what the call gives.
    fn linked(&mut self, site: &CallSite, code: Code) -> Run<Rc<Compiled>> {
        let number = self.compiled(code)?;
        let compiled = self.db.eval.compiled[number as usize].clone();
        let (own, given) = (&compiled.shape, &site.shape);
        let gives = (own[0] == given[0]) || (own[0] == Class::Nothing);
        if !gives || (own[1..] != given[1..]) {
            return Err(Undefined::WrongFunction.into());
        }
        if let Callee::Code(_) = site.callee {
            site.link.set(Some(number));
        }
        Ok(compiled)
    }

    /// What `of`, a method of an `any(...)`, is for the type `ty` that it hides.
    fn method_of(&mut self, of: FnRef, ty: TyId) -> Target {
        if let Some(&known) = self.db.eval.dynamic.get(&(of, ty)) {
            return known;
        }
        let mut args = self.db.types.list(of.args).to_vec();
        args[0] = Arg::Ty(ty);
        let args = self.db.types.list_of(&args);
        let target = instance::resolve(self.db, FnRef { def: of.def, args });
        self.db.eval.dynamic.insert((of, ty), target);
        target
    }

    /// What `target` runs, when that is written in Hexlang.
    fn code_of(&mut self, target: Target) -> Run<Code> {
        Err(match target {
            Target::Code(code) => return Ok(code),
            Target::Foreign(def) => Why::Foreign(self.db.name_of(def)),
            Target::Unknown(def) | Target::Intrinsic(_, FnRef { def, .. }) | Target::Dynamic(FnRef { def, .. }) => {
                Why::NotYet(self.db.path(def))
            }
            Target::Pointer { .. } | Target::Later(_) => return Err(Stop::Failed),
        }
        .into())
    }

    // ---------------------------------------------------------------------
    // Where it is

    /// Where in the program the innermost call is, and whether that is in the
    /// code that was to be run. What is in `core` counts as its caller's (spec
    /// 12.5.2), and so does a function that says so (spec 4.6.29).
    pub fn at(&mut self) -> Option<(FileId, Span, bool)> {
        for index in (0..self.frames.len()).rev() {
            let frame = &self.frames[index];
            let (code, span) = (frame.code.code, frame.code.span_before(frame.next));
            let Some(own) = self.db.def_of(code) else { continue };
            let def = *self.db.def(own);
            if index > 0 {
                let is_callers =
                    matches!(code, Code::Fn(_)) && self.has_caller(index) && self.db.has_attr(own, "at_caller");
                if is_callers || (def.package == Db::CORE) {
                    continue;
                }
            }
            return Some((def.file, span, index == 0));
        }
        None
    }

    /// Whether the call that the frame `index` runs is written in the source, and names what
    /// it calls.
    fn has_caller(&self, index: usize) -> bool {
        let caller = &self.frames[index - 1];
        let is_by_value = matches!(
            caller.code.ops[caller.next - 1],
            Op::CallPointer { .. } | Op::CallMethod { .. }
        );
        !is_by_value && self.db.def_of(caller.code.code).is_some()
    }

    /// The function that runs, as the place where a `comptime` expression is.
    pub fn around(&self) -> Run<FnRef> {
        let code = self.frames.last().map(|frame| frame.code.code);
        code.and_then(|code| self.db.function_of(code)).ok_or(Stop::Failed)
    }

    pub fn static_data(&mut self, def: DefId) -> Run<super::DataId> {
        self.db.const_data(def).ok_or(Stop::Failed)
    }

    // ---------------------------------------------------------------------
    // Registers and memory

    fn pointer_in(&self, register: usize) -> Pointer {
        Pointer {
            at: self.registers[register],
            base: Base::from_bits(self.registers[register + 1]),
        }
    }

    fn set_pointer(&mut self, register: usize, pointer: Pointer) {
        self.registers[register] = pointer.at;
        self.registers[register + 1] = pointer.base.bits();
    }

    /// The value of the type `info` in the registers from `first` on.
    fn given(&self, first: usize, info: &Info) -> Given {
        match Class::of(info) {
            Class::Nothing => Given::Nothing,
            Class::Number(kind) => Given::One(Pointer::number(kind.stored(self.registers[first]))),
            Class::Memory(_) => Given::One(Pointer::number(self.registers[first])),
            Class::Pair => Given::One(self.pointer_in(first)),
            Class::Triple => {
                let third = self.registers[first + 2];
                let meta = match info.form {
                    Form::Object { .. } => Meta::Object(TyId::from_bits(third)),
                    _ => Meta::Len(third),
                };
                Given::Two(self.pointer_in(first), meta)
            }
        }
    }

    fn set_given(&mut self, first: usize, info: &Info, given: Given) -> Run<()> {
        match given {
            Given::One(pointer) => match Kind::of(info) {
                Some(kind) => self.registers[first] = kind.widen(pointer.at),
                None => self.set_pointer(first, pointer),
            },
            Given::Two(pointer, meta) => {
                self.set_pointer(first, pointer);
                self.registers[first + 2] = match meta {
                    Meta::None => 0,
                    Meta::Len(len) => len,
                    Meta::Object(ty) => ty.to_bits(),
                };
            }
            Given::Nothing | Given::Memory { .. } => return Err(Stop::Failed),
        }
        Ok(())
    }

    /// The memory of the innermost call that `side` is.
    fn side(&mut self, side: Side, size: u64, align: u64) -> Run<At> {
        match self.own(side, size) {
            Ok(own) => Ok(own.read()),
            Err(pointer) => self.reach(pointer, size, align),
        }
    }

    fn side_mut(&mut self, side: Side, size: u64, align: u64) -> Run<AtMut> {
        match self.own(side, size) {
            Ok(own) => Ok(own),
            Err(pointer) => self.reach_mut(pointer, size, align),
        }
    }

    /// The memory of the innermost call that `side` is, or the pointer that it is behind.
    #[inline]
    fn own(&self, side: Side, size: u64) -> Result<AtMut, Pointer> {
        let frame = &self.frames[self.frames.len() - 1];
        let start = match side {
            Side::Own(at) => frame.memory + (at as usize),
            Side::Next(at) => frame.memory + frame.code.room[0] + (at as usize),
            Side::At { pointer, at } => {
                return Err(self.pointer_in(frame.base + (pointer as usize)).plus(at.into()));
            }
        };
        Ok(Memory::own(start, size as usize))
    }

    /// A pointer to what `side` is. The block that it may need for that goes with the next
    /// `pop`.
    fn pointer_to(&mut self, side: Side, info: &Info) -> Pointer {
        match self.own(side, info.size) {
            Ok(own) => self.db.eval.memory.block_of(own, info.align),
            Err(pointer) => pointer,
        }
    }

    /// What a rare operation takes. `core` ends the block that it may need.
    pub fn value_of(&mut self, own: &Argument) -> Given {
        match own.at {
            Place::Nothing => Given::Nothing,
            Place::Registers(first) => {
                let base = self.frames[self.frames.len() - 1].base;
                self.given(base + (first as usize), &own.info)
            }
            Place::Memory(side) => Given::Memory {
                pointer: self.pointer_to(side, &own.info),
                moved: own.moved,
            },
        }
    }

    /// Puts what an operation gives where `result` is.
    fn set_result(&mut self, result: &Argument, to: Option<Pointer>, given: Given) -> Run<()> {
        match (result.at, given) {
            // It is there already.
            (_, Given::Nothing) | (Place::Nothing, _) => Ok(()),
            (Place::Registers(first), _) => {
                let base = self.frames[self.frames.len() - 1].base;
                self.set_given(base + (first as usize), &result.info, given)
            }
            (Place::Memory(_), _) => self.store(to.ok_or(Stop::Failed)?, &result.info, given),
        }
    }

    /// Does an operation of `core` that has no instructions of its own.
    fn core(&mut self, which: instance::Intrinsic, of: Option<FnRef>, args: &[Argument], result: &Argument) -> Run<()> {
        let top = self.db.eval.memory.top();
        let mut given = [Given::Nothing; 5];
        for (given, own) in given.iter_mut().zip(args) {
            *given = self.value_of(own);
        }
        let to = match result.at {
            Place::Memory(side) => Some(self.pointer_to(side, &result.info)),
            Place::Nothing | Place::Registers(_) => None,
        };
        let done = match (which, of) {
            (instance::Intrinsic::Lanes(what), _) => self.lanes(what, of, given, args, &result.info, to)?,
            (_, Some(of)) if which.has_lanes() && matches!(args[0].info.form, Form::Vector { .. }) => {
                self.each_lane(which, of, given, args, &result.info, to)?
            }
            (_, Some(of)) => self.intrinsic(which, of, given, args, &result.info, to)?,
            _ => return Err(Stop::Failed),
        };
        self.set_result(result, to, done)?;
        self.db.eval.memory.pop(top);
        Ok(())
    }

    /// Does what a call of computed types does. Gives the code that it runs, if any.
    fn later(&mut self, call: &LaterCall) -> Run<Option<Rc<Compiled>>> {
        let top = self.db.eval.memory.top();
        let to = match call.result.at {
            Place::Memory(side) => Some(self.pointer_to(side, &call.result.info)),
            Place::Nothing | Place::Registers(_) => None,
        };
        let code = match self.done(call)? {
            Done::Gives(given) => {
                self.set_result(&call.result, to, given)?;
                None
            }
            Done::Runs(Target::Intrinsic(which, of)) => {
                self.core(which, Some(of), &call.args, &call.result)?;
                None
            }
            Done::Runs(target) => {
                let code = self.code_of(target)?;
                Some(self.linked(&call.site, code)?)
            }
        };
        self.db.eval.memory.pop(top);
        Ok(code)
    }

    // ---------------------------------------------------------------------
    // Instructions

    /// Runs the innermost call, and all that it calls, up to the end of the outermost.
    fn run(&mut self) -> Run<()> {
        // The size of a pointer
        let word = self.db.eval.memory.word() as u64;
        let mut code: Rc<Compiled>;
        let (mut next, mut base, mut memory);
        macro_rules! resume {
            () => {
                let frame = &self.frames[self.frames.len() - 1];
                (next, base, memory) = (frame.next, frame.base, frame.memory);
                code = frame.code.clone();
            };
        }
        macro_rules! pause {
            () => {
                let last = self.frames.len() - 1;
                self.frames[last].next = next;
            };
        }
        // The value of a result, which stops this when it has none.
        macro_rules! get {
            ($found:expr) => {
                match $found {
                    Ok(found) => found,
                    Err(why) => {
                        pause!();
                        return Err(why.into());
                    }
                }
            };
        }
        macro_rules! need {
            ($holds:expr, $why:expr) => {
                if !$holds {
                    pause!();
                    return Err($why.into());
                }
            };
        }
        macro_rules! r {
            ($register:expr) => {
                self.registers[base + ($register as usize)]
            };
        }
        macro_rules! pointer {
            ($register:expr) => {
                self.pointer_in(base + ($register as usize))
            };
        }
        macro_rules! arithmetic {
            ($ty:ty, $op:ident, $to:expr, $a:expr, $b:expr) => {
                match (r!($a) as $ty).$op(r!($b) as $ty) {
                    Some(found) => r!($to) = found as i64 as u64,
                    None => need!(false, Why::Overflow),
                }
            };
        }
        // For unsigned types, whose numbers are never below zero.
        macro_rules! plain {
            ($ty:ty, $op:ident, $to:expr, $a:expr, $b:expr) => {
                match (r!($a) as $ty).$op(r!($b) as $ty) {
                    Some(found) => r!($to) = u64::from(found),
                    None => need!(false, Why::Overflow),
                }
            };
        }
        macro_rules! load {
            ($to:expr, $pointer:expr, $at:expr, $size:expr, $as:ty) => {{
                let at = get!(self.reach(pointer!($pointer).plus($at.into()), $size, $size));
                r!($to) = get!(self.db.eval.memory.number(at)) as $as as i64 as u64;
            }};
        }
        macro_rules! load_own {
            ($to:expr, $at:expr, $size:expr, $as:ty) => {{
                let at = Memory::own(memory + ($at as usize), $size).read();
                r!($to) = get!(self.db.eval.memory.number(at)) as $as as i64 as u64;
            }};
        }
        macro_rules! store {
            ($value:expr, $pointer:expr, $at:expr, $size:expr) => {{
                let at = get!(self.reach_mut(pointer!($pointer).plus($at.into()), $size, $size));
                self.db.eval.memory.set_number(at, r!($value));
            }};
        }
        macro_rules! store_own {
            ($value:expr, $at:expr, $size:expr) => {
                self.db
                    .eval
                    .memory
                    .set_number(Memory::own(memory + ($at as usize), $size), r!($value))
            };
        }
        // A pointer that is read is not 0.
        macro_rules! take_pointer {
            ($to:expr, $at:expr) => {{
                let found = get!(self.db.eval.memory.pointer($at));
                if found == Pointer::number(0) {
                    pause!();
                    return Err(self.no_value(0));
                }
                self.set_pointer(base + ($to as usize), found);
            }};
        }
        macro_rules! call {
            ($code:expr, $at:expr) => {{
                let called = $code;
                pause!();
                self.enter(called, base + ($at as usize), memory + code.room[0])?;
                resume!();
            }};
        }

        resume!();
        loop {
            let op = code.ops[next];
            next += 1;
            match op {
                Op::Move(to, from) => r!(to) = r!(from),
                Op::Move2(to, from) => {
                    (r!(to), r!(to + 1)) = (r!(from), r!(from + 1));
                }
                Op::Move3(to, from) => {
                    (r!(to), r!(to + 1), r!(to + 2)) = (r!(from), r!(from + 1), r!(from + 2));
                }
                Op::Small(to, number) => r!(to) = i64::from(number) as u64,
                Op::Word { to, index } => r!(to) = code.words[index as usize],
                Op::Computed { to, index } => {
                    let own = &code.computed[index as usize];
                    let id = match own.known.get() {
                        Some(known) => known,
                        None => {
                            let id = get!(self.db.value_of(own.code).ok_or(Stop::Failed));
                            own.known.set(Some(id));
                            id
                        }
                    };
                    self.set_pointer(base + (to as usize), Pointer::to(To::Data(id)));
                }

                Op::AddI32(to, a, b) => arithmetic!(i32, checked_add, to, a, b),
                Op::SubI32(to, a, b) => arithmetic!(i32, checked_sub, to, a, b),
                Op::MulI32(to, a, b) => arithmetic!(i32, checked_mul, to, a, b),
                Op::AddU32(to, a, b) => plain!(u32, checked_add, to, a, b),
                Op::SubU32(to, a, b) => plain!(u32, checked_sub, to, a, b),
                Op::MulU32(to, a, b) => plain!(u32, checked_mul, to, a, b),
                Op::AddI64(to, a, b) => arithmetic!(i64, checked_add, to, a, b),
                Op::SubI64(to, a, b) => arithmetic!(i64, checked_sub, to, a, b),
                Op::MulI64(to, a, b) => arithmetic!(i64, checked_mul, to, a, b),
                Op::AddU64(to, a, b) => plain!(u64, checked_add, to, a, b),
                Op::SubU64(to, a, b) => plain!(u64, checked_sub, to, a, b),
                Op::MulU64(to, a, b) => plain!(u64, checked_mul, to, a, b),
                Op::WrapAdd32(to, a, b) => r!(to) = (r!(a) as u32).wrapping_add(r!(b) as u32).into(),
                Op::WrapSub32(to, a, b) => r!(to) = (r!(a) as u32).wrapping_sub(r!(b) as u32).into(),
                Op::WrapMul32(to, a, b) => r!(to) = (r!(a) as u32).wrapping_mul(r!(b) as u32).into(),
                Op::WrapAdd64(to, a, b) => r!(to) = r!(a).wrapping_add(r!(b)),
                Op::WrapSub64(to, a, b) => r!(to) = r!(a).wrapping_sub(r!(b)),
                Op::WrapMul64(to, a, b) => r!(to) = r!(a).wrapping_mul(r!(b)),
                Op::And(to, a, b) => r!(to) = r!(a) & r!(b),
                Op::Or(to, a, b) => r!(to) = r!(a) | r!(b),
                Op::Xor(to, a, b) => r!(to) = r!(a) ^ r!(b),
                Op::Math { op, kind, to, by } => r!(to) = get!(ops::binary(op, kind, r!(to), r!(by))),
                Op::Unary { op, kind, to } => r!(to) = get!(ops::unary(op, kind, r!(to))),
                Op::Widen { kind, to, value } => r!(to) = kind.widen(r!(value)),
                Op::Convert { from, kind, to, value } => r!(to) = ops::convert(from, kind, r!(value)),
                Op::Equal(to, a, b) => r!(to) = (r!(a) == r!(b)).into(),
                Op::NotEqual(to, a, b) => r!(to) = (r!(a) != r!(b)).into(),
                Op::LessS(to, a, b) => r!(to) = ((r!(a) as i64) < (r!(b) as i64)).into(),
                Op::LessU(to, a, b) => r!(to) = (r!(a) < r!(b)).into(),
                Op::LessEqualS(to, a, b) => r!(to) = ((r!(a) as i64) <= (r!(b) as i64)).into(),
                Op::LessEqualU(to, a, b) => r!(to) = (r!(a) <= r!(b)).into(),
                Op::ComparePointers { how, to, a, b } => {
                    r!(to) = get!(ops::compare_pointers(how, pointer!(a), pointer!(b))).into();
                }
                Op::CompareWide { how, to, a, b } => {
                    let is_same = (pointer!(a) == pointer!(b)) && (r!(a + 2) == r!(b + 2));
                    r!(to) = match how {
                        Compare::Eq => is_same.into(),
                        Compare::Ne => (!is_same).into(),
                        _ => get!(Err(Stop::from(Why::PointerOrder))),
                    };
                }

                Op::Local { to, index } => {
                    let register = code.first_block + (index as R);
                    if r!(register) == 0 {
                        let own = code.blocks[index as usize];
                        let start = memory + (own.at as usize);
                        r!(register) = self.db.eval.memory.block(start, own.size, own.align).base.bits();
                    }
                    (r!(to), r!(to + 1)) = (0, r!(register));
                }
                Op::Add { to, pointer, by } => {
                    self.set_pointer(base + (to as usize), pointer!(pointer).plus(by.into()));
                }
                Op::Index { size, to, pointer, index } => {
                    let by = r!(index).wrapping_mul(size.into());
                    self.set_pointer(base + (to as usize), pointer!(pointer).plus(by));
                }
                Op::Offset { size, to, pointer, index } => {
                    let by = (r!(index) as i64).checked_mul(size.into());
                    let moved = get!(self.offset(pointer!(pointer), by));
                    self.set_pointer(base + (to as usize), moved);
                }
                Op::CheckRef { align, pointer, size } => {
                    get!(self.check_reference(pointer!(pointer), size.into(), 1 << align));
                }
                Op::CheckSlice { align, pointer, size } => {
                    let size = u64::from(size).saturating_mul(r!(pointer + 2));
                    get!(self.check_reference(pointer!(pointer), size, 1 << align));
                }
                Op::CheckAny { pointer, index } => {
                    let info = &code.memory[index as usize].info;
                    let (size, align) = match &info.form {
                        Form::Any => {
                            let own = get!(self.info(TyId::from_bits(r!(pointer + 2))));
                            (own.size, own.align)
                        }
                        Form::Slice(elem) => (elem.size.saturating_mul(r!(pointer + 2)), elem.align),
                        _ => (info.size, info.align),
                    };
                    get!(self.check_reference(pointer!(pointer), size, align));
                }
                Op::Erased(to, ty) => r!(to) = self.db.types.erase(TyId::from_bits(r!(ty))).to_bits(),
                Op::TypeIdOf(to, ty) => r!(to) = self.db.type_id(TyId::from_bits(r!(ty))),

                Op::Bounds { index, len } => {
                    let (index, len) = (r!(index), r!(len));
                    need!(index < len, Why::Index { index, len });
                }
                Op::BoundsRange { start, end, len } => {
                    let (start, end, len) = (r!(start), r!(end), r!(len));
                    need!((start <= end) && (end <= len), Why::Range { start, end, len });
                }
                Op::Within { index, len } => need!(r!(index) < r!(len), Undefined::Unchecked),
                Op::WithinRange { start, end, len } => {
                    need!((r!(start) <= r!(end)) && (r!(end) <= r!(len)), Undefined::Unchecked);
                }
                Op::CutAt { text, at } => {
                    let at = r!(at);
                    if at < r!(text + 2) {
                        let byte = get!(self.read_number(pointer!(text).plus(at), 1, 1));
                        // Every byte of a character but its first starts so.
                        need!((byte & 0xc0) != 0x80, Why::CharBoundary);
                    }
                }
                Op::Check { kind, to, value } => {
                    let stored = r!(value);
                    if !kind.has(stored) {
                        pause!();
                        return Err(self.no_value(stored));
                    }
                    r!(to) = kind.widen(stored);
                }
                Op::CheckIn { value } => {
                    pause!();
                    self.check_in(r!(value))?;
                }
                Op::Variant { tag, count } => {
                    let tag = r!(tag);
                    if tag >= u64::from(count) {
                        pause!();
                        return Err(self.no_variant(tag));
                    }
                }
                Op::VariantAny { tag, index } => {
                    let info = &code.memory[index as usize].info;
                    let tag = r!(tag);
                    let is_one = matches!(&info.form, Form::Union(tags) if tags.values.contains(&tag));
                    if !is_one {
                        pause!();
                        return Err(self.invalid(format!("the tag {tag}"), info));
                    }
                }

                Op::Load1 { to, pointer, at } => load!(to, pointer, at, 1, u64),
                Op::Load2 { to, pointer, at } => load!(to, pointer, at, 2, u64),
                Op::Load4 { to, pointer, at } => load!(to, pointer, at, 4, u64),
                Op::Load8 { to, pointer, at } => load!(to, pointer, at, 8, u64),
                Op::Load1S { to, pointer, at } => load!(to, pointer, at, 1, i8),
                Op::Load2S { to, pointer, at } => load!(to, pointer, at, 2, i16),
                Op::Load4S { to, pointer, at } => load!(to, pointer, at, 4, i32),
                Op::LoadPair { to, pointer, at } => {
                    let at = get!(self.reach(pointer!(pointer).plus(at.into()), word, word));
                    take_pointer!(to, at);
                }
                Op::LoadTriple { to, pointer, at } => {
                    let at = get!(self.reach(pointer!(pointer).plus(at.into()), 2 * word, word));
                    let len = get!(self.db.eval.memory.number(at.part(word as usize, word as usize)));
                    take_pointer!(to, at);
                    r!(to + 2) = len;
                }
                Op::Store1 { value, pointer, at } => store!(value, pointer, at, 1),
                Op::Store2 { value, pointer, at } => store!(value, pointer, at, 2),
                Op::Store4 { value, pointer, at } => store!(value, pointer, at, 4),
                Op::Store8 { value, pointer, at } => store!(value, pointer, at, 8),
                Op::StorePair { value, pointer, at } => {
                    let at = get!(self.reach_mut(pointer!(pointer).plus(at.into()), word, word));
                    self.db.eval.memory.set_pointer(at, pointer!(value));
                }
                Op::StoreTriple { value, pointer, at } => {
                    let at = get!(self.reach_mut(pointer!(pointer).plus(at.into()), 2 * word, word));
                    self.db.eval.memory.set_pointer(at, pointer!(value));
                    self.db
                        .eval
                        .memory
                        .set_number(at.part(word as usize, word as usize), r!(value + 2));
                }

                Op::LoadOwn1 { to, at } => load_own!(to, at, 1, u64),
                Op::LoadOwn2 { to, at } => load_own!(to, at, 2, u64),
                Op::LoadOwn4 { to, at } => load_own!(to, at, 4, u64),
                Op::LoadOwn8 { to, at } => load_own!(to, at, 8, u64),
                Op::LoadOwn1S { to, at } => load_own!(to, at, 1, i8),
                Op::LoadOwn2S { to, at } => load_own!(to, at, 2, i16),
                Op::LoadOwn4S { to, at } => load_own!(to, at, 4, i32),
                Op::LoadOwnPair { to, at } => {
                    take_pointer!(to, Memory::own(memory + (at as usize), word as usize).read());
                }
                Op::LoadOwnTriple { to, at } => {
                    let at = Memory::own(memory + (at as usize), 2 * (word as usize)).read();
                    let len = get!(self.db.eval.memory.number(at.part(word as usize, word as usize)));
                    take_pointer!(to, at);
                    r!(to + 2) = len;
                }
                Op::StoreOwn1 { value, at } => store_own!(value, at, 1),
                Op::StoreOwn2 { value, at } => store_own!(value, at, 2),
                Op::StoreOwn4 { value, at } => store_own!(value, at, 4),
                Op::StoreOwn8 { value, at } => store_own!(value, at, 8),
                Op::StoreOwnPair { value, at } => {
                    let at = Memory::own(memory + (at as usize), word as usize);
                    self.db.eval.memory.set_pointer(at, pointer!(value));
                }
                Op::StoreOwnTriple { value, at } => {
                    let at = Memory::own(memory + (at as usize), 2 * (word as usize));
                    self.db.eval.memory.set_pointer(at, pointer!(value));
                    self.db
                        .eval
                        .memory
                        .set_number(at.part(word as usize, word as usize), r!(value + 2));
                }

                Op::LoadAny { to, index } => {
                    let own = &code.memory[index as usize];
                    let at = get!(self.side(own.at, own.info.size, own.info.align));
                    let given = get!(self.words_at(at, &own.info));
                    get!(self.set_given(base + (to as usize), &own.info, given));
                }
                Op::StoreAny { value, index } => {
                    let own = &code.memory[index as usize];
                    let at = get!(self.side_mut(own.at, own.info.size, own.info.align));
                    let given = self.given(base + (value as usize), &own.info);
                    self.set_words_at(at, &own.info, given);
                }
                Op::TagAny { to, index } => {
                    let own = &code.memory[index as usize];
                    let at = get!(self.side(own.at, own.info.size, own.info.align));
                    r!(to) = get!(self.tag_in(at, &own.info)).0;
                }
                Op::Clear(index) => {
                    let own = &code.memory[index as usize];
                    let at = get!(self.side_mut(own.at, own.info.size, 1));
                    self.db.eval.memory.forget(at);
                }
                Op::Zero(index) => {
                    let own = &code.memory[index as usize];
                    let at = get!(self.side_mut(own.at, own.info.size, own.info.align));
                    self.db.eval.memory.set_zero(at);
                }
                Op::Copy(index) => {
                    let own = code.copies[index as usize];
                    let from = get!(self.side(own.from, own.size, own.align));
                    let to = get!(self.side_mut(own.to, own.size, own.align));
                    self.db.eval.memory.copy(to, from);
                    if own.moved && !to.read().overlaps(from) {
                        let from = get!(self.side_mut(own.from, own.size, 1));
                        self.db.eval.memory.forget(from);
                    }
                }
                Op::Repeat(index) => {
                    let own = code.repeats[index as usize];
                    let at = get!(self.side_mut(own.at, own.size, 1));
                    // What is written so far is copied behind itself.
                    let (mut done, size) = (own.elem as usize, own.size as usize);
                    while (done < size) && (done > 0) {
                        let more = done.min(size - done);
                        self.db.eval.memory.copy(at.part(done, more), at.read().part(0, more));
                        done += more;
                    }
                }
                Op::End(index) => {
                    let register = code.first_block + (index as R);
                    let own = code.blocks[index as usize];
                    let ended = Base::from_bits(r!(register));
                    if !ended.is_none() {
                        let next = self.db.eval.memory.end(Pointer { base: ended, at: 0 });
                        r!(register) = next.base.bits();
                    } else if own.size > 0 {
                        let at = Memory::own(memory + (own.at as usize), own.size);
                        self.db.eval.memory.forget(at);
                    }
                }

                Op::GetBits { from, to, whole, width } => r!(to) = width.widen(r!(whole) >> from),
                Op::SetBits { from, whole, value, width } => {
                    let mask = (u64::MAX >> (64 - width.bits())) << from;
                    r!(whole) = (r!(whole) & !mask) | ((r!(value) << from) & mask);
                }

                Op::Steps(count) => {
                    self.steps += u64::from(count);
                    need!(self.steps <= self.limits.steps, Why::Steps(self.limits.steps));
                }
                Op::Goto(to) => next = to as usize,
                Op::If(on, to) => {
                    if r!(on) != 0 {
                        next = to as usize;
                    }
                }
                Op::IfNot(on, to) => {
                    if r!(on) == 0 {
                        next = to as usize;
                    }
                }
                Op::Switch { on, index } => {
                    let (own, on) = (&code.switches[index as usize], r!(on));
                    let found = own.cases.binary_search_by_key(&on, |&(case, _)| case);
                    next = found.map_or(own.otherwise, |at| own.cases[at].1) as usize;
                }
                Op::Call { at, index } => {
                    let site = &code.calls[index as usize];
                    let called = match (site.link.get(), site.callee) {
                        (Some(number), _) => self.db.eval.compiled[number as usize].clone(),
                        (None, Callee::Code(own)) => {
                            pause!();
                            self.linked(site, own)?
                        }
                        _ => get!(Err(Stop::Failed)),
                    };
                    call!(called, at);
                }
                Op::CallPointer { at, callee, index } => {
                    let site = &code.calls[index as usize];
                    let callee = pointer!(callee);
                    pause!();
                    let own = match callee.base.to() {
                        To::Fn(own) if callee.at == 0 => self.db.code(own),
                        To::Foreign(def) => return Err(Why::Foreign(self.db.name_of(def)).into()),
                        _ => return Err(Undefined::WrongFunction.into()),
                    };
                    let called = self.linked(site, own)?;
                    call!(called, at);
                }
                Op::CallMethod { at, ty, index } => {
                    let site = &code.calls[index as usize];
                    let ty = TyId::from_bits(r!(ty));
                    pause!();
                    let Callee::Method(of) = site.callee else { return Err(Stop::Failed) };
                    let target = self.method_of(of, ty);
                    let own = self.code_of(target)?;
                    let called = self.linked(site, own)?;
                    call!(called, at);
                }
                Op::DropObject { at } => {
                    let ty = TyId::from_bits(r!(at + 2));
                    if self.db.drops(ty) {
                        pause!();
                        let number = self.compiled(Code::Glue(Glue::Drop(ty)))?;
                        let called = self.db.eval.compiled[number as usize].clone();
                        call!(called, at);
                    }
                }
                Op::Later { at, index } => {
                    pause!();
                    if let Some(called) = self.later(&code.laters[index as usize])? {
                        call!(called, at);
                    }
                }
                Op::Core(index) => {
                    let own = &code.cores[index as usize];
                    pause!();
                    self.core(own.which, own.of, &own.args, &own.result)?;
                }
                Op::Free { pointer, index } => {
                    let info = &code.memory[index as usize].info;
                    let given = self.given(base + (pointer as usize), info);
                    let (own, meta) = match given {
                        Given::Two(own, meta) => (own, meta),
                        _ => (pointer!(pointer), Meta::None),
                    };
                    let (size, align) = get!(self.size_of(info, meta));
                    if size > 0 {
                        get!(self.db.eval.memory.free(own, size, align));
                    }
                }
                Op::Return => {
                    let done = self.frames.pop();
                    match done {
                        Some(done) if !self.frames.is_empty() => self.db.eval.memory.pop(done.top),
                        // The result may be in the memory of the outermost.
                        _ => return Ok(()),
                    }
                    resume!();
                }
                Op::Fail(index) => {
                    pause!();
                    return Err(match &code.fails[index as usize] {
                        Failure::Why(why) => Stop::Why(why.clone()),
                        Failure::Reported => Stop::Failed,
                    });
                }
            }
        }
    }

    /// `pointer` moved by so many bytes, which it must stay in its block with. `None` is more
    /// than 64 bits can say.
    pub fn offset(&mut self, pointer: Pointer, by: Option<i64>) -> Run<Pointer> {
        let by = by.ok_or(Undefined::LeavesBlock)?;
        let len = match pointer.base.to() {
            To::Fn(_) | To::Vtable(_) | To::Foreign(_) => 0,
            _ if by == 0 => return Ok(pointer),
            To::Nothing => return Err(Undefined::LeavesBlock.into()),
            _ => {
                let own = self.with_data(pointer)?;
                self.db.eval.memory.size_of(own)?
            }
        };
        let moved = pointer.plus(by as u64);
        match moved.at <= len {
            true => Ok(moved),
            false => Err(Undefined::LeavesBlock.into()),
        }
    }

    /// What the instruction that runs read is no value of its type.
    #[cold]
    fn no_value(&mut self, found: u64) -> Stop {
        self.not_in_type(found.to_string())
    }

    #[cold]
    fn no_variant(&mut self, tag: u64) -> Stop {
        self.not_in_type(format!("the tag {tag}"))
    }

    /// Whether `found` is a value of the pattern type that the operation before is of.
    fn check_in(&mut self, found: u64) -> Run<()> {
        let ty = self.frames.last().and_then(|frame| frame.code.type_before(frame.next));
        let info = self.info(ty.ok_or(Stop::Failed)?)?;
        self.check_number(cut(found, info.size), &info)
    }

    fn not_in_type(&mut self, found: String) -> Stop {
        let ty = self.frames.last().and_then(|frame| frame.code.type_before(frame.next));
        match ty.map(|ty| self.info(ty)) {
            Some(Ok(info)) => self.invalid(found, &info),
            Some(Err(stop)) => stop,
            None => Stop::Failed,
        }
    }

    /// `a op b`, of values that a rare operation has.
    pub fn combine(&mut self, op: BinOp, a: Given, b: Given, info: &Info) -> Run<Given> {
        if let (BinOp::Compare(how), Given::One(x), Given::One(y)) = (op, a, b)
            && !(x.base.is_none() && y.base.is_none())
        {
            let found = ops::compare_pointers(how, x, y)?;
            return Ok(Given::One(Pointer::number(found.into())));
        }
        let kind = Kind::of(info).unwrap_or(Kind::U64);
        let (a, b) = (self.as_number(a, info)?, self.as_number(b, info)?);
        let found = ops::binary(op, kind, kind.widen(a), kind.widen(b))?;
        let found = if let BinOp::Compare(_) = op { found } else { kind.stored(found) };
        Ok(Given::One(Pointer::number(found)))
    }
}
