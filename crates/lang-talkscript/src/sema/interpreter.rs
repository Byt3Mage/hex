use std::rc::Rc;

use errset::{errors, fail, set, try_};

use thiserror::Error;

use crate::syntax::symbol::Symbol;

use super::{
    def::DefId,
    intern::Idx,
    mir::{
        AggregateKind, BinOp, BlockId, Body, Callee, CastKind, ConstVal, Constant, Instance, Intrinsic, Local, Operand,
        Place, Projection, Rvalue, Statement, StatementKind, Terminator, TerminatorKind, TrapReason, UnOp,
    },
    ty::{ConstKind, ConstValue, FloatTy, IntTy, TyCtxt, TyId, TyKind},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("comptime evaluation trapped: {0:?}")]
pub struct Trapped(pub TrapReason);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("invalid MIR during comptime evaluation: {0}")]
pub struct InvalidMir(pub &'static str);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("no MIR body is available for definition #{}", .0.index())]
pub struct MissingBody(pub DefId);

errors! {
    pub StepLimitExceeded = "comptime evaluation exceeded its step limit";
    pub StackOverflow = "comptime evaluation exceeded its call depth limit";
    pub AllocationTooLarge = "comptime allocation exceeds the size limit";
}

pub type EvalError = set!(
    Trapped,
    InvalidMir,
    MissingBody,
    StepLimitExceeded,
    StackOverflow,
    AllocationTooLarge
);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Root {
    Heap(u32),
    /// A local of the frame with this serial number. Serials are never reused.
    Frame {
        serial: u64,
        local: Local,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PathElem {
    Field(u32),
    Index(u64),
    Payload,
}

/// Address of a value: an allocation or frame local, the generation it was
/// taken at, and a path to an interior element.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Pointer {
    pub root: Root,
    pub generation: u32,
    pub path: Vec<PathElem>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Uninit,
    Int {
        value: i128,
        ty: IntTy,
    },
    Float {
        value: f64,
        ty: FloatTy,
    },
    Bool(bool),
    Char(char),
    Str(Symbol),
    Void,
    Type(TyId),
    Fn(Instance),
    /// Struct fields or array elements, in order.
    Aggregate(Vec<Value>),
    Union {
        field: u32,
        value: Box<Value>,
    },
    Optional(Option<Box<Value>>),
    /// Owned pointer `*T`; always the root of a heap allocation.
    Ptr(Pointer),
    /// Reference `&T` or `&mut T`.
    Ref(Pointer),
}

/// Supplies MIR bodies for function instances.
pub trait BodySource {
    fn body(&mut self, instance: &Instance) -> Option<Rc<Body>>;
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Statements plus terminators executed per `eval`.
    pub max_steps: u64,
    pub max_depth: usize,
    /// Largest element count for a single slice allocation.
    pub max_slice_len: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_steps: 10_000_000,
            max_depth: 1024,
            max_slice_len: 1 << 24,
        }
    }
}

#[derive(Debug)]
struct HeapSlot {
    generation: u32,
    /// `None` once freed.
    value: Option<Value>,
}

#[derive(Debug)]
struct Frame {
    body: Rc<Body>,
    serial: u64,
    locals: Vec<Value>,
    local_gens: Vec<u32>,
    block: BlockId,
    stmt: usize,
    /// Destination and continuation of the call this frame is waiting on.
    pending: Option<(Place, Option<BlockId>)>,
}

/// Executes MIR at compile time. The heap persists across `eval` calls, so
/// pointers in a returned value stay readable through `read`.
pub struct Interpreter<'a, S: BodySource> {
    tcx: &'a TyCtxt,
    source: &'a mut S,
    limits: Limits,
    frames: Vec<Frame>,
    heap: Vec<HeapSlot>,
    next_serial: u64,
    steps: u64,
}

impl<'a, S: BodySource> Interpreter<'a, S> {
    pub fn new(tcx: &'a TyCtxt, source: &'a mut S, limits: Limits) -> Self {
        Self {
            tcx,
            source,
            limits,
            frames: Vec::new(),
            heap: Vec::new(),
            next_serial: 0,
            steps: 0,
        }
    }

    pub fn eval(&mut self, instance: Instance, args: Vec<Value>) -> Result<Value, EvalError> {
        self.frames.clear();
        self.steps = 0;
        try_!(self.push_frame(instance, args));
        let result = self.run();
        self.frames.clear();
        result
    }

    fn run(&mut self) -> Result<Value, EvalError> {
        loop {
            self.steps += 1;
            if self.steps > self.limits.max_steps {
                fail!(StepLimitExceeded);
            }
            let (body, block_id, stmt_index) = {
                let frame = try_!(self.top());
                (Rc::clone(&frame.body), frame.block, frame.stmt)
            };
            let Some(block) = body.blocks.get(block_id.index()) else {
                fail!(InvalidMir("jump to a nonexistent block"));
            };
            if let Some(stmt) = block.stmts.get(stmt_index) {
                try_!(self.exec_statement(stmt));
                try_!(self.top_mut()).stmt += 1;
                continue;
            }
            let Some(terminator) = &block.terminator else {
                fail!(InvalidMir("block has no terminator"));
            };
            if let Some(value) = try_!(self.exec_terminator(terminator)) {
                return Ok(value);
            }
        }
    }

    fn top(&self) -> Result<&Frame, InvalidMir> {
        self.frames.last().ok_or(InvalidMir("no active frame"))
    }

    fn top_mut(&mut self) -> Result<&mut Frame, InvalidMir> {
        self.frames.last_mut().ok_or(InvalidMir("no active frame"))
    }

    fn push_frame(
        &mut self,
        instance: Instance,
        args: Vec<Value>,
    ) -> Result<(), set!(InvalidMir, MissingBody, StackOverflow)> {
        if self.frames.len() >= self.limits.max_depth {
            fail!(StackOverflow);
        }
        let Some(body) = self.source.body(&instance) else {
            fail!(MissingBody(instance.def));
        };
        if args.len() != (body.arg_count as usize) {
            fail!(InvalidMir("argument count does not match the callee"));
        }
        let mut locals = vec![Value::Uninit; body.locals.len()];
        for (slot, arg) in locals.iter_mut().skip(1).zip(args) {
            *slot = arg;
        }
        let local_gens = vec![0; body.locals.len()];
        let serial = self.next_serial;
        self.next_serial += 1;
        self.frames.push(Frame {
            body,
            serial,
            locals,
            local_gens,
            block: BlockId::ENTRY,
            stmt: 0,
            pending: None,
        });
        Ok(())
    }

    fn jump(&mut self, target: BlockId) -> Result<(), InvalidMir> {
        let frame = self.top_mut()?;
        frame.block = target;
        frame.stmt = 0;
        Ok(())
    }

    /// Pops the current frame. Returns the value when the outermost frame returns.
    fn do_return(&mut self) -> Result<Option<Value>, set!(Trapped, InvalidMir)> {
        let Some(frame) = self.frames.pop() else {
            fail!(InvalidMir("return with no active frame"));
        };
        let value = match frame.locals.first() {
            Some(Value::Uninit) | None => {
                let returns_void = frame
                    .body
                    .locals
                    .first()
                    .is_some_and(|decl| matches!(self.tcx.kind(decl.ty), TyKind::Void));
                if !returns_void {
                    fail!(InvalidMir("return place is uninitialized"));
                }
                Value::Void
            }
            Some(value) => value.clone(),
        };
        if self.frames.is_empty() {
            return Ok(Some(value));
        }
        let pending = try_!(self.top_mut()).pending.take();
        let Some((dest, target)) = pending else {
            fail!(InvalidMir("return to a frame with no pending call"));
        };
        let pointer = try_!(self.resolve_place(&dest));
        try_!(self.write(&pointer, value));
        let Some(target) = target else {
            fail!(InvalidMir("a diverging call returned"));
        };
        try_!(self.jump(target));
        Ok(None)
    }

    fn reset_local(&mut self, local: Local, end_scope: bool) -> Result<(), InvalidMir> {
        let frame = self.top_mut()?;
        let index = local.index();
        let (Some(slot), Some(generation)) = (frame.locals.get_mut(index), frame.local_gens.get_mut(index)) else {
            return Err(InvalidMir("storage marker for an undeclared local"));
        };
        *slot = Value::Uninit;
        if end_scope {
            *generation = generation.wrapping_add(1);
        }
        Ok(())
    }

    fn exec_statement(&mut self, stmt: &Statement) -> Result<(), set!(Trapped, InvalidMir, AllocationTooLarge)> {
        match &stmt.kind {
            StatementKind::Assign(place, rvalue) => {
                let value = try_!(self.eval_rvalue(rvalue));
                let pointer = try_!(self.resolve_place(place));
                try_!(self.write(&pointer, value));
            }
            StatementKind::StorageLive(local) => try_!(self.reset_local(*local, false)),
            StatementKind::StorageDead(local) => try_!(self.reset_local(*local, true)),
            StatementKind::Nop => {}
        }
        Ok(())
    }

    fn exec_terminator(&mut self, terminator: &Terminator) -> Result<Option<Value>, EvalError> {
        match &terminator.kind {
            TerminatorKind::Goto(target) => try_!(self.jump(*target)),
            TerminatorKind::SwitchInt { discr, targets, otherwise } => {
                let value = try_!(self.eval_operand(discr));
                let key = try_!(switch_key(&value));
                let target = targets
                    .iter()
                    .find(|(candidate, _)| *candidate == key)
                    .map_or(*otherwise, |(_, block)| *block);
                try_!(self.jump(target));
            }
            TerminatorKind::Return => return Ok(try_!(self.do_return())),
            TerminatorKind::Unreachable => fail!(InvalidMir("reached unreachable code")),
            TerminatorKind::Call { callee, args, dest, target } => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(try_!(self.eval_operand(arg)));
                }
                let instance = match callee {
                    Callee::Intrinsic(intrinsic) => {
                        let result = try_!(self.intrinsic(*intrinsic, values));
                        let pointer = try_!(self.resolve_place(dest));
                        try_!(self.write(&pointer, result));
                        let Some(target) = target else {
                            fail!(InvalidMir("intrinsic call without a continuation"));
                        };
                        try_!(self.jump(*target));
                        return Ok(None);
                    }
                    Callee::Fn(instance) => instance.clone(),
                    Callee::Indirect(operand) => match try_!(self.eval_operand(operand)) {
                        Value::Fn(instance) => instance,
                        _ => fail!(InvalidMir("indirect call of a non-function value")),
                    },
                };
                try_!(self.top_mut()).pending = Some((dest.clone(), *target));
                try_!(self.push_frame(instance, values));
            }
            TerminatorKind::Drop { place, target } => {
                let pointer = try_!(self.resolve_place(place));
                let value = try_!(self.read_raw(&pointer));
                try_!(self.drop_value(value));
                try_!(self.write(&pointer, Value::Uninit));
                try_!(self.jump(*target));
            }
            TerminatorKind::Assert { cond, expected, reason, target } => {
                let Value::Bool(actual) = try_!(self.eval_operand(cond)) else {
                    fail!(InvalidMir("assert condition is not a bool"));
                };
                if actual != *expected {
                    fail!(Trapped(*reason));
                }
                try_!(self.jump(*target));
            }
            TerminatorKind::Trap(reason) => fail!(Trapped(*reason)),
        }
        Ok(None)
    }

    // -- places and memory ---------------------------------------------------

    fn resolve_place(&self, place: &Place) -> Result<Pointer, set!(Trapped, InvalidMir)> {
        let frame = try_!(self.top());
        let Some(generation) = frame.local_gens.get(place.local.index()).copied() else {
            fail!(InvalidMir("place refers to an undeclared local"));
        };
        let mut pointer = Pointer {
            root: Root::Frame { serial: frame.serial, local: place.local },
            generation,
            path: Vec::new(),
        };
        for projection in &place.projection {
            match projection {
                Projection::Field(index) => pointer.path.push(PathElem::Field(*index)),
                Projection::ConstIndex(index) => pointer.path.push(PathElem::Index(*index)),
                Projection::Index(local) => {
                    let index_place = try_!(self.resolve_place(&Place::local(*local)));
                    let index = try_!(index_value(&try_!(self.read(&index_place))));
                    pointer.path.push(PathElem::Index(index));
                }
                Projection::OptionalPayload => pointer.path.push(PathElem::Payload),
                Projection::Deref => {
                    pointer = match try_!(self.read(&pointer)) {
                        Value::Ptr(target) | Value::Ref(target) => target,
                        _ => fail!(InvalidMir("dereference of a non-pointer value")),
                    };
                }
            }
        }
        Ok(pointer)
    }

    fn root_ref(&self, pointer: &Pointer) -> Result<&Value, set!(Trapped, InvalidMir)> {
        match pointer.root {
            Root::Heap(index) => {
                let Some(slot) = self.heap.get(index as usize) else {
                    fail!(InvalidMir("pointer to a nonexistent allocation"));
                };
                if slot.generation != pointer.generation {
                    fail!(Trapped(TrapReason::StaleReference));
                }
                match &slot.value {
                    Some(value) => Ok(value),
                    None => fail!(Trapped(TrapReason::StaleReference)),
                }
            }
            Root::Frame { serial, local } => {
                let Some(frame) = self.frames.iter().rev().find(|frame| frame.serial == serial) else {
                    fail!(Trapped(TrapReason::StaleReference));
                };
                if frame.local_gens.get(local.index()).copied() != Some(pointer.generation) {
                    fail!(Trapped(TrapReason::StaleReference));
                }
                match frame.locals.get(local.index()) {
                    Some(value) => Ok(value),
                    None => fail!(InvalidMir("pointer to an undeclared local")),
                }
            }
        }
    }

    fn root_mut(&mut self, pointer: &Pointer) -> Result<&mut Value, set!(Trapped, InvalidMir)> {
        match pointer.root {
            Root::Heap(index) => {
                let Some(slot) = self.heap.get_mut(index as usize) else {
                    fail!(InvalidMir("pointer to a nonexistent allocation"));
                };
                if slot.generation != pointer.generation {
                    fail!(Trapped(TrapReason::StaleReference));
                }
                match &mut slot.value {
                    Some(value) => Ok(value),
                    None => fail!(Trapped(TrapReason::StaleReference)),
                }
            }
            Root::Frame { serial, local } => {
                let Some(frame) = self.frames.iter_mut().rev().find(|frame| frame.serial == serial) else {
                    fail!(Trapped(TrapReason::StaleReference));
                };
                if frame.local_gens.get(local.index()).copied() != Some(pointer.generation) {
                    fail!(Trapped(TrapReason::StaleReference));
                }
                match frame.locals.get_mut(local.index()) {
                    Some(value) => Ok(value),
                    None => fail!(InvalidMir("pointer to an undeclared local")),
                }
            }
        }
    }

    /// Reads the value at `pointer`, including uninitialized values.
    fn read_raw(&self, pointer: &Pointer) -> Result<Value, set!(Trapped, InvalidMir)> {
        let mut value = try_!(self.root_ref(pointer));
        for elem in &pointer.path {
            value = try_!(project(value, elem));
        }
        Ok(value.clone())
    }

    /// Reads an initialized value at `pointer`, checking generations and bounds.
    pub fn read(&self, pointer: &Pointer) -> Result<Value, set!(Trapped, InvalidMir)> {
        let value = try_!(self.read_raw(pointer));
        if matches!(value, Value::Uninit) {
            fail!(InvalidMir("read of an uninitialized value"));
        }
        Ok(value)
    }

    fn write(&mut self, pointer: &Pointer, value: Value) -> Result<(), set!(Trapped, InvalidMir)> {
        let mut slot = try_!(self.root_mut(pointer));
        for elem in &pointer.path {
            slot = try_!(project_mut(slot, elem));
        }
        *slot = value;
        Ok(())
    }

    fn allocate(&mut self, value: Value) -> Result<Pointer, set!(AllocationTooLarge)> {
        let Ok(index) = u32::try_from(self.heap.len()) else {
            fail!(AllocationTooLarge);
        };
        self.heap.push(HeapSlot { generation: 0, value: Some(value) });
        Ok(Pointer {
            root: Root::Heap(index),
            generation: 0,
            path: Vec::new(),
        })
    }

    /// Releases the allocation owned by `pointer`, returning its contents.
    fn free(&mut self, pointer: &Pointer) -> Result<Value, set!(Trapped, InvalidMir)> {
        let Root::Heap(index) = pointer.root else {
            fail!(InvalidMir("owned pointer to a frame local"));
        };
        if !pointer.path.is_empty() {
            fail!(InvalidMir("owned pointer to an interior element"));
        }
        let Some(slot) = self.heap.get_mut(index as usize) else {
            fail!(InvalidMir("pointer to a nonexistent allocation"));
        };
        if slot.generation != pointer.generation {
            fail!(Trapped(TrapReason::StaleReference));
        }
        let Some(value) = slot.value.take() else {
            fail!(Trapped(TrapReason::StaleReference));
        };
        slot.generation = slot.generation.wrapping_add(1);
        Ok(value)
    }

    /// Structural drop glue: frees owned pointers, recursing into their contents
    /// and into aggregates, unions, and optionals.
    fn drop_value(&mut self, value: Value) -> Result<(), set!(Trapped, InvalidMir)> {
        match value {
            Value::Ptr(pointer) => {
                let contents = try_!(self.free(&pointer));
                try_!(self.drop_value(contents));
            }
            Value::Aggregate(elems) => {
                for elem in elems {
                    try_!(self.drop_value(elem));
                }
            }
            Value::Union { value, .. } => try_!(self.drop_value(*value)),
            Value::Optional(Some(value)) => try_!(self.drop_value(*value)),
            _ => {}
        }
        Ok(())
    }

    // -- operands and rvalues ------------------------------------------------

    fn eval_operand(&mut self, operand: &Operand) -> Result<Value, set!(Trapped, InvalidMir)> {
        match operand {
            Operand::Copy(place) => {
                let pointer = try_!(self.resolve_place(place));
                Ok(try_!(self.read(&pointer)))
            }
            Operand::Move(place) => {
                let pointer = try_!(self.resolve_place(place));
                let value = try_!(self.read(&pointer));
                try_!(self.write(&pointer, Value::Uninit));
                Ok(value)
            }
            Operand::Const(constant) => Ok(try_!(self.const_value(constant))),
        }
    }

    fn const_value(&self, constant: &Constant) -> Result<Value, InvalidMir> {
        let value = match &constant.value {
            ConstVal::Int(value) => match self.tcx.kind(constant.ty) {
                TyKind::Int(ty) => {
                    let (min, max) = int_bounds(*ty);
                    if (*value < min) || (*value > max) {
                        return Err(InvalidMir("integer constant out of range for its type"));
                    }
                    Value::Int { value: *value, ty: *ty }
                }
                TyKind::Float(ty) => Value::Float { value: round_float(*ty, *value as f64), ty: *ty },
                _ => return Err(InvalidMir("integer constant of a non-numeric type")),
            },
            ConstVal::Float(value) => match self.tcx.kind(constant.ty) {
                TyKind::Float(ty) => Value::Float { value: round_float(*ty, *value), ty: *ty },
                _ => return Err(InvalidMir("float constant of a non-float type")),
            },
            ConstVal::Bool(value) => Value::Bool(*value),
            ConstVal::Char(value) => Value::Char(*value),
            ConstVal::Str(symbol) => Value::Str(*symbol),
            ConstVal::Void => Value::Void,
            ConstVal::Null => Value::Optional(None),
            ConstVal::Fn(instance) => Value::Fn(instance.clone()),
            ConstVal::Type(ty) => Value::Type(*ty),
            ConstVal::Deferred(_) => return Err(InvalidMir("deferred constant in uninstantiated MIR")),
        };
        Ok(value)
    }

    fn eval_rvalue(&mut self, rvalue: &Rvalue) -> Result<Value, set!(Trapped, InvalidMir, AllocationTooLarge)> {
        match rvalue {
            Rvalue::Use(operand) => Ok(try_!(self.eval_operand(operand))),
            Rvalue::Binary(op, lhs, rhs) => {
                let lhs = try_!(self.eval_operand(lhs));
                let rhs = try_!(self.eval_operand(rhs));
                Ok(try_!(binary(*op, lhs, rhs)))
            }
            Rvalue::Unary(op, operand) => {
                let value = try_!(self.eval_operand(operand));
                Ok(try_!(unary(*op, value)))
            }
            Rvalue::Cast(kind, operand, target) => {
                let value = try_!(self.eval_operand(operand));
                Ok(try_!(self.cast(*kind, value, *target)))
            }
            Rvalue::Ref { place, .. } => Ok(Value::Ref(try_!(self.resolve_place(place)))),
            Rvalue::Aggregate(kind, operands) => {
                let mut values = Vec::with_capacity(operands.len());
                for operand in operands {
                    values.push(try_!(self.eval_operand(operand)));
                }
                match kind {
                    AggregateKind::Array { .. } | AggregateKind::Struct { .. } => Ok(Value::Aggregate(values)),
                    AggregateKind::Union { field, .. } => {
                        let Some(value) = single(values) else {
                            fail!(InvalidMir("union aggregate needs exactly one operand"));
                        };
                        Ok(Value::Union { field: *field, value: Box::new(value) })
                    }
                    AggregateKind::Some { .. } => {
                        let Some(value) = single(values) else {
                            fail!(InvalidMir("optional aggregate needs exactly one operand"));
                        };
                        Ok(Value::Optional(Some(Box::new(value))))
                    }
                }
            }
            Rvalue::Repeat(operand, count) => {
                let value = try_!(self.eval_operand(operand));
                let count = match self.tcx.const_kind(*count) {
                    ConstKind::Value(ConstValue::Int(count)) => *count,
                    _ => fail!(InvalidMir("repeat count is not a concrete integer")),
                };
                let Ok(count) = u64::try_from(count) else {
                    fail!(InvalidMir("repeat count is negative"));
                };
                if count > self.limits.max_slice_len {
                    fail!(AllocationTooLarge);
                }
                Ok(Value::Aggregate(vec![value; count as usize]))
            }
            Rvalue::Len(place) => {
                let pointer = try_!(self.resolve_place(place));
                match try_!(self.read(&pointer)) {
                    Value::Aggregate(elems) => Ok(Value::Int { value: elems.len() as i128, ty: IntTy::U64 }),
                    _ => fail!(InvalidMir("length of a non-array value")),
                }
            }
            Rvalue::Discriminant(place) => {
                let pointer = try_!(self.resolve_place(place));
                let value = match try_!(self.read(&pointer)) {
                    Value::Union { field, .. } => i128::from(field),
                    Value::Optional(None) => 0,
                    Value::Optional(Some(_)) => 1,
                    _ => fail!(InvalidMir("discriminant of a value without one")),
                };
                Ok(Value::Int { value, ty: IntTy::U64 })
            }
        }
    }

    fn cast(&self, kind: CastKind, value: Value, target: TyId) -> Result<Value, set!(Trapped, InvalidMir)> {
        match (kind, value) {
            (CastKind::IntToInt, Value::Int { value, .. }) => {
                let TyKind::Int(ty) = self.tcx.kind(target) else {
                    fail!(InvalidMir("integer cast to a non-integer type"));
                };
                Ok(try_!(checked_int(Some(value), *ty)))
            }
            (CastKind::IntToFloat, Value::Int { value, .. }) => {
                let TyKind::Float(ty) = self.tcx.kind(target) else {
                    fail!(InvalidMir("float cast to a non-float type"));
                };
                Ok(Value::Float { value: round_float(*ty, value as f64), ty: *ty })
            }
            (CastKind::FloatToInt, Value::Float { value, .. }) => {
                let TyKind::Int(ty) = self.tcx.kind(target) else {
                    fail!(InvalidMir("integer cast to a non-integer type"));
                };
                if !value.is_finite() {
                    fail!(Trapped(TrapReason::Overflow));
                }
                let truncated = value.trunc();
                let converted = truncated as i128;
                if (converted as f64) != truncated {
                    fail!(Trapped(TrapReason::Overflow));
                }
                Ok(try_!(checked_int(Some(converted), *ty)))
            }
            (CastKind::FloatToFloat, Value::Float { value, .. }) => {
                let TyKind::Float(ty) = self.tcx.kind(target) else {
                    fail!(InvalidMir("float cast to a non-float type"));
                };
                Ok(Value::Float { value: round_float(*ty, value), ty: *ty })
            }
            (CastKind::PtrToRef, Value::Ptr(pointer) | Value::Ref(pointer)) => Ok(Value::Ref(pointer)),
            (CastKind::ArrayToSlice, value @ (Value::Ptr(_) | Value::Ref(_))) => Ok(value),
            _ => fail!(InvalidMir("cast operand does not match the cast kind")),
        }
    }

    fn intrinsic(
        &mut self,
        intrinsic: Intrinsic,
        args: Vec<Value>,
    ) -> Result<Value, set!(InvalidMir, AllocationTooLarge)> {
        let mut args = args.into_iter();
        match intrinsic {
            Intrinsic::Alloc => {
                let (Some(_allocator), Some(value), None) = (args.next(), args.next(), args.next()) else {
                    fail!(InvalidMir("Alloc takes an allocator and a value"));
                };
                Ok(Value::Ptr(try_!(self.allocate(value))))
            }
            Intrinsic::AllocSlice => {
                let (Some(_allocator), Some(len), Some(fill), None) =
                    (args.next(), args.next(), args.next(), args.next())
                else {
                    fail!(InvalidMir("AllocSlice takes an allocator, a length, and a fill value"));
                };
                let Value::Int { value: len, .. } = len else {
                    fail!(InvalidMir("slice length is not an integer"));
                };
                let Ok(len) = u64::try_from(len) else {
                    fail!(InvalidMir("slice length is negative"));
                };
                if len > self.limits.max_slice_len {
                    fail!(AllocationTooLarge);
                }
                let elems = vec![fill; len as usize];
                Ok(Value::Ptr(try_!(self.allocate(Value::Aggregate(elems)))))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Value helpers
// ---------------------------------------------------------------------------

fn project<'v>(value: &'v Value, elem: &PathElem) -> Result<&'v Value, set!(Trapped, InvalidMir)> {
    match elem {
        PathElem::Field(index) => match value {
            Value::Aggregate(elems) => match elems.get(*index as usize) {
                Some(elem) => Ok(elem),
                None => fail!(InvalidMir("field index out of range")),
            },
            Value::Union { field, value } => {
                if *field == *index {
                    Ok(value.as_ref())
                } else {
                    fail!(InvalidMir("read of an inactive union field"))
                }
            }
            _ => fail!(InvalidMir("field projection on a non-aggregate")),
        },
        PathElem::Index(index) => match value {
            Value::Aggregate(elems) => match usize::try_from(*index).ok().and_then(|i| elems.get(i)) {
                Some(elem) => Ok(elem),
                None => fail!(Trapped(TrapReason::BoundsCheck)),
            },
            _ => fail!(InvalidMir("index projection on a non-array")),
        },
        PathElem::Payload => match value {
            Value::Optional(Some(payload)) => Ok(payload.as_ref()),
            Value::Optional(None) => fail!(InvalidMir("payload of a null optional")),
            _ => fail!(InvalidMir("payload projection on a non-optional")),
        },
    }
}

/// Mutable projection. A field projection into an uninitialized value
/// materializes an aggregate, so lowering may initialize structs field by field.
fn project_mut<'v>(value: &'v mut Value, elem: &PathElem) -> Result<&'v mut Value, set!(Trapped, InvalidMir)> {
    match elem {
        PathElem::Field(index) => {
            let index = *index as usize;
            if matches!(value, Value::Uninit) {
                *value = Value::Aggregate(Vec::new());
            }
            match value {
                Value::Aggregate(elems) => {
                    if elems.len() <= index {
                        elems.resize(index + 1, Value::Uninit);
                    }
                    Ok(&mut elems[index])
                }
                Value::Union { field, value: payload } => {
                    if (*field as usize) == index {
                        Ok(payload.as_mut())
                    } else {
                        fail!(InvalidMir("write to an inactive union field"))
                    }
                }
                _ => fail!(InvalidMir("field projection on a non-aggregate")),
            }
        }
        PathElem::Index(index) => match value {
            Value::Aggregate(elems) => match usize::try_from(*index).ok().and_then(|i| elems.get_mut(i)) {
                Some(elem) => Ok(elem),
                None => fail!(Trapped(TrapReason::BoundsCheck)),
            },
            _ => fail!(InvalidMir("index projection on a non-array")),
        },
        PathElem::Payload => match value {
            Value::Optional(Some(payload)) => Ok(payload.as_mut()),
            Value::Optional(None) => fail!(InvalidMir("payload of a null optional")),
            _ => fail!(InvalidMir("payload projection on a non-optional")),
        },
    }
}

fn single(mut values: Vec<Value>) -> Option<Value> {
    if values.len() == 1 { values.pop() } else { None }
}

fn index_value(value: &Value) -> Result<u64, set!(Trapped, InvalidMir)> {
    match value {
        Value::Int { value, .. } => match u64::try_from(*value) {
            Ok(index) => Ok(index),
            Err(_) => fail!(Trapped(TrapReason::BoundsCheck)),
        },
        _ => fail!(InvalidMir("index is not an integer")),
    }
}

fn switch_key(value: &Value) -> Result<i128, set!(InvalidMir)> {
    match value {
        Value::Int { value, .. } => Ok(*value),
        Value::Bool(value) => Ok(i128::from(*value)),
        Value::Char(value) => Ok(i128::from(u32::from(*value))),
        _ => fail!(InvalidMir("switch on a non-integer value")),
    }
}

fn int_bounds(ty: IntTy) -> (i128, i128) {
    match ty {
        IntTy::I8 => (i128::from(i8::MIN), i128::from(i8::MAX)),
        IntTy::I16 => (i128::from(i16::MIN), i128::from(i16::MAX)),
        IntTy::I32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        IntTy::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
        IntTy::U8 => (0, i128::from(u8::MAX)),
        IntTy::U16 => (0, i128::from(u16::MAX)),
        IntTy::U32 => (0, i128::from(u32::MAX)),
        IntTy::U64 => (0, i128::from(u64::MAX)),
    }
}

fn int_bits(ty: IntTy) -> u32 {
    match ty {
        IntTy::I8 | IntTy::U8 => 8,
        IntTy::I16 | IntTy::U16 => 16,
        IntTy::I32 | IntTy::U32 => 32,
        IntTy::I64 | IntTy::U64 => 64,
    }
}

fn checked_int(value: Option<i128>, ty: IntTy) -> Result<Value, set!(Trapped)> {
    let (min, max) = int_bounds(ty);
    match value {
        Some(value) if (value >= min) && (value <= max) => Ok(Value::Int { value, ty }),
        _ => fail!(Trapped(TrapReason::Overflow)),
    }
}

fn round_float(ty: FloatTy, value: f64) -> f64 {
    match ty {
        FloatTy::F32 => f64::from(value as f32),
        FloatTy::F64 => value,
    }
}

fn compare<T: PartialOrd>(op: BinOp, lhs: T, rhs: T) -> Option<bool> {
    let result = match op {
        BinOp::Eq => lhs == rhs,
        BinOp::Ne => lhs != rhs,
        BinOp::Lt => lhs < rhs,
        BinOp::Le => lhs <= rhs,
        BinOp::Gt => lhs > rhs,
        BinOp::Ge => lhs >= rhs,
        _ => return None,
    };
    Some(result)
}

fn binary(op: BinOp, lhs: Value, rhs: Value) -> Result<Value, set!(Trapped, InvalidMir)> {
    match (lhs, rhs) {
        (Value::Int { value: a, ty }, Value::Int { value: b, ty: rhs_ty }) => {
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                if (b < 0) || (b >= i128::from(int_bits(ty))) {
                    fail!(Trapped(TrapReason::Overflow));
                }
                let shift = b as u32;
                let result = match op {
                    BinOp::Shl => a.checked_mul(1i128 << shift),
                    _ => Some(a >> shift),
                };
                return Ok(try_!(checked_int(result, ty)));
            }
            if ty != rhs_ty {
                fail!(InvalidMir("binary operation on mismatched integer types"));
            }
            if let Some(result) = compare(op, a, b) {
                return Ok(Value::Bool(result));
            }
            let result = match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div | BinOp::Rem => {
                    if b == 0 {
                        fail!(Trapped(TrapReason::DivideByZero));
                    }
                    if op == BinOp::Div { a.checked_div(b) } else { a.checked_rem(b) }
                }
                BinOp::BitAnd => Some(a & b),
                BinOp::BitOr => Some(a | b),
                BinOp::BitXor => Some(a ^ b),
                _ => fail!(InvalidMir("unsupported integer operation")),
            };
            Ok(try_!(checked_int(result, ty)))
        }
        (Value::Float { value: a, ty }, Value::Float { value: b, ty: rhs_ty }) => {
            if ty != rhs_ty {
                fail!(InvalidMir("binary operation on mismatched float types"));
            }
            if let Some(result) = compare(op, a, b) {
                return Ok(Value::Bool(result));
            }
            let result = match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                BinOp::Rem => a % b,
                _ => fail!(InvalidMir("unsupported float operation")),
            };
            Ok(Value::Float { value: round_float(ty, result), ty })
        }
        (Value::Bool(a), Value::Bool(b)) => {
            let result = match op {
                BinOp::Eq => a == b,
                BinOp::Ne => a != b,
                BinOp::BitAnd => a & b,
                BinOp::BitOr => a | b,
                BinOp::BitXor => a ^ b,
                _ => fail!(InvalidMir("unsupported bool operation")),
            };
            Ok(Value::Bool(result))
        }
        (Value::Char(a), Value::Char(b)) => match compare(op, a, b) {
            Some(result) => Ok(Value::Bool(result)),
            None => fail!(InvalidMir("unsupported char operation")),
        },
        (Value::Str(a), Value::Str(b)) => match op {
            BinOp::Eq => Ok(Value::Bool(a == b)),
            BinOp::Ne => Ok(Value::Bool(a != b)),
            _ => fail!(InvalidMir("unsupported string operation")),
        },
        (Value::Type(a), Value::Type(b)) => match op {
            BinOp::Eq => Ok(Value::Bool(a == b)),
            BinOp::Ne => Ok(Value::Bool(a != b)),
            _ => fail!(InvalidMir("unsupported type operation")),
        },
        (Value::Void, Value::Void) => match op {
            BinOp::Eq => Ok(Value::Bool(true)),
            BinOp::Ne => Ok(Value::Bool(false)),
            _ => fail!(InvalidMir("unsupported void operation")),
        },
        _ => fail!(InvalidMir("unsupported operand types for a binary operation")),
    }
}

fn unary(op: UnOp, value: Value) -> Result<Value, set!(Trapped, InvalidMir)> {
    match (op, value) {
        (UnOp::Neg, Value::Int { value, ty }) => Ok(try_!(checked_int(value.checked_neg(), ty))),
        (UnOp::Neg, Value::Float { value, ty }) => Ok(Value::Float { value: -value, ty }),
        (UnOp::Not, Value::Bool(value)) => Ok(Value::Bool(!value)),
        (UnOp::BitNot, Value::Int { value, ty }) => {
            let (min, max) = int_bounds(ty);
            let result = if min < 0 { !value } else { max - value };
            Ok(Value::Int { value: result, ty })
        }
        _ => fail!(InvalidMir("unsupported operand type for a unary operation")),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use crate::{
        sema::{
            mir::{BodyBuilder, LocalDecl},
            ty::GenericArg,
        },
        syntax::span::Span,
    };

    use super::*;

    #[derive(Default)]
    struct Bodies(HashMap<DefId, Rc<Body>>);

    impl BodySource for Bodies {
        fn body(&mut self, instance: &Instance) -> Option<Rc<Body>> {
            self.0.get(&instance.def).cloned()
        }
    }

    impl Bodies {
        fn add(&mut self, def: usize, body: Body) -> Instance {
            let def = DefId::from_usize(def);
            self.0.insert(def, Rc::new(body));
            instance(def)
        }
    }

    fn instance(def: DefId) -> Instance {
        Instance { def, args: Vec::<GenericArg>::new() }
    }

    fn decl(ty: TyId) -> LocalDecl {
        LocalDecl {
            ty,
            mutable: false,
            name: None,
            span: Span::default(),
        }
    }

    fn local(index: usize) -> Place {
        Place::local(Local::from_usize(index))
    }

    fn copy(index: usize) -> Operand {
        Operand::Copy(local(index))
    }

    fn constant(ty: TyId, value: ConstVal) -> Operand {
        Operand::Const(Constant { ty, value })
    }

    fn int(value: i128) -> Value {
        Value::Int { value, ty: IntTy::I64 }
    }

    fn eval(tcx: &TyCtxt, bodies: &mut Bodies, entry: Instance, args: Vec<Value>) -> Result<Value, EvalError> {
        Interpreter::new(tcx, bodies, Limits::default()).eval(entry, args)
    }

    fn trap_reason(error: &EvalError) -> Option<TrapReason> {
        error.get::<Trapped, _>().map(|trapped| trapped.0)
    }

    #[test]
    fn adds_arguments() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let mut builder = BodyBuilder::new(decl(ty), vec![decl(ty), decl(ty)], Span::default());
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Binary(BinOp::Add, copy(1), copy(2)),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        let mut bodies = Bodies::default();
        let add = bodies.add(0, builder.finish());
        assert_eq!(eval(&tcx, &mut bodies, add, vec![int(2), int(3)]), Ok(int(5)));
    }

    #[test]
    fn integer_overflow_traps() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i8;
        let mut builder = BodyBuilder::new(decl(ty), vec![decl(ty), decl(ty)], Span::default());
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Binary(BinOp::Add, copy(1), copy(2)),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        let mut bodies = Bodies::default();
        let add = bodies.add(0, builder.finish());
        let small = |value| Value::Int { value, ty: IntTy::I8 };
        let error = eval(&tcx, &mut bodies, add, vec![small(120), small(10)]).unwrap_err();
        assert_eq!(trap_reason(&error), Some(TrapReason::Overflow));
    }

    #[test]
    fn recursive_factorial() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let one = || constant(ty, ConstVal::Int(1));
        let mut builder = BodyBuilder::new(decl(ty), vec![decl(ty)], Span::default());
        let cond = builder.local(decl(tcx.common.bool_));
        let smaller = builder.local(decl(ty));
        let recursive = builder.local(decl(ty));
        let base = builder.block();
        let step = builder.block();
        let after = builder.block();
        builder.assign(
            BlockId::ENTRY,
            Place::local(cond),
            Rvalue::Binary(BinOp::Le, copy(1), one()),
            Span::default(),
        );
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(Place::local(cond)),
                targets: vec![(0, step)],
                otherwise: base,
            },
            Span::default(),
        );
        builder.assign(base, Place::local(Local::RETURN), Rvalue::Use(one()), Span::default());
        builder.terminate(base, TerminatorKind::Return, Span::default());
        builder.assign(
            step,
            Place::local(smaller),
            Rvalue::Binary(BinOp::Sub, copy(1), one()),
            Span::default(),
        );
        builder.terminate(
            step,
            TerminatorKind::Call {
                callee: Callee::Fn(instance(DefId::from_usize(0))),
                args: vec![Operand::Copy(Place::local(smaller))],
                dest: Place::local(recursive),
                target: Some(after),
            },
            Span::default(),
        );
        builder.assign(
            after,
            Place::local(Local::RETURN),
            Rvalue::Binary(BinOp::Mul, copy(1), Operand::Copy(Place::local(recursive))),
            Span::default(),
        );
        builder.terminate(after, TerminatorKind::Return, Span::default());
        let mut bodies = Bodies::default();
        let factorial = bodies.add(0, builder.finish());
        assert_eq!(eval(&tcx, &mut bodies, factorial, vec![int(10)]), Ok(int(3_628_800)));
    }

    #[test]
    fn infinite_loop_hits_step_limit() {
        let tcx = TyCtxt::new();
        let mut builder = BodyBuilder::new(decl(tcx.common.void), Vec::new(), Span::default());
        builder.terminate(BlockId::ENTRY, TerminatorKind::Goto(BlockId::ENTRY), Span::default());
        let mut bodies = Bodies::default();
        let spin = bodies.add(0, builder.finish());
        let limits = Limits { max_steps: 100, ..Limits::default() };
        let error = Interpreter::new(&tcx, &mut bodies, limits)
            .eval(spin, Vec::new())
            .unwrap_err();
        assert!(error.is::<StepLimitExceeded, _>());
    }

    fn heap_body(tcx: &mut TyCtxt, free_first: bool) -> Body {
        let int_ty = tcx.common.i64;
        let void = tcx.common.void;
        let owned = tcx.ptr(int_ty);
        let reference = tcx.reference(false, int_ty);
        let mut builder = BodyBuilder::new(decl(int_ty), Vec::new(), Span::default());
        let pointer = builder.local(decl(owned));
        let borrowed = builder.local(decl(reference));
        let after_alloc = builder.block();
        let after_drop = builder.block();
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::Call {
                callee: Callee::Intrinsic(Intrinsic::Alloc),
                args: vec![constant(void, ConstVal::Void), constant(int_ty, ConstVal::Int(5))],
                dest: Place::local(pointer),
                target: Some(after_alloc),
            },
            Span::default(),
        );
        builder.assign(
            after_alloc,
            Place::local(borrowed),
            Rvalue::Ref {
                mutable: false,
                place: Place::local(pointer).project(Projection::Deref),
            },
            Span::default(),
        );
        if free_first {
            builder.terminate(
                after_alloc,
                TerminatorKind::Drop { place: Place::local(pointer), target: after_drop },
                Span::default(),
            );
        } else {
            builder.terminate(after_alloc, TerminatorKind::Goto(after_drop), Span::default());
        }
        builder.assign(
            after_drop,
            Place::local(Local::RETURN),
            Rvalue::Use(Operand::Copy(Place::local(borrowed).project(Projection::Deref))),
            Span::default(),
        );
        builder.terminate(after_drop, TerminatorKind::Return, Span::default());
        builder.finish()
    }

    #[test]
    fn heap_reference_reads_until_freed() {
        let mut tcx = TyCtxt::new();
        let live = heap_body(&mut tcx, false);
        let freed = heap_body(&mut tcx, true);
        let mut bodies = Bodies::default();
        let live = bodies.add(0, live);
        let freed = bodies.add(1, freed);
        assert_eq!(eval(&tcx, &mut bodies, live, Vec::new()), Ok(int(5)));
        let error = eval(&tcx, &mut bodies, freed, Vec::new()).unwrap_err();
        assert_eq!(trap_reason(&error), Some(TrapReason::StaleReference));
    }

    #[test]
    fn reference_to_returned_frame_is_stale() {
        let mut tcx = TyCtxt::new();
        let int_ty = tcx.common.i64;
        let reference = tcx.reference(false, int_ty);

        let mut inner = BodyBuilder::new(decl(reference), Vec::new(), Span::default());
        let value = inner.local(decl(int_ty));
        inner.assign(
            BlockId::ENTRY,
            Place::local(value),
            Rvalue::Use(constant(int_ty, ConstVal::Int(7))),
            Span::default(),
        );
        inner.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Ref { mutable: false, place: Place::local(value) },
            Span::default(),
        );
        inner.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());

        let mut outer = BodyBuilder::new(decl(int_ty), Vec::new(), Span::default());
        let escaped = outer.local(decl(reference));
        let after = outer.block();
        outer.terminate(
            BlockId::ENTRY,
            TerminatorKind::Call {
                callee: Callee::Fn(instance(DefId::from_usize(0))),
                args: Vec::new(),
                dest: Place::local(escaped),
                target: Some(after),
            },
            Span::default(),
        );
        outer.assign(
            after,
            Place::local(Local::RETURN),
            Rvalue::Use(Operand::Copy(Place::local(escaped).project(Projection::Deref))),
            Span::default(),
        );
        outer.terminate(after, TerminatorKind::Return, Span::default());

        let mut bodies = Bodies::default();
        bodies.add(0, inner.finish());
        let entry = bodies.add(1, outer.finish());
        let error = eval(&tcx, &mut bodies, entry, Vec::new()).unwrap_err();
        assert_eq!(trap_reason(&error), Some(TrapReason::StaleReference));
    }

    #[test]
    fn types_compare_as_values() {
        let tcx = TyCtxt::new();
        let type_ty = tcx.common.type_;
        let mut builder = BodyBuilder::new(decl(tcx.common.bool_), Vec::new(), Span::default());
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Binary(
                BinOp::Eq,
                constant(type_ty, ConstVal::Type(tcx.common.i64)),
                constant(type_ty, ConstVal::Type(tcx.common.i64)),
            ),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        let mut bodies = Bodies::default();
        let entry = bodies.add(0, builder.finish());
        assert_eq!(eval(&tcx, &mut bodies, entry, Vec::new()), Ok(Value::Bool(true)));
    }

    fn union_body(tcx: &mut TyCtxt, read_field: u32) -> Body {
        let int_ty = tcx.common.i64;
        let union_ty = tcx.adt(DefId::from_usize(50), Vec::new());
        let mut builder = BodyBuilder::new(decl(int_ty), Vec::new(), Span::default());
        let either = builder.local(decl(union_ty));
        builder.assign(
            BlockId::ENTRY,
            Place::local(either),
            Rvalue::Aggregate(
                AggregateKind::Union { ty: union_ty, field: 1 },
                vec![constant(int_ty, ConstVal::Int(4))],
            ),
            Span::default(),
        );
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Use(Operand::Copy(
                Place::local(either).project(Projection::Field(read_field)),
            )),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        builder.finish()
    }

    #[test]
    fn union_payload_reads_only_the_active_field() {
        let mut tcx = TyCtxt::new();
        let active = union_body(&mut tcx, 1);
        let inactive = union_body(&mut tcx, 0);
        let mut bodies = Bodies::default();
        let active = bodies.add(0, active);
        let inactive = bodies.add(1, inactive);
        assert_eq!(eval(&tcx, &mut bodies, active, Vec::new()), Ok(int(4)));
        let error = eval(&tcx, &mut bodies, inactive, Vec::new()).unwrap_err();
        assert!(error.is::<InvalidMir, _>());
    }

    #[test]
    fn missing_body_is_reported() {
        let tcx = TyCtxt::new();
        let mut bodies = Bodies::default();
        let error = eval(&tcx, &mut bodies, instance(DefId::from_usize(99)), Vec::new()).unwrap_err();
        assert_eq!(error.get::<MissingBody, _>(), Some(&MissingBody(DefId::from_usize(99))));
    }

    #[test]
    fn checked_casts() {
        assert_eq!(
            checked_int(Some(255), IntTy::U8),
            Ok(Value::Int { value: 255, ty: IntTy::U8 })
        );
        assert!(checked_int(Some(256), IntTy::U8).is_err());
        assert_eq!(
            unary(UnOp::BitNot, Value::Int { value: 0, ty: IntTy::U8 }),
            Ok(Value::Int { value: 255, ty: IntTy::U8 })
        );
    }
}
