use std::fmt;

use errset::{errors, fail, set, try_};
use thiserror::Error;

use crate::syntax::{span::Span, symbol::Symbol};

use super::{
    def::DefId,
    intern::{Idx, define_idx},
    ty::{ConstId, GenericArg, Predicate, TyId},
};

define_idx!(Local);
define_idx!(BlockId);

impl Local {
    /// The return place of every body.
    pub const RETURN: Local = Local(0);
}

impl BlockId {
    /// The block where execution of every body starts.
    pub const ENTRY: BlockId = BlockId(0);
}

impl fmt::Display for Local {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "_{}", self.index())
    }
}

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.index())
    }
}

/// A function definition applied to concrete comptime arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    pub def: DefId,
    pub args: Vec<GenericArg>,
}

// ---------------------------------------------------------------------------
// Bodies
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub ty: TyId,
    pub mutable: bool,
    /// Source name for user variables and arguments; `None` for temporaries.
    pub name: Option<Symbol>,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct BasicBlock {
    pub stmts: Vec<Statement>,
    /// `None` only while the body is under construction.
    pub terminator: Option<Terminator>,
}

#[derive(Clone, Debug)]
pub struct Body {
    /// `_0` is the return place, `_1..=arg_count` are the arguments.
    pub locals: Vec<LocalDecl>,
    /// `bb0` is the entry block.
    pub blocks: Vec<BasicBlock>,
    pub arg_count: u32,
    pub span: Span,
}

impl Body {
    pub fn local(&self, local: Local) -> &LocalDecl {
        &self.locals[local.index()]
    }

    pub fn block(&self, block: BlockId) -> &BasicBlock {
        &self.blocks[block.index()]
    }

    pub fn args(&self) -> impl Iterator<Item = Local> {
        (1..=(self.arg_count as usize)).map(Local::from_usize)
    }

    pub fn block_ids(&self) -> impl Iterator<Item = BlockId> {
        (0..self.blocks.len()).map(BlockId::from_usize)
    }
}

// ---------------------------------------------------------------------------
// Places, operands, and values
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Projection {
    /// Struct field, or the payload of a union whose active field is `index`.
    Field(u32),
    /// Element at the index held in a local; bounds-checked.
    Index(Local),
    /// Element at a constant index; bounds-checked.
    ConstIndex(u64),
    /// Through a reference (generation-checked) or an owned pointer.
    Deref,
    /// Payload of an optional already known to be non-null.
    OptionalPayload,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub local: Local,
    pub projection: Vec<Projection>,
}

impl Place {
    pub fn local(local: Local) -> Self {
        Self { local, projection: Vec::new() }
    }

    pub fn project(mut self, projection: Projection) -> Self {
        self.projection.push(projection);
        self
    }
}

/// A comptime value monomorphization substitutes before the body runs.
#[derive(Clone, Debug, PartialEq)]
pub enum Deferred {
    /// Value of a const generic parameter.
    Param(ConstId),
    Predicate(Predicate),
    /// Result of comptime thunk `index` of `owner`, run with the instance's arguments.
    Thunk {
        owner: DefId,
        index: u32,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum ConstVal {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(Symbol),
    Void,
    /// The empty optional.
    Null,
    Fn(Instance),
    /// A type used as a comptime value.
    Type(TyId),
    /// Only present in generic MIR; resolved during instantiation.
    Deferred(Deferred),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub ty: TyId,
    pub value: ConstVal,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    Copy(Place),
    /// Reads the place and marks it moved-from; only for move-only types.
    Move(Place),
    Const(Constant),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CastKind {
    IntToInt,
    IntToFloat,
    FloatToInt,
    FloatToFloat,
    /// `*T` to `&T` or `&mut T`, and `&mut T` to `&T`.
    PtrToRef,
    /// `&[T; N]` to `&[T]`, and the `&mut` and owned forms.
    ArrayToSlice,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AggregateKind {
    Array {
        elem: TyId,
    },
    /// Named or structural struct; operands are in field order.
    Struct {
        ty: TyId,
    },
    /// Union with `field` active; exactly one operand.
    Union {
        ty: TyId,
        field: u32,
    },
    /// Non-null optional of type `ty`; exactly one operand.
    Some {
        ty: TyId,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Rvalue {
    Use(Operand),
    Binary(BinOp, Operand, Operand),
    Unary(UnOp, Operand),
    Cast(CastKind, Operand, TyId),
    /// Generational reference to a place.
    Ref {
        mutable: bool,
        place: Place,
    },
    Aggregate(AggregateKind, Vec<Operand>),
    /// `[value; count]`; `count` may be a const parameter in generic MIR.
    Repeat(Operand, ConstId),
    /// Length of an array or slice place.
    Len(Place),
    /// Active field index of a union, or 0 for null and 1 for non-null optionals.
    Discriminant(Place),
}

#[derive(Clone, Debug, PartialEq)]
pub enum StatementKind {
    Assign(Place, Rvalue),
    StorageLive(Local),
    StorageDead(Local),
    Nop,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Statement {
    pub kind: StatementKind,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Terminators
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Intrinsic {
    /// `(allocator, value) -> *T`
    Alloc,
    /// `(allocator, len, fill) -> *[T]`
    AllocSlice,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    Fn(Instance),
    Indirect(Operand),
    Intrinsic(Intrinsic),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrapReason {
    BoundsCheck,
    DivideByZero,
    Overflow,
    StaleReference,
    Assertion,
    Contract,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TerminatorKind {
    Goto(BlockId),
    SwitchInt {
        discr: Operand,
        targets: Vec<(i128, BlockId)>,
        otherwise: BlockId,
    },
    Return,
    Unreachable,
    Call {
        callee: Callee,
        args: Vec<Operand>,
        dest: Place,
        /// `None` when the call never returns.
        target: Option<BlockId>,
    },
    Drop {
        place: Place,
        target: BlockId,
    },
    Assert {
        cond: Operand,
        expected: bool,
        reason: TrapReason,
        target: BlockId,
    },
    Trap(TrapReason),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Terminator {
    pub kind: TerminatorKind,
    pub span: Span,
}

impl Terminator {
    pub fn successors(&self) -> Vec<BlockId> {
        match &self.kind {
            TerminatorKind::Goto(target) => vec![*target],
            TerminatorKind::SwitchInt { targets, otherwise, .. } => targets
                .iter()
                .map(|(_, block)| *block)
                .chain(std::iter::once(*otherwise))
                .collect(),
            TerminatorKind::Call { target, .. } => target.iter().copied().collect(),
            TerminatorKind::Drop { target, .. } | TerminatorKind::Assert { target, .. } => {
                vec![*target]
            }
            TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Trap(_) => Vec::new(),
        }
    }
}

#[derive(Debug)]
pub struct BodyBuilder {
    locals: Vec<LocalDecl>,
    blocks: Vec<BasicBlock>,
    arg_count: u32,
    span: Span,
}

impl BodyBuilder {
    /// Starts a body with its return place, arguments, and an empty entry block.
    pub fn new(ret: LocalDecl, args: Vec<LocalDecl>, span: Span) -> Self {
        let arg_count = u32::try_from(args.len()).expect("argument count fits in u32");
        let mut locals = Vec::with_capacity(args.len() + 1);
        locals.push(ret);
        locals.extend(args);
        Self {
            locals,
            blocks: vec![BasicBlock::default()],
            arg_count,
            span,
        }
    }

    pub fn local(&mut self, decl: LocalDecl) -> Local {
        let local = Local::from_usize(self.locals.len());
        self.locals.push(decl);
        local
    }

    pub fn block(&mut self) -> BlockId {
        let block = BlockId::from_usize(self.blocks.len());
        self.blocks.push(BasicBlock::default());
        block
    }

    pub fn push(&mut self, block: BlockId, kind: StatementKind, span: Span) {
        self.blocks[block.index()].stmts.push(Statement { kind, span });
    }

    pub fn assign(&mut self, block: BlockId, place: Place, rvalue: Rvalue, span: Span) {
        self.push(block, StatementKind::Assign(place, rvalue), span);
    }

    pub fn terminate(&mut self, block: BlockId, kind: TerminatorKind, span: Span) {
        self.blocks[block.index()].terminator = Some(Terminator { kind, span });
    }

    pub fn is_terminated(&self, block: BlockId) -> bool {
        self.blocks[block.index()].terminator.is_some()
    }

    pub fn finish(self) -> Body {
        Body {
            locals: self.locals,
            blocks: self.blocks,
            arg_count: self.arg_count,
            span: self.span,
        }
    }
}

// ---------------------------------------------------------------------------
// Validation
// ---------------------------------------------------------------------------

errors! {
    pub EmptyBody = "MIR body has no blocks";
    pub BadArgCount = "MIR body declares more arguments than it has locals";
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("block {0} has no terminator")]
pub struct MissingTerminator(pub BlockId);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("reference to undeclared local {0}")]
pub struct UnknownLocal(pub Local);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("jump to nonexistent block {0}")]
pub struct UnknownBlock(pub BlockId);

/// Checks structural well-formedness: every block is terminated, and every
/// local and block referenced exists. Types are not checked here.
pub fn validate(
    body: &Body,
) -> Result<(), set!(EmptyBody, BadArgCount, MissingTerminator, UnknownLocal, UnknownBlock)> {
    if body.blocks.is_empty() {
        fail!(EmptyBody);
    }
    if ((body.arg_count as usize) + 1) > body.locals.len() {
        fail!(BadArgCount);
    }
    for id in body.block_ids() {
        let block = body.block(id);
        for stmt in &block.stmts {
            try_!(check_statement(body, stmt));
        }
        let Some(terminator) = &block.terminator else {
            fail!(MissingTerminator(id));
        };
        try_!(check_terminator(body, terminator));
    }
    Ok(())
}

fn check_local(body: &Body, local: Local) -> Result<(), set!(UnknownLocal)> {
    if local.index() >= body.locals.len() {
        fail!(UnknownLocal(local));
    }
    Ok(())
}

fn check_block(body: &Body, block: BlockId) -> Result<(), set!(UnknownBlock)> {
    if block.index() >= body.blocks.len() {
        fail!(UnknownBlock(block));
    }
    Ok(())
}

fn check_place(body: &Body, place: &Place) -> Result<(), set!(UnknownLocal)> {
    try_!(check_local(body, place.local));
    for projection in &place.projection {
        if let Projection::Index(index) = projection {
            try_!(check_local(body, *index));
        }
    }
    Ok(())
}

fn check_operand(body: &Body, operand: &Operand) -> Result<(), set!(UnknownLocal)> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => try_!(check_place(body, place)),
        Operand::Const(_) => {}
    }
    Ok(())
}

fn check_rvalue(body: &Body, rvalue: &Rvalue) -> Result<(), set!(UnknownLocal)> {
    match rvalue {
        Rvalue::Use(operand) | Rvalue::Unary(_, operand) | Rvalue::Cast(_, operand, _) | Rvalue::Repeat(operand, _) => {
            try_!(check_operand(body, operand));
        }
        Rvalue::Binary(_, lhs, rhs) => {
            try_!(check_operand(body, lhs));
            try_!(check_operand(body, rhs));
        }
        Rvalue::Ref { place, .. } | Rvalue::Len(place) | Rvalue::Discriminant(place) => {
            try_!(check_place(body, place));
        }
        Rvalue::Aggregate(_, operands) => {
            for operand in operands {
                try_!(check_operand(body, operand));
            }
        }
    }
    Ok(())
}

fn check_statement(body: &Body, stmt: &Statement) -> Result<(), set!(UnknownLocal)> {
    match &stmt.kind {
        StatementKind::Assign(place, rvalue) => {
            try_!(check_place(body, place));
            try_!(check_rvalue(body, rvalue));
        }
        StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
            try_!(check_local(body, *local));
        }
        StatementKind::Nop => {}
    }
    Ok(())
}

fn check_terminator(body: &Body, terminator: &Terminator) -> Result<(), set!(UnknownLocal, UnknownBlock)> {
    match &terminator.kind {
        TerminatorKind::SwitchInt { discr, .. } => try_!(check_operand(body, discr)),
        TerminatorKind::Call { callee, args, dest, .. } => {
            if let Callee::Indirect(operand) = callee {
                try_!(check_operand(body, operand));
            }
            for arg in args {
                try_!(check_operand(body, arg));
            }
            try_!(check_place(body, dest));
        }
        TerminatorKind::Drop { place, .. } => try_!(check_place(body, place)),
        TerminatorKind::Assert { cond, .. } => try_!(check_operand(body, cond)),
        TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Trap(_) => {}
    }
    for successor in terminator.successors() {
        try_!(check_block(body, successor));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Textual form
// ---------------------------------------------------------------------------

struct TyRef(TyId);

impl fmt::Display for TyRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ty#{}", self.0.index())
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = self.local.to_string();
        for projection in &self.projection {
            text = match projection {
                Projection::Field(index) => format!("{text}.{index}"),
                Projection::Index(local) => format!("{text}[{local}]"),
                Projection::ConstIndex(index) => format!("{text}[{index}]"),
                Projection::Deref => format!("(*{text})"),
                Projection::OptionalPayload => format!("{text}?"),
            };
        }
        f.write_str(&text)
    }
}

impl fmt::Display for ConstVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConstVal::Int(value) => write!(f, "{value}"),
            ConstVal::Float(value) => write!(f, "{value:?}"),
            ConstVal::Bool(value) => write!(f, "{value}"),
            ConstVal::Char(value) => write!(f, "{value:?}"),
            ConstVal::Str(symbol) => write!(f, "str#{}", symbol.index()),
            ConstVal::Void => f.write_str("()"),
            ConstVal::Null => f.write_str("null"),
            ConstVal::Fn(instance) => write!(f, "fn#{}", instance.def.index()),
            ConstVal::Type(ty) => write!(f, "type {}", TyRef(*ty)),
            ConstVal::Deferred(deferred) => write!(f, "deferred {deferred:?}"),
        }
    }
}

impl fmt::Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Operand::Copy(place) => write!(f, "copy {place}"),
            Operand::Move(place) => write!(f, "move {place}"),
            Operand::Const(constant) => write!(f, "const {}", constant.value),
        }
    }
}

fn write_operands(f: &mut fmt::Formatter<'_>, operands: &[Operand]) -> fmt::Result {
    for (index, operand) in operands.iter().enumerate() {
        if index > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{operand}")?;
    }
    Ok(())
}

impl fmt::Display for Rvalue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Rvalue::Use(operand) => write!(f, "{operand}"),
            Rvalue::Binary(op, lhs, rhs) => write!(f, "{op:?}({lhs}, {rhs})"),
            Rvalue::Unary(op, operand) => write!(f, "{op:?}({operand})"),
            Rvalue::Cast(kind, operand, ty) => write!(f, "{operand} as {} ({kind:?})", TyRef(*ty)),
            Rvalue::Ref { mutable: true, place } => write!(f, "&mut {place}"),
            Rvalue::Ref { mutable: false, place } => write!(f, "&{place}"),
            Rvalue::Aggregate(kind, operands) => {
                match kind {
                    AggregateKind::Array { elem } => write!(f, "[{}; ", TyRef(*elem))?,
                    AggregateKind::Struct { ty } => write!(f, "{} {{ ", TyRef(*ty))?,
                    AggregateKind::Union { ty, field } => write!(f, "{}.{field} {{ ", TyRef(*ty))?,
                    AggregateKind::Some { ty } => write!(f, "Some {} {{ ", TyRef(*ty))?,
                }
                write_operands(f, operands)?;
                match kind {
                    AggregateKind::Array { .. } => f.write_str("]"),
                    _ => f.write_str(" }"),
                }
            }
            Rvalue::Repeat(operand, count) => write!(f, "[{operand}; const#{}]", count.index()),
            Rvalue::Len(place) => write!(f, "Len({place})"),
            Rvalue::Discriminant(place) => write!(f, "discriminant({place})"),
        }
    }
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            StatementKind::Assign(place, rvalue) => write!(f, "{place} = {rvalue}"),
            StatementKind::StorageLive(local) => write!(f, "StorageLive({local})"),
            StatementKind::StorageDead(local) => write!(f, "StorageDead({local})"),
            StatementKind::Nop => f.write_str("nop"),
        }
    }
}

impl fmt::Display for Callee {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Callee::Fn(instance) => write!(f, "fn#{}", instance.def.index()),
            Callee::Indirect(operand) => write!(f, "{operand}"),
            Callee::Intrinsic(intrinsic) => write!(f, "{intrinsic:?}"),
        }
    }
}

impl fmt::Display for Terminator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            TerminatorKind::Goto(target) => write!(f, "goto -> {target}"),
            TerminatorKind::SwitchInt { discr, targets, otherwise } => {
                write!(f, "switchInt({discr}) -> [")?;
                for (value, target) in targets {
                    write!(f, "{value}: {target}, ")?;
                }
                write!(f, "otherwise: {otherwise}]")
            }
            TerminatorKind::Return => f.write_str("return"),
            TerminatorKind::Unreachable => f.write_str("unreachable"),
            TerminatorKind::Call { callee, args, dest, target } => {
                write!(f, "{dest} = call {callee}(")?;
                write_operands(f, args)?;
                match target {
                    Some(target) => write!(f, ") -> {target}"),
                    None => f.write_str(") -> !"),
                }
            }
            TerminatorKind::Drop { place, target } => write!(f, "drop({place}) -> {target}"),
            TerminatorKind::Assert { cond, expected, reason, target } => {
                write!(f, "assert({cond} == {expected}, {reason:?}) -> {target}")
            }
            TerminatorKind::Trap(reason) => write!(f, "trap({reason:?})"),
        }
    }
}

impl fmt::Display for Body {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "locals:")?;
        for (index, decl) in self.locals.iter().enumerate() {
            let marker = if decl.mutable { "mut " } else { "" };
            writeln!(f, "  {marker}{}: {}", Local::from_usize(index), TyRef(decl.ty))?;
        }
        for id in self.block_ids() {
            writeln!(f, "{id}:")?;
            let block = self.block(id);
            for stmt in &block.stmts {
                writeln!(f, "  {stmt}")?;
            }
            match &block.terminator {
                Some(terminator) => writeln!(f, "  {terminator}")?,
                None => writeln!(f, "  <unterminated>")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sema::ty::TyCtxt;

    fn decl(ty: TyId) -> LocalDecl {
        LocalDecl {
            ty,
            mutable: false,
            name: None,
            span: Span::default(),
        }
    }

    fn add_body(tcx: &TyCtxt) -> Body {
        let int = tcx.common.i64;
        let mut builder = BodyBuilder::new(decl(int), vec![decl(int), decl(int)], Span::default());
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Binary(
                BinOp::Add,
                Operand::Copy(Place::local(Local::from_usize(1))),
                Operand::Copy(Place::local(Local::from_usize(2))),
            ),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        builder.finish()
    }

    fn assert_valid(body: &Body) {
        if let Err(error) = validate(body) {
            panic!("invalid MIR: {error}\n{body}");
        }
    }

    #[test]
    fn simple_body_is_valid_and_prints() {
        let tcx = TyCtxt::new();
        let body = add_body(&tcx);
        assert_valid(&body);
        assert_eq!(body.args().collect::<Vec<_>>().len(), 2);
        let int = tcx.common.i64.index();
        let expected = format!(
            "locals:\n  _0: ty#{int}\n  _1: ty#{int}\n  _2: ty#{int}\nbb0:\n  _0 = Add(copy _1, copy _2)\n  return\n"
        );
        assert_eq!(body.to_string(), expected);
    }

    #[test]
    fn branching_body_is_valid() {
        let tcx = TyCtxt::new();
        let int = tcx.common.i64;
        let mut builder = BodyBuilder::new(decl(int), vec![decl(tcx.common.bool_)], Span::default());
        let then_block = builder.block();
        let else_block = builder.block();
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(Place::local(Local::from_usize(1))),
                targets: vec![(0, else_block)],
                otherwise: then_block,
            },
            Span::default(),
        );
        for (block, value) in [(then_block, 1), (else_block, 2)] {
            builder.assign(
                block,
                Place::local(Local::RETURN),
                Rvalue::Use(Operand::Const(Constant { ty: int, value: ConstVal::Int(value) })),
                Span::default(),
            );
            builder.terminate(block, TerminatorKind::Return, Span::default());
        }
        let body = builder.finish();
        assert_valid(&body);
        assert_eq!(
            body.block(BlockId::ENTRY)
                .terminator
                .as_ref()
                .map(Terminator::successors),
            Some(vec![else_block, then_block])
        );
    }

    #[test]
    fn missing_terminator_is_reported() {
        let tcx = TyCtxt::new();
        let int = tcx.common.i64;
        let mut builder = BodyBuilder::new(decl(int), Vec::new(), Span::default());
        let dangling = builder.block();
        builder.terminate(BlockId::ENTRY, TerminatorKind::Goto(dangling), Span::default());
        let error = validate(&builder.finish()).unwrap_err();
        assert!(error.is::<MissingTerminator, _>());
        assert_eq!(error.to_string(), "block bb1 has no terminator");
    }

    #[test]
    fn unknown_block_and_local_are_reported() {
        let tcx = TyCtxt::new();
        let int = tcx.common.i64;

        let mut builder = BodyBuilder::new(decl(int), Vec::new(), Span::default());
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::Goto(BlockId::from_usize(5)),
            Span::default(),
        );
        assert!(validate(&builder.finish()).unwrap_err().is::<UnknownBlock, _>());

        let mut builder = BodyBuilder::new(decl(int), Vec::new(), Span::default());
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Use(Operand::Copy(Place::local(Local::from_usize(9)))),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        let error = validate(&builder.finish()).unwrap_err();
        assert!(error.is::<UnknownLocal, _>());
        assert_eq!(error.to_string(), "reference to undeclared local _9");
    }

    #[test]
    fn place_projections_print() {
        let place = Place::local(Local::from_usize(1))
            .project(Projection::Deref)
            .project(Projection::Field(2))
            .project(Projection::Index(Local::from_usize(3)))
            .project(Projection::OptionalPayload);
        assert_eq!(place.to_string(), "(*_1).2[_3]?");
    }
}
