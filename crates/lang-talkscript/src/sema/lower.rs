use std::collections::HashMap;

use thiserror::Error;

use crate::syntax::span::Span;

use super::{
    intern::Idx,
    mir::{
        self, AggregateKind, BinOp, BlockId, BodyBuilder, CastKind, ConstVal, Constant, Deferred, Local, LocalDecl,
        Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
    },
    thir::{self, CoerceKind, ExprId, ExprKind, PatId, PatKind, StmtId, StmtKind, UseMode, VarId},
    ty::{TyCtxt, TyId, TyKind},
};

/// The THIR violated a contract the typechecker guarantees.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("invalid THIR: {0}")]
pub struct InvalidThir(pub &'static str);

/// Generic MIR for one body, plus the comptime thunks it references through
/// `Deferred::Thunk`.
#[derive(Debug)]
pub struct Lowered {
    pub body: mir::Body,
    pub thunks: Vec<mir::Body>,
}

pub fn lower(tcx: &TyCtxt, thir: &thir::Body) -> Result<Lowered, InvalidThir> {
    let mut thunks = Vec::new();
    let body = lower_fn(tcx, thir, &mut thunks)?;
    Ok(Lowered { body, thunks })
}

/// Conservatively true for types that may own memory. Generic parameters and
/// opaque results are included; their drops become no-ops after
/// instantiation when the concrete type owns nothing.
pub fn may_need_drop(tcx: &TyCtxt, ty: TyId) -> bool {
    match tcx.kind(ty) {
        TyKind::Bool
        | TyKind::Int(_)
        | TyKind::Float(_)
        | TyKind::Char
        | TyKind::Str
        | TyKind::Void
        | TyKind::Never
        | TyKind::Type { .. }
        | TyKind::Ref { .. }
        | TyKind::Fn { .. }
        | TyKind::Enum { .. }
        | TyKind::Slice(_)
        | TyKind::Infer(_)
        | TyKind::Error => false,
        TyKind::Optional(inner) => may_need_drop(tcx, *inner),
        TyKind::Array { elem, .. } => may_need_drop(tcx, *elem),
        TyKind::Struct(fields) | TyKind::Union(fields) => fields.iter().any(|field| may_need_drop(tcx, field.ty)),
        TyKind::Ptr(_) | TyKind::Adt { .. } | TyKind::Param(_) | TyKind::Opaque { .. } => true,
    }
}

fn lower_fn(tcx: &TyCtxt, thir: &thir::Body, thunks: &mut Vec<mir::Body>) -> Result<mir::Body, InvalidThir> {
    let Some(root) = thir.root else {
        return Err(InvalidThir("body has no root expression"));
    };
    let args = thir
        .params
        .iter()
        .map(|var| {
            let data = &thir[*var];
            LocalDecl {
                ty: data.ty,
                mutable: data.mutable,
                name: Some(data.name),
                span: data.span,
            }
        })
        .collect();
    let ret = LocalDecl {
        ty: thir.ret_ty,
        mutable: true,
        name: None,
        span: thir.span,
    };
    let builder = BodyBuilder::new(ret, args, thir.span);
    let mut lowerer = Lowerer::new(tcx, thir, builder, thunks);
    lowerer.scopes.push(Scope::default());
    for (index, var) in thir.params.iter().enumerate() {
        let local = Local::from_usize(index + 1);
        lowerer.vars.insert(*var, local);
        lowerer.register(local, thir[*var].ty);
    }
    let block = lowerer.into_dest(BlockId::ENTRY, Place::local(Local::RETURN), root)?;
    let block = lowerer.exit_scopes(block, 0, thir.span);
    lowerer.builder.terminate(block, TerminatorKind::Return, thir.span);
    Ok(lowerer.finish())
}

#[derive(Debug, Default)]
struct Scope {
    /// Locals to drop and end, in declaration order.
    locals: Vec<(Local, TyId)>,
}

#[derive(Clone, Debug)]
struct LoopCtx {
    expr: ExprId,
    dest: Place,
    ty: TyId,
    head: BlockId,
    exit: BlockId,
    /// Scope depth at loop entry; exits drop everything deeper.
    depth: usize,
}

#[derive(Clone, Debug)]
enum TestKind {
    /// `place == value`
    Eq { value: ConstVal, ty: TyId },
    Range {
        lo: ConstVal,
        hi: ConstVal,
        inclusive: bool,
        ty: TyId,
    },
    /// Union active field, or optional null (0) and non-null (1).
    Discriminant(u64),
}

#[derive(Clone, Debug)]
struct Test {
    path: Vec<Projection>,
    kind: TestKind,
}

/// One or-free alternative of a pattern: tests to run, then bindings to make.
#[derive(Clone, Debug, Default)]
struct Candidate {
    tests: Vec<Test>,
    bindings: Vec<(VarId, Vec<Projection>, UseMode)>,
}

struct Lowerer<'a, 't> {
    tcx: &'a TyCtxt,
    thir: &'a thir::Body,
    builder: BodyBuilder,
    block_count: usize,
    vars: HashMap<VarId, Local>,
    scopes: Vec<Scope>,
    loops: Vec<LoopCtx>,
    thunks: &'t mut Vec<mir::Body>,
}

fn constant(ty: TyId, value: ConstVal) -> Operand {
    Operand::Const(Constant { ty, value })
}

fn extend_place(place: &Place, path: &[Projection]) -> Place {
    let mut place = place.clone();
    place.projection.extend_from_slice(path);
    place
}

fn product(left: Vec<Candidate>, right: Vec<Candidate>) -> Vec<Candidate> {
    let mut out = Vec::with_capacity(left.len() * right.len());
    for a in &left {
        for b in &right {
            let mut merged = a.clone();
            merged.tests.extend(b.tests.iter().cloned());
            merged.bindings.extend(b.bindings.iter().cloned());
            out.push(merged);
        }
    }
    out
}

impl<'a, 't> Lowerer<'a, 't> {
    fn new(tcx: &'a TyCtxt, thir: &'a thir::Body, builder: BodyBuilder, thunks: &'t mut Vec<mir::Body>) -> Self {
        Self {
            tcx,
            thir,
            builder,
            block_count: 1,
            vars: HashMap::new(),
            scopes: Vec::new(),
            loops: Vec::new(),
            thunks,
        }
    }

    fn finish(mut self) -> mir::Body {
        for index in 0..self.block_count {
            let block = BlockId::from_usize(index);
            if !self.builder.is_terminated(block) {
                self.builder
                    .terminate(block, TerminatorKind::Unreachable, Span::default());
            }
        }
        self.builder.finish()
    }

    // -- blocks, locals, and scopes ------------------------------------------

    fn new_block(&mut self) -> BlockId {
        self.block_count += 1;
        self.builder.block()
    }

    fn goto(&mut self, from: BlockId, to: BlockId, span: Span) {
        self.builder.terminate(from, TerminatorKind::Goto(to), span);
    }

    fn switch(&mut self, block: BlockId, discr: Operand, zero: BlockId, otherwise: BlockId, span: Span) {
        self.builder.terminate(
            block,
            TerminatorKind::SwitchInt { discr, targets: vec![(0, zero)], otherwise },
            span,
        );
    }

    fn register(&mut self, local: Local, ty: TyId) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.locals.push((local, ty));
        }
    }

    fn temp(&mut self, ty: TyId, span: Span) -> Local {
        let local = self.builder.local(LocalDecl { ty, mutable: true, name: None, span });
        self.register(local, ty);
        local
    }

    fn var_local(&self, var: VarId) -> Result<Local, InvalidThir> {
        match self.vars.get(&var) {
            Some(local) => Ok(*local),
            None => Err(InvalidThir("variable used before it is bound")),
        }
    }

    /// Returns the local for `var`, creating it in the current scope on first use.
    /// Or-pattern alternatives binding the same variable share one local.
    fn bind_var(&mut self, var: VarId) -> Local {
        if let Some(local) = self.vars.get(&var) {
            return *local;
        }
        let thir = self.thir;
        let data = &thir[var];
        let local = self.builder.local(LocalDecl {
            ty: data.ty,
            mutable: data.mutable,
            name: Some(data.name),
            span: data.span,
        });
        self.register(local, data.ty);
        self.vars.insert(var, local);
        local
    }

    /// Drops and ends every local in scopes `depth..`, innermost first,
    /// without popping them. Used for both normal exits and early exits.
    fn exit_scopes(&mut self, mut block: BlockId, depth: usize, span: Span) -> BlockId {
        let pending: Vec<(Local, TyId)> = self.scopes[depth.min(self.scopes.len())..]
            .iter()
            .rev()
            .flat_map(|scope| scope.locals.iter().rev().copied())
            .collect();
        for (local, ty) in pending {
            if may_need_drop(self.tcx, ty) {
                let next = self.new_block();
                self.builder.terminate(
                    block,
                    TerminatorKind::Drop { place: Place::local(local), target: next },
                    span,
                );
                block = next;
            }
            self.builder.push(block, StatementKind::StorageDead(local), span);
        }
        block
    }

    fn pop_scope(&mut self, block: BlockId, span: Span) -> BlockId {
        let depth = self.scopes.len().saturating_sub(1);
        let block = self.exit_scopes(block, depth, span);
        self.scopes.pop();
        block
    }

    fn assign_void(&mut self, block: BlockId, dest: Place, ty: TyId, span: Span) -> Result<(), InvalidThir> {
        match self.tcx.kind(ty) {
            TyKind::Void => {
                self.builder
                    .assign(block, dest, Rvalue::Use(constant(ty, ConstVal::Void)), span);
                Ok(())
            }
            TyKind::Never => Ok(()),
            _ => Err(InvalidThir("value-less expression of a non-void type")),
        }
    }

    // -- comptime thunks -----------------------------------------------------

    fn lower_thunk(&mut self, expr: ExprId) -> Result<u32, InvalidThir> {
        let thir = self.thir;
        let data = &thir[expr];
        let ret = LocalDecl {
            ty: data.ty,
            mutable: true,
            name: None,
            span: data.span,
        };
        let builder = BodyBuilder::new(ret, Vec::new(), data.span);
        let mut child = Lowerer::new(self.tcx, thir, builder, &mut *self.thunks);
        child.scopes.push(Scope::default());
        let block = child.into_dest(BlockId::ENTRY, Place::local(Local::RETURN), expr)?;
        let block = child.exit_scopes(block, 0, data.span);
        child.builder.terminate(block, TerminatorKind::Return, data.span);
        let body = child.finish();
        let Ok(index) = u32::try_from(self.thunks.len()) else {
            return Err(InvalidThir("too many comptime thunks in one body"));
        };
        self.thunks.push(body);
        Ok(index)
    }

    // -- places and operands -------------------------------------------------

    fn as_place(&mut self, block: BlockId, expr_id: ExprId) -> Result<(BlockId, Place), InvalidThir> {
        let thir = self.thir;
        let expr = &thir[expr_id];
        match &expr.kind {
            ExprKind::Var(var) => Ok((block, Place::local(self.var_local(*var)?))),
            ExprKind::Deref(inner) => {
                let (block, place) = self.as_place(block, *inner)?;
                Ok((block, place.project(Projection::Deref)))
            }
            ExprKind::Field { base, index } => {
                let (block, place) = self.as_place(block, *base)?;
                Ok((block, place.project(Projection::Field(*index))))
            }
            ExprKind::Index { base, index } => {
                let (block, place) = self.as_place(block, *base)?;
                let (block, operand) = self.as_operand(block, *index)?;
                let index_local = self.temp(thir[*index].ty, expr.span);
                self.builder
                    .assign(block, Place::local(index_local), Rvalue::Use(operand), expr.span);
                Ok((block, place.project(Projection::Index(index_local))))
            }
            _ => {
                let local = self.temp(expr.ty, expr.span);
                let block = self.into_dest(block, Place::local(local), expr_id)?;
                Ok((block, Place::local(local)))
            }
        }
    }

    fn as_operand(&mut self, block: BlockId, expr_id: ExprId) -> Result<(BlockId, Operand), InvalidThir> {
        let (block, rvalue) = self.as_rvalue(block, expr_id)?;
        match rvalue {
            Rvalue::Use(operand) => Ok((block, operand)),
            other => {
                let thir = self.thir;
                let expr = &thir[expr_id];
                let local = self.temp(expr.ty, expr.span);
                self.builder.assign(block, Place::local(local), other, expr.span);
                Ok((block, Operand::Move(Place::local(local))))
            }
        }
    }

    fn operands(&mut self, mut block: BlockId, exprs: &[ExprId]) -> Result<(BlockId, Vec<Operand>), InvalidThir> {
        let mut operands = Vec::with_capacity(exprs.len());
        for expr in exprs {
            let (next, operand) = self.as_operand(block, *expr)?;
            block = next;
            operands.push(operand);
        }
        Ok((block, operands))
    }

    /// Lowers expressions that map to a single rvalue. Anything else is
    /// evaluated into a temporary that is then moved.
    fn as_rvalue(&mut self, block: BlockId, expr_id: ExprId) -> Result<(BlockId, Rvalue), InvalidThir> {
        let thir = self.thir;
        let expr = &thir[expr_id];
        let (ty, span) = (expr.ty, expr.span);
        match &expr.kind {
            ExprKind::Const(value) => Ok((block, Rvalue::Use(constant(ty, value.clone())))),
            ExprKind::Comptime(inner) => {
                let index = self.lower_thunk(*inner)?;
                let value = ConstVal::Deferred(Deferred::Thunk { owner: thir.owner, index });
                Ok((block, Rvalue::Use(constant(ty, value))))
            }
            ExprKind::Predicate(predicate) => {
                let value = ConstVal::Deferred(Deferred::Predicate(predicate.clone()));
                Ok((block, Rvalue::Use(constant(ty, value))))
            }
            ExprKind::Use { place, mode } => {
                let (block, place) = self.as_place(block, *place)?;
                let operand = match mode {
                    UseMode::Copy => Operand::Copy(place),
                    UseMode::Move => Operand::Move(place),
                };
                Ok((block, Rvalue::Use(operand)))
            }
            ExprKind::Ref { mutable, place } => {
                let (block, place) = self.as_place(block, *place)?;
                Ok((block, Rvalue::Ref { mutable: *mutable, place }))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (block, lhs) = self.as_operand(block, *lhs)?;
                let (block, rhs) = self.as_operand(block, *rhs)?;
                Ok((block, Rvalue::Binary(*op, lhs, rhs)))
            }
            ExprKind::Unary { op, operand } => {
                let (block, operand) = self.as_operand(block, *operand)?;
                Ok((block, Rvalue::Unary(*op, operand)))
            }
            ExprKind::Cast { kind, operand } => {
                let (block, operand) = self.as_operand(block, *operand)?;
                Ok((block, Rvalue::Cast(*kind, operand, ty)))
            }
            ExprKind::Coerce { kind, operand } if *kind != CoerceKind::NeverToAny => {
                let (block, operand) = self.as_operand(block, *operand)?;
                let rvalue = match kind {
                    CoerceKind::PtrToRef => Rvalue::Cast(CastKind::PtrToRef, operand, ty),
                    CoerceKind::ArrayToSlice => Rvalue::Cast(CastKind::ArrayToSlice, operand, ty),
                    _ => Rvalue::Aggregate(AggregateKind::Some { ty }, vec![operand]),
                };
                Ok((block, rvalue))
            }
            ExprKind::StructLit { fields } => {
                let (block, operands) = self.operands(block, fields)?;
                Ok((block, Rvalue::Aggregate(AggregateKind::Struct { ty }, operands)))
            }
            ExprKind::UnionLit { field, value } => {
                let (block, operand) = self.as_operand(block, *value)?;
                Ok((
                    block,
                    Rvalue::Aggregate(AggregateKind::Union { ty, field: *field }, vec![operand]),
                ))
            }
            ExprKind::Array(elems) => {
                let TyKind::Array { elem, .. } = self.tcx.kind(ty) else {
                    return Err(InvalidThir("array literal of a non-array type"));
                };
                let elem = *elem;
                let (block, operands) = self.operands(block, elems)?;
                Ok((block, Rvalue::Aggregate(AggregateKind::Array { elem }, operands)))
            }
            ExprKind::ArrayRepeat { value, count } => {
                let (block, operand) = self.as_operand(block, *value)?;
                Ok((block, Rvalue::Repeat(operand, *count)))
            }
            _ => {
                let local = self.temp(ty, span);
                let block = self.into_dest(block, Place::local(local), expr_id)?;
                Ok((block, Rvalue::Use(Operand::Move(Place::local(local)))))
            }
        }
    }

    // -- expressions into destinations ---------------------------------------

    /// Evaluates `expr_id` into `dest` and returns the block where execution
    /// continues. After divergence that block is unreachable.
    fn into_dest(&mut self, block: BlockId, dest: Place, expr_id: ExprId) -> Result<BlockId, InvalidThir> {
        let thir = self.thir;
        let expr = &thir[expr_id];
        let (ty, span) = (expr.ty, expr.span);
        match &expr.kind {
            ExprKind::Var(_) | ExprKind::Deref(_) | ExprKind::Field { .. } | ExprKind::Index { .. } => {
                Err(InvalidThir("place expression in value position without `Use`"))
            }
            ExprKind::UnionRead { base, field } => {
                let (block, base) = self.as_place(block, *base)?;
                let discr = self.temp(self.tcx.common.u64, span);
                self.builder
                    .assign(block, Place::local(discr), Rvalue::Discriminant(base.clone()), span);
                let some_block = self.new_block();
                let null_block = self.new_block();
                let join = self.new_block();
                self.builder.terminate(
                    block,
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(Place::local(discr)),
                        targets: vec![(i128::from(*field), some_block)],
                        otherwise: null_block,
                    },
                    span,
                );
                self.builder.assign(
                    some_block,
                    dest.clone(),
                    Rvalue::Aggregate(
                        AggregateKind::Some { ty },
                        vec![Operand::Copy(base.project(Projection::Field(*field)))],
                    ),
                    span,
                );
                self.goto(some_block, join, span);
                self.builder
                    .assign(null_block, dest, Rvalue::Use(constant(ty, ConstVal::Null)), span);
                self.goto(null_block, join, span);
                Ok(join)
            }
            ExprKind::And { lhs, rhs } => self.lower_logical(block, dest, *lhs, *rhs, true, ty, span),
            ExprKind::Or { lhs, rhs } => self.lower_logical(block, dest, *lhs, *rhs, false, ty, span),
            ExprKind::Coerce { kind: CoerceKind::NeverToAny, operand } => self.into_dest(block, dest, *operand),
            ExprKind::Call { callee, args } => {
                let (mut block, operands) = self.operands(block, args)?;
                let callee = match callee {
                    thir::Callee::Fn(instance) => mir::Callee::Fn(instance.clone()),
                    thir::Callee::Intrinsic(intrinsic) => mir::Callee::Intrinsic(*intrinsic),
                    thir::Callee::Indirect(function) => {
                        let (next, operand) = self.as_operand(block, *function)?;
                        block = next;
                        mir::Callee::Indirect(operand)
                    }
                };
                let next = self.new_block();
                let target = if matches!(self.tcx.kind(ty), TyKind::Never) { None } else { Some(next) };
                self.builder.terminate(
                    block,
                    TerminatorKind::Call { callee, args: operands, dest, target },
                    span,
                );
                Ok(next)
            }
            ExprKind::OptionalMap { scrutinee, payload, body, wrap } => {
                let scrutinee_local = self.temp(thir[*scrutinee].ty, span);
                let block = self.into_dest(block, Place::local(scrutinee_local), *scrutinee)?;
                let discr = self.temp(self.tcx.common.u64, span);
                self.builder.assign(
                    block,
                    Place::local(discr),
                    Rvalue::Discriminant(Place::local(scrutinee_local)),
                    span,
                );
                let some_block = self.new_block();
                let null_block = self.new_block();
                let join = self.new_block();
                self.switch(block, Operand::Copy(Place::local(discr)), null_block, some_block, span);
                let payload_local = self.bind_var(*payload);
                self.builder.assign(
                    some_block,
                    Place::local(payload_local),
                    Rvalue::Use(Operand::Move(
                        Place::local(scrutinee_local).project(Projection::OptionalPayload),
                    )),
                    span,
                );
                let end = if *wrap {
                    let inner = self.temp(thir[*body].ty, span);
                    let end = self.into_dest(some_block, Place::local(inner), *body)?;
                    self.builder.assign(
                        end,
                        dest.clone(),
                        Rvalue::Aggregate(AggregateKind::Some { ty }, vec![Operand::Move(Place::local(inner))]),
                        span,
                    );
                    end
                } else {
                    self.into_dest(some_block, dest.clone(), *body)?
                };
                self.goto(end, join, span);
                self.builder
                    .assign(null_block, dest, Rvalue::Use(constant(ty, ConstVal::Null)), span);
                self.goto(null_block, join, span);
                Ok(join)
            }
            ExprKind::Block { stmts, tail } => {
                self.scopes.push(Scope::default());
                let mut block = block;
                for stmt in stmts {
                    block = self.lower_stmt(block, *stmt)?;
                }
                match tail {
                    Some(tail) => block = self.into_dest(block, dest, *tail)?,
                    None => self.assign_void(block, dest, ty, span)?,
                }
                Ok(self.pop_scope(block, span))
            }
            ExprKind::If { cond, then, else_ } | ExprKind::ComptimeIf { cond, then, else_ } => {
                let (block, cond) = self.as_operand(block, *cond)?;
                let then_block = self.new_block();
                let else_block = self.new_block();
                let join = self.new_block();
                self.switch(block, cond, else_block, then_block, span);
                let end = self.into_dest(then_block, dest.clone(), *then)?;
                self.goto(end, join, span);
                let end = match else_ {
                    Some(else_) => self.into_dest(else_block, dest, *else_)?,
                    None => {
                        self.assign_void(else_block, dest, ty, span)?;
                        else_block
                    }
                };
                self.goto(end, join, span);
                Ok(join)
            }
            ExprKind::Match { scrutinee, arms } => self.lower_match(block, dest, *scrutinee, arms, span),
            ExprKind::Loop { body } => {
                let head = self.new_block();
                let exit = self.new_block();
                self.goto(block, head, span);
                self.loops.push(LoopCtx {
                    expr: expr_id,
                    dest,
                    ty,
                    head,
                    exit,
                    depth: self.scopes.len(),
                });
                let body_local = self.temp(thir[*body].ty, span);
                let end = self.into_dest(head, Place::local(body_local), *body);
                self.loops.pop();
                let end = end?;
                self.goto(end, head, span);
                Ok(exit)
            }
            ExprKind::Break { target, value } => {
                let ctx = self.find_loop(*target)?;
                let block = match value {
                    Some(value) => self.into_dest(block, ctx.dest.clone(), *value)?,
                    None => {
                        self.assign_void(block, ctx.dest.clone(), ctx.ty, span)?;
                        block
                    }
                };
                let block = self.exit_scopes(block, ctx.depth, span);
                self.goto(block, ctx.exit, span);
                Ok(self.new_block())
            }
            ExprKind::Continue { target } => {
                let ctx = self.find_loop(*target)?;
                let block = self.exit_scopes(block, ctx.depth, span);
                self.goto(block, ctx.head, span);
                Ok(self.new_block())
            }
            ExprKind::Return(value) => {
                let block = match value {
                    Some(value) => self.into_dest(block, Place::local(Local::RETURN), *value)?,
                    None => {
                        self.assign_void(block, Place::local(Local::RETURN), thir.ret_ty, span)?;
                        block
                    }
                };
                let block = self.exit_scopes(block, 0, span);
                self.builder.terminate(block, TerminatorKind::Return, span);
                Ok(self.new_block())
            }
            ExprKind::Assign { place, value } => {
                let (block, operand) = self.as_operand(block, *value)?;
                let (mut block, target) = self.as_place(block, *place)?;
                if may_need_drop(self.tcx, thir[*place].ty) {
                    let next = self.new_block();
                    self.builder.terminate(
                        block,
                        TerminatorKind::Drop { place: target.clone(), target: next },
                        span,
                    );
                    block = next;
                }
                self.builder.assign(block, target, Rvalue::Use(operand), span);
                self.assign_void(block, dest, ty, span)?;
                Ok(block)
            }
            ExprKind::CompoundAssign { op, place, value } => {
                let (block, operand) = self.as_operand(block, *value)?;
                let (block, target) = self.as_place(block, *place)?;
                self.builder.assign(
                    block,
                    target.clone(),
                    Rvalue::Binary(*op, Operand::Copy(target), operand),
                    span,
                );
                self.assign_void(block, dest, ty, span)?;
                Ok(block)
            }
            _ => {
                let (block, rvalue) = self.as_rvalue(block, expr_id)?;
                self.builder.assign(block, dest, rvalue, span);
                Ok(block)
            }
        }
    }

    fn find_loop(&self, target: ExprId) -> Result<LoopCtx, InvalidThir> {
        match self.loops.iter().rev().find(|ctx| ctx.expr == target) {
            Some(ctx) => Ok(ctx.clone()),
            None => Err(InvalidThir("break or continue outside its target loop")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_logical(
        &mut self,
        block: BlockId,
        dest: Place,
        lhs: ExprId,
        rhs: ExprId,
        is_and: bool,
        ty: TyId,
        span: Span,
    ) -> Result<BlockId, InvalidThir> {
        let (block, lhs) = self.as_operand(block, lhs)?;
        let rhs_block = self.new_block();
        let short_block = self.new_block();
        let join = self.new_block();
        if is_and {
            self.switch(block, lhs, short_block, rhs_block, span);
        } else {
            self.switch(block, lhs, rhs_block, short_block, span);
        }
        let end = self.into_dest(rhs_block, dest.clone(), rhs)?;
        self.goto(end, join, span);
        self.builder.assign(
            short_block,
            dest,
            Rvalue::Use(constant(ty, ConstVal::Bool(!is_and))),
            span,
        );
        self.goto(short_block, join, span);
        Ok(join)
    }

    // -- statements ----------------------------------------------------------

    fn lower_stmt(&mut self, block: BlockId, stmt_id: StmtId) -> Result<BlockId, InvalidThir> {
        let thir = self.thir;
        let stmt = &thir[stmt_id];
        match &stmt.kind {
            StmtKind::Let { pat, init } => match (&thir[*pat].kind, init) {
                (PatKind::Binding { var, .. }, Some(init)) => {
                    let local = self.bind_var(*var);
                    self.into_dest(block, Place::local(local), *init)
                }
                (PatKind::Binding { var, .. }, None) => {
                    self.bind_var(*var);
                    Ok(block)
                }
                (_, Some(init)) => {
                    let local = self.temp(thir[*pat].ty, stmt.span);
                    let block = self.into_dest(block, Place::local(local), *init)?;
                    let candidates = self.flatten(*pat, Vec::new())?;
                    let [candidate] = candidates.as_slice() else {
                        return Err(InvalidThir("`let` pattern has alternatives"));
                    };
                    if !candidate.tests.is_empty() {
                        return Err(InvalidThir("`let` pattern is refutable"));
                    }
                    self.bind_candidate(block, &Place::local(local), candidate, stmt.span);
                    Ok(block)
                }
                (_, None) => Err(InvalidThir("destructuring `let` without an initializer")),
            },
            StmtKind::Expr(expr) => {
                let local = self.temp(thir[*expr].ty, stmt.span);
                self.into_dest(block, Place::local(local), *expr)
            }
        }
    }

    // -- match ---------------------------------------------------------------

    /// Expands a pattern into or-free candidates with tests along projection paths.
    fn flatten(&self, pat_id: PatId, path: Vec<Projection>) -> Result<Vec<Candidate>, InvalidThir> {
        let thir = self.thir;
        let pat = &thir[pat_id];
        let single = |test: Test| Candidate { tests: vec![test], bindings: Vec::new() };
        match &pat.kind {
            PatKind::Wild => Ok(vec![Candidate::default()]),
            PatKind::Binding { var, mode } => Ok(vec![Candidate {
                tests: Vec::new(),
                bindings: vec![(*var, path, *mode)],
            }]),
            PatKind::Const(ConstVal::Null) => Ok(vec![single(Test { path, kind: TestKind::Discriminant(0) })]),
            PatKind::Const(value) => Ok(vec![single(Test {
                path,
                kind: TestKind::Eq { value: value.clone(), ty: pat.ty },
            })]),
            PatKind::Range { lo, hi, inclusive } => Ok(vec![single(Test {
                path,
                kind: TestKind::Range {
                    lo: lo.clone(),
                    hi: hi.clone(),
                    inclusive: *inclusive,
                    ty: pat.ty,
                },
            })]),
            PatKind::Struct { fields } => {
                let mut candidates = vec![Candidate::default()];
                for field in fields {
                    let mut field_path = path.clone();
                    field_path.push(Projection::Field(field.index));
                    let sub = self.flatten(field.pat, field_path)?;
                    candidates = product(candidates, sub);
                }
                Ok(candidates)
            }
            PatKind::Union { field, pat } => {
                let head = single(Test {
                    path: path.clone(),
                    kind: TestKind::Discriminant(u64::from(*field)),
                });
                let mut payload_path = path;
                payload_path.push(Projection::Field(*field));
                Ok(product(vec![head], self.flatten(*pat, payload_path)?))
            }
            PatKind::OptionalSome(inner) => {
                let head = single(Test {
                    path: path.clone(),
                    kind: TestKind::Discriminant(1),
                });
                let mut payload_path = path;
                payload_path.push(Projection::OptionalPayload);
                Ok(product(vec![head], self.flatten(*inner, payload_path)?))
            }
            PatKind::Or(alternatives) => {
                let mut candidates = Vec::new();
                for alternative in alternatives {
                    candidates.extend(self.flatten(*alternative, path.clone())?);
                }
                Ok(candidates)
            }
            PatKind::Deref(inner) => {
                let mut inner_path = path;
                inner_path.push(Projection::Deref);
                self.flatten(*inner, inner_path)
            }
        }
    }

    /// Emits one test; returns the block reached when it passes.
    fn emit_test(&mut self, block: BlockId, scrutinee: &Place, test: &Test, fail: BlockId, span: Span) -> BlockId {
        let place = extend_place(scrutinee, &test.path);
        let pass = self.new_block();
        match &test.kind {
            TestKind::Discriminant(value) => {
                let discr = self.temp(self.tcx.common.u64, span);
                self.builder
                    .assign(block, Place::local(discr), Rvalue::Discriminant(place), span);
                self.builder.terminate(
                    block,
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(Place::local(discr)),
                        targets: vec![(i128::from(*value), pass)],
                        otherwise: fail,
                    },
                    span,
                );
            }
            TestKind::Eq { value, ty } => {
                let result = self.temp(self.tcx.common.bool_, span);
                self.builder.assign(
                    block,
                    Place::local(result),
                    Rvalue::Binary(BinOp::Eq, Operand::Copy(place), constant(*ty, value.clone())),
                    span,
                );
                self.switch(block, Operand::Copy(Place::local(result)), fail, pass, span);
            }
            TestKind::Range { lo, hi, inclusive, ty } => {
                let low = self.temp(self.tcx.common.bool_, span);
                self.builder.assign(
                    block,
                    Place::local(low),
                    Rvalue::Binary(BinOp::Ge, Operand::Copy(place.clone()), constant(*ty, lo.clone())),
                    span,
                );
                let middle = self.new_block();
                self.switch(block, Operand::Copy(Place::local(low)), fail, middle, span);
                let high = self.temp(self.tcx.common.bool_, span);
                let op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                self.builder.assign(
                    middle,
                    Place::local(high),
                    Rvalue::Binary(op, Operand::Copy(place), constant(*ty, hi.clone())),
                    span,
                );
                self.switch(middle, Operand::Copy(Place::local(high)), fail, pass, span);
            }
        }
        pass
    }

    fn bind_candidate(&mut self, block: BlockId, scrutinee: &Place, candidate: &Candidate, span: Span) {
        for (var, path, mode) in &candidate.bindings {
            let local = self.bind_var(*var);
            let place = extend_place(scrutinee, path);
            let operand = match mode {
                UseMode::Copy => Operand::Copy(place),
                UseMode::Move => Operand::Move(place),
            };
            self.builder
                .assign(block, Place::local(local), Rvalue::Use(operand), span);
        }
    }

    fn lower_match(
        &mut self,
        block: BlockId,
        dest: Place,
        scrutinee: ExprId,
        arms: &[thir::Arm],
        span: Span,
    ) -> Result<BlockId, InvalidThir> {
        let (block, scrutinee) = self.as_place(block, scrutinee)?;
        let join = self.new_block();
        let mut next_test = block;
        for arm in arms {
            let body_block = self.new_block();
            for candidate in self.flatten(arm.pat, Vec::new())? {
                let fail = self.new_block();
                let mut current = next_test;
                for test in &candidate.tests {
                    current = self.emit_test(current, &scrutinee, test, fail, arm.span);
                }
                self.bind_candidate(current, &scrutinee, &candidate, arm.span);
                match arm.guard {
                    Some(guard) => {
                        let (end, guard) = self.as_operand(current, guard)?;
                        self.switch(end, guard, fail, body_block, arm.span);
                    }
                    None => self.goto(current, body_block, arm.span),
                }
                next_test = fail;
            }
            let end = self.into_dest(body_block, dest.clone(), arm.body)?;
            self.goto(end, join, arm.span);
        }
        self.builder.terminate(next_test, TerminatorKind::Unreachable, span);
        Ok(join)
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::{
        sema::{
            def::DefId,
            interpreter::{BodySource, EvalError, Interpreter, InvalidMir, Limits, Value},
            mir::{Instance, validate},
            thir::{Arm, Expr, FieldPat, Pat, Stmt, Var},
            ty::IntTy,
        },
        syntax::symbol::Interner,
    };

    use super::*;

    struct Single(Rc<mir::Body>);

    impl BodySource for Single {
        fn body(&mut self, _: &Instance) -> Option<Rc<mir::Body>> {
            Some(Rc::clone(&self.0))
        }
    }

    struct Build {
        body: thir::Body,
        interner: Interner,
    }

    impl Build {
        fn new(ret: TyId) -> Self {
            Self {
                body: thir::Body::new(DefId::from_usize(0), ret, Span::default()),
                interner: Interner::new(),
            }
        }

        fn expr(&mut self, kind: ExprKind, ty: TyId) -> ExprId {
            self.body.alloc_expr(Expr { kind, ty, span: Span::default() })
        }

        fn var(&mut self, name: &str, ty: TyId, mutable: bool) -> VarId {
            let name = self.interner.intern(name);
            self.body.alloc_var(Var { name, mutable, ty, span: Span::default() })
        }

        fn param(&mut self, name: &str, ty: TyId) -> VarId {
            let var = self.var(name, ty, false);
            self.body.params.push(var);
            var
        }

        fn place(&mut self, var: VarId) -> ExprId {
            let ty = self.body[var].ty;
            self.expr(ExprKind::Var(var), ty)
        }

        fn read(&mut self, var: VarId) -> ExprId {
            let ty = self.body[var].ty;
            let place = self.place(var);
            self.expr(ExprKind::Use { place, mode: UseMode::Copy }, ty)
        }

        fn constant(&mut self, value: ConstVal, ty: TyId) -> ExprId {
            self.expr(ExprKind::Const(value), ty)
        }

        fn pat(&mut self, kind: PatKind, ty: TyId) -> PatId {
            self.body.alloc_pat(Pat { kind, ty, span: Span::default() })
        }

        fn binding(&mut self, var: VarId) -> PatId {
            let ty = self.body[var].ty;
            self.pat(PatKind::Binding { var, mode: UseMode::Copy }, ty)
        }

        fn let_stmt(&mut self, pat: PatId, init: ExprId) -> StmtId {
            self.body.alloc_stmt(Stmt {
                kind: StmtKind::Let { pat, init: Some(init) },
                span: Span::default(),
            })
        }

        fn expr_stmt(&mut self, expr: ExprId) -> StmtId {
            self.body
                .alloc_stmt(Stmt { kind: StmtKind::Expr(expr), span: Span::default() })
        }

        fn block(&mut self, stmts: Vec<StmtId>, tail: Option<ExprId>, ty: TyId) -> ExprId {
            self.expr(ExprKind::Block { stmts, tail }, ty)
        }

        fn finish(mut self, root: ExprId) -> thir::Body {
            self.body.root = Some(root);
            self.body
        }
    }

    fn int(value: i128) -> Value {
        Value::Int { value, ty: IntTy::I64 }
    }

    fn run(tcx: &TyCtxt, body: mir::Body, args: Vec<Value>) -> Result<Value, EvalError> {
        if let Err(error) = validate(&body) {
            panic!("invalid MIR: {error}\n{body}");
        }
        let mut source = Single(Rc::new(body));
        Interpreter::new(tcx, &mut source, Limits::default())
            .eval(Instance { def: DefId::from_usize(0), args: Vec::new() }, args)
    }

    fn lower_and_run(tcx: &TyCtxt, thir: &thir::Body, args: Vec<Value>) -> Value {
        let lowered = match lower(tcx, thir) {
            Ok(lowered) => lowered,
            Err(error) => panic!("{error}"),
        };
        match run(tcx, lowered.body, args) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        }
    }

    #[test]
    fn let_and_arithmetic() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let mut b = Build::new(ty);
        let x = b.param("x", ty);
        let y = b.var("y", ty, false);
        let x_value = b.read(x);
        let one = b.constant(ConstVal::Int(1), ty);
        let sum = b.expr(ExprKind::Binary { op: BinOp::Add, lhs: x_value, rhs: one }, ty);
        let y_pat = b.binding(y);
        let let_y = b.let_stmt(y_pat, sum);
        let y_value = b.read(y);
        let root = b.block(vec![let_y], Some(y_value), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(41)]), int(42));
    }

    #[test]
    fn if_else_selects_branch() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;
        let mut b = Build::new(ty);
        let flag = b.param("flag", bool_ty);
        let cond = b.read(flag);
        let one = b.constant(ConstVal::Int(1), ty);
        let two = b.constant(ConstVal::Int(2), ty);
        let then = b.block(Vec::new(), Some(one), ty);
        let else_ = b.block(Vec::new(), Some(two), ty);
        let branch = b.expr(ExprKind::If { cond, then, else_: Some(else_) }, ty);
        let root = b.block(Vec::new(), Some(branch), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, vec![Value::Bool(true)]), int(1));
        assert_eq!(lower_and_run(&tcx, &thir, vec![Value::Bool(false)]), int(2));
    }

    #[test]
    fn loop_with_break_value() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let void = tcx.common.void;
        let never = tcx.common.never;
        let bool_ty = tcx.common.bool_;
        let mut b = Build::new(ty);
        let n = b.param("n", ty);
        let i = b.var("i", ty, true);

        let zero = b.constant(ConstVal::Int(0), ty);
        let i_pat = b.binding(i);
        let let_i = b.let_stmt(i_pat, zero);

        let placeholder = b.constant(ConstVal::Void, void);
        let loop_expr = b.expr(ExprKind::Loop { body: placeholder }, ty);

        let i_value = b.read(i);
        let n_value = b.read(n);
        let cond = b.expr(ExprKind::Binary { op: BinOp::Eq, lhs: i_value, rhs: n_value }, bool_ty);
        let break_value = b.read(i);
        let break_expr = b.expr(ExprKind::Break { target: loop_expr, value: Some(break_value) }, never);
        let then = b.block(Vec::new(), Some(break_expr), never);
        let check = b.expr(ExprKind::If { cond, then, else_: None }, void);
        let check_stmt = b.expr_stmt(check);
        let i_place = b.place(i);
        let one = b.constant(ConstVal::Int(1), ty);
        let increment = b.expr(
            ExprKind::CompoundAssign { op: BinOp::Add, place: i_place, value: one },
            void,
        );
        let increment_stmt = b.expr_stmt(increment);
        let loop_body = b.block(vec![check_stmt, increment_stmt], None, void);
        b.body[loop_expr].kind = ExprKind::Loop { body: loop_body };

        let root = b.block(vec![let_i], Some(loop_expr), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(5)]), int(5));
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(0)]), int(0));
    }

    #[test]
    fn match_on_union_binds_payload() {
        let mut tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let union_ty = tcx.adt(DefId::from_usize(50), Vec::new());
        let mut b = Build::new(ty);
        let u = b.var("u", union_ty, false);
        let x = b.var("x", ty, false);
        let y = b.var("y", ty, false);

        let seven = b.constant(ConstVal::Int(7), ty);
        let union_value = b.expr(ExprKind::UnionLit { field: 1, value: seven }, union_ty);
        let u_pat = b.binding(u);
        let let_u = b.let_stmt(u_pat, union_value);

        let x_pat = b.binding(x);
        let lhs_pat = b.pat(PatKind::Union { field: 0, pat: x_pat }, union_ty);
        let y_pat = b.binding(y);
        let rhs_pat = b.pat(PatKind::Union { field: 1, pat: y_pat }, union_ty);
        let x_value = b.read(x);
        let y_value = b.read(y);
        let hundred = b.constant(ConstVal::Int(100), ty);
        let rhs_body = b.expr(ExprKind::Binary { op: BinOp::Add, lhs: y_value, rhs: hundred }, ty);
        let scrutinee = b.place(u);
        let arms = vec![
            Arm {
                pat: lhs_pat,
                guard: None,
                body: x_value,
                span: Span::default(),
            },
            Arm {
                pat: rhs_pat,
                guard: None,
                body: rhs_body,
                span: Span::default(),
            },
        ];
        let matched = b.expr(ExprKind::Match { scrutinee, arms }, ty);
        let root = b.block(vec![let_u], Some(matched), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, Vec::new()), int(107));
    }

    #[test]
    fn or_pattern_and_struct_pattern() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let mut b = Build::new(ty);
        let n = b.param("n", ty);

        let one = b.pat(PatKind::Const(ConstVal::Int(1)), ty);
        let two = b.pat(PatKind::Const(ConstVal::Int(2)), ty);
        let one_or_two = b.pat(PatKind::Or(vec![one, two]), ty);
        let range = b.pat(
            PatKind::Range {
                lo: ConstVal::Int(10),
                hi: ConstVal::Int(20),
                inclusive: false,
            },
            ty,
        );
        let wild = b.pat(PatKind::Wild, ty);
        let ten = b.constant(ConstVal::Int(10), ty);
        let twenty = b.constant(ConstVal::Int(20), ty);
        let thirty = b.constant(ConstVal::Int(30), ty);
        let scrutinee = b.place(n);
        let arm = |pat, body| Arm { pat, guard: None, body, span: Span::default() };
        let matched = b.expr(
            ExprKind::Match {
                scrutinee,
                arms: vec![arm(one_or_two, ten), arm(range, twenty), arm(wild, thirty)],
            },
            ty,
        );
        let root = b.block(Vec::new(), Some(matched), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(2)]), int(10));
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(15)]), int(20));
        assert_eq!(lower_and_run(&tcx, &thir, vec![int(20)]), int(30));
    }

    #[test]
    fn struct_pattern_destructures_in_let() {
        let mut tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let pair = tcx.adt(DefId::from_usize(60), Vec::new());
        let mut b = Build::new(ty);
        let a = b.var("a", ty, false);
        let c = b.var("c", ty, false);
        let three = b.constant(ConstVal::Int(3), ty);
        let four = b.constant(ConstVal::Int(4), ty);
        let value = b.expr(ExprKind::StructLit { fields: vec![three, four] }, pair);
        let a_pat = b.binding(a);
        let c_pat = b.binding(c);
        let pattern = b.pat(
            PatKind::Struct {
                fields: vec![FieldPat { index: 0, pat: a_pat }, FieldPat { index: 1, pat: c_pat }],
            },
            pair,
        );
        let destructure = b.let_stmt(pattern, value);
        let a_value = b.read(a);
        let c_value = b.read(c);
        let product = b.expr(ExprKind::Binary { op: BinOp::Mul, lhs: a_value, rhs: c_value }, ty);
        let root = b.block(vec![destructure], Some(product), ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, Vec::new()), int(12));
    }

    #[test]
    fn and_short_circuits() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;
        let mut b = Build::new(bool_ty);
        let lhs = b.constant(ConstVal::Bool(false), bool_ty);
        let one = b.constant(ConstVal::Int(1), ty);
        let zero = b.constant(ConstVal::Int(0), ty);
        let quotient = b.expr(ExprKind::Binary { op: BinOp::Div, lhs: one, rhs: zero }, ty);
        let zero_again = b.constant(ConstVal::Int(0), ty);
        let rhs = b.expr(
            ExprKind::Binary { op: BinOp::Eq, lhs: quotient, rhs: zero_again },
            bool_ty,
        );
        let both = b.expr(ExprKind::And { lhs, rhs }, bool_ty);
        let root = b.block(Vec::new(), Some(both), bool_ty);
        let thir = b.finish(root);
        assert_eq!(lower_and_run(&tcx, &thir, Vec::new()), Value::Bool(false));
    }

    #[test]
    fn comptime_expression_becomes_a_thunk() {
        let tcx = TyCtxt::new();
        let ty = tcx.common.i64;
        let mut b = Build::new(ty);
        let two = b.constant(ConstVal::Int(2), ty);
        let three = b.constant(ConstVal::Int(3), ty);
        let sum = b.expr(ExprKind::Binary { op: BinOp::Add, lhs: two, rhs: three }, ty);
        let deferred = b.expr(ExprKind::Comptime(sum), ty);
        let root = b.block(Vec::new(), Some(deferred), ty);
        let thir = b.finish(root);

        let lowered = match lower(&tcx, &thir) {
            Ok(lowered) => lowered,
            Err(error) => panic!("{error}"),
        };
        assert_eq!(lowered.thunks.len(), 1);
        assert!(lowered.body.to_string().contains("deferred Thunk"));

        let thunk = lowered.thunks.into_iter().next().expect("one thunk");
        assert_eq!(run(&tcx, thunk, Vec::new()), Ok(int(5)));
        let error = run(&tcx, lowered.body, Vec::new()).unwrap_err();
        assert!(error.is::<InvalidMir, _>());
    }
}
