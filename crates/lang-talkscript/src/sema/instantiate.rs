use std::collections::HashMap;

use thiserror::Error;

use super::{
    def::DefId,
    intern::Idx,
    lower::may_need_drop,
    mir::{
        self, AggregateKind, BlockId, Callee, ConstVal, Deferred, Instance, Operand, Rvalue, StatementKind, Terminator,
        TerminatorKind,
    },
    ty::{Bound, ConstId, ConstKind, ConstValue, Field, GenericArg, ParamRef, Predicate, TyCtxt, TyId, TyKind},
};

/// Services instantiation needs from the rest of the compiler.
pub trait Env {
    type Error: std::error::Error + 'static;

    /// Whether concrete `ty` satisfies the `type(...)` constraint set `constraint`.
    fn satisfies(&mut self, tcx: &mut TyCtxt, ty: TyId, constraint: TyId) -> Result<bool, Self::Error>;

    /// Maps a trait method instance to the impl method that implements it.
    /// Returns `None` when `instance` is not a trait method.
    fn resolve_method(&mut self, tcx: &mut TyCtxt, instance: &Instance) -> Result<Option<Instance>, Self::Error>;

    /// Runs comptime thunk `index` of `owner`.
    fn eval_thunk(&mut self, tcx: &mut TyCtxt, owner: &Instance, index: u32) -> Result<ConstVal, Self::Error>;

    /// Evaluates type function `def` on concrete arguments.
    fn eval_type_fn(&mut self, tcx: &mut TyCtxt, def: DefId, args: &[GenericArg]) -> Result<TyId, Self::Error>;
}

#[derive(Debug, Error)]
pub enum InstantiateError<E: std::error::Error + 'static> {
    #[error("a type or constant is still generic after substitution")]
    NotConcrete,
    #[error("a generic parameter is bound to the wrong kind of argument")]
    KindMismatch,
    #[error("a deferred constant evaluated to an unusable value")]
    BadDeferred,
    #[error(transparent)]
    Env(E),
}

/// Bindings from generic parameters to concrete arguments.
#[derive(Clone, Debug, Default)]
pub struct Subst {
    map: HashMap<ParamRef, GenericArg>,
}

impl Subst {
    pub fn new() -> Self {
        Self::default()
    }

    /// Binds `owner`'s parameters by position.
    pub fn for_owner(owner: DefId, args: &[GenericArg]) -> Self {
        let mut subst = Self::new();
        for (index, arg) in args.iter().enumerate() {
            let index = u32::try_from(index).expect("parameter count fits in u32");
            subst.insert(ParamRef { owner, index }, *arg);
        }
        subst
    }

    pub fn insert(&mut self, param: ParamRef, arg: GenericArg) {
        self.map.insert(param, arg);
    }

    pub fn get(&self, param: ParamRef) -> Option<GenericArg> {
        self.map.get(&param).copied()
    }
}

/// Produces concrete MIR for `instance` from its generic body: folds comptime
/// branches, blanks unreachable blocks, substitutes types, resolves deferred
/// constants and trait calls in reachable code, and removes drops of types
/// that own nothing.
pub fn instantiate<E: Env>(
    tcx: &mut TyCtxt,
    env: &mut E,
    generic: &mir::Body,
    instance: &Instance,
    subst: &Subst,
) -> Result<mir::Body, InstantiateError<E::Error>> {
    let mut body = generic.clone();
    let mut inst = Instantiator {
        tcx,
        env,
        subst,
        instance,
        ty_cache: HashMap::new(),
    };

    let reachable = inst.fold_reachable(&mut body)?;
    let body_span = body.span;
    for (index, block) in body.blocks.iter_mut().enumerate() {
        if reachable[index] {
            continue;
        }
        let span = block.terminator.as_ref().map_or(body_span, |t| t.span);
        block.stmts.clear();
        block.terminator = Some(Terminator { kind: TerminatorKind::Unreachable, span });
    }

    for decl in &mut body.locals {
        decl.ty = inst.subst_ty(decl.ty)?;
    }
    for (index, block) in body.blocks.iter_mut().enumerate() {
        if !reachable[index] {
            continue;
        }
        for stmt in &mut block.stmts {
            inst.instantiate_statement(&mut stmt.kind)?;
        }
        if let Some(terminator) = &mut block.terminator {
            inst.instantiate_terminator(&mut terminator.kind)?;
        }
    }

    let tcx: &TyCtxt = inst.tcx;
    for block in &mut body.blocks {
        let Some(terminator) = &mut block.terminator else {
            continue;
        };
        let replacement = match &terminator.kind {
            TerminatorKind::Drop { place, target }
                if place.projection.is_empty()
                    && body
                        .locals
                        .get(place.local.index())
                        .is_some_and(|decl| !may_need_drop(tcx, decl.ty)) =>
            {
                Some(*target)
            }
            _ => None,
        };
        if let Some(target) = replacement {
            terminator.kind = TerminatorKind::Goto(target);
        }
    }

    if body.locals.iter().any(|decl| !tcx.is_concrete(decl.ty)) {
        return Err(InstantiateError::NotConcrete);
    }
    Ok(body)
}

struct Instantiator<'a, E: Env> {
    tcx: &'a mut TyCtxt,
    env: &'a mut E,
    subst: &'a Subst,
    instance: &'a Instance,
    ty_cache: HashMap<TyId, TyId>,
}

fn switch_key(value: &ConstVal) -> Option<i128> {
    match value {
        ConstVal::Int(value) => Some(*value),
        ConstVal::Bool(value) => Some(i128::from(*value)),
        ConstVal::Char(value) => Some(i128::from(u32::from(*value))),
        _ => None,
    }
}

impl<E: Env> Instantiator<'_, E> {
    /// Walks blocks reachable from the entry, replacing constant switches
    /// with jumps so dead branches are never visited.
    fn fold_reachable(&mut self, body: &mut mir::Body) -> Result<Vec<bool>, InstantiateError<E::Error>> {
        let mut reachable = vec![false; body.blocks.len()];
        let mut work = vec![BlockId::ENTRY];
        while let Some(block) = work.pop() {
            let index = block.index();
            if (index >= reachable.len()) || reachable[index] {
                continue;
            }
            reachable[index] = true;
            let Some(terminator) = body.blocks[index].terminator.as_mut() else {
                continue;
            };
            let folded = match &terminator.kind {
                TerminatorKind::SwitchInt {
                    discr: Operand::Const(constant),
                    targets,
                    otherwise,
                } => {
                    let value = self.resolve_const(constant.value.clone())?;
                    switch_key(&value).map(|key| {
                        targets
                            .iter()
                            .find(|(candidate, _)| *candidate == key)
                            .map_or(*otherwise, |(_, target)| *target)
                    })
                }
                _ => None,
            };
            if let Some(target) = folded {
                terminator.kind = TerminatorKind::Goto(target);
            }
            work.extend(terminator.successors());
        }
        Ok(reachable)
    }

    // -- types and constants -------------------------------------------------

    fn subst_ty(&mut self, ty: TyId) -> Result<TyId, InstantiateError<E::Error>> {
        if let Some(done) = self.ty_cache.get(&ty) {
            return Ok(*done);
        }
        let kind = self.tcx.kind(ty).clone();
        let result = match kind {
            TyKind::Bool
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Char
            | TyKind::Str
            | TyKind::Void
            | TyKind::Never
            | TyKind::Infer(_)
            | TyKind::Error => ty,
            TyKind::Type { bounds } => {
                let mut substituted = Vec::with_capacity(bounds.len());
                for bound in bounds {
                    substituted.push(Bound {
                        trait_def: bound.trait_def,
                        args: self.subst_args(&bound.args)?,
                    });
                }
                self.tcx.type_bound(substituted)
            }
            TyKind::Optional(inner) => {
                let inner = self.subst_ty(inner)?;
                self.tcx.optional(inner)
            }
            TyKind::Ptr(inner) => {
                let inner = self.subst_ty(inner)?;
                self.tcx.ptr(inner)
            }
            TyKind::Slice(inner) => {
                let inner = self.subst_ty(inner)?;
                self.tcx.slice(inner)
            }
            TyKind::Ref { mutable, pointee } => {
                let pointee = self.subst_ty(pointee)?;
                self.tcx.reference(mutable, pointee)
            }
            TyKind::Array { elem, len } => {
                let elem = self.subst_ty(elem)?;
                let len = self.subst_const(len)?;
                self.tcx.array(elem, len)
            }
            TyKind::Fn { params, ret } => {
                let mut substituted = Vec::with_capacity(params.len());
                for param in params {
                    substituted.push(self.subst_ty(param)?);
                }
                let ret = self.subst_ty(ret)?;
                self.tcx.make(TyKind::Fn { params: substituted, ret })
            }
            TyKind::Adt { def, args } => {
                let args = self.subst_args(&args)?;
                self.tcx.adt(def, args)
            }
            TyKind::Struct(fields) => {
                let fields = self.subst_fields(fields)?;
                self.tcx.make(TyKind::Struct(fields))
            }
            TyKind::Union(fields) => {
                let fields = self.subst_fields(fields)?;
                self.tcx.make(TyKind::Union(fields))
            }
            TyKind::Enum { backing, variants } => {
                let backing = self.subst_ty(backing)?;
                self.tcx.make(TyKind::Enum { backing, variants })
            }
            TyKind::Param(param) => match self.subst.get(param) {
                Some(GenericArg::Ty(bound)) => bound,
                Some(GenericArg::Const(_)) => return Err(InstantiateError::KindMismatch),
                None => ty,
            },
            TyKind::Opaque { def, args } => {
                let args = self.subst_args(&args)?;
                if self.tcx.args_concrete(&args) {
                    self.env
                        .eval_type_fn(&mut *self.tcx, def, &args)
                        .map_err(InstantiateError::Env)?
                } else {
                    self.tcx.make(TyKind::Opaque { def, args })
                }
            }
        };
        self.ty_cache.insert(ty, result);
        Ok(result)
    }

    fn subst_fields(&mut self, fields: Vec<Field>) -> Result<Vec<Field>, InstantiateError<E::Error>> {
        let mut substituted = Vec::with_capacity(fields.len());
        for field in fields {
            substituted.push(Field { name: field.name, ty: self.subst_ty(field.ty)? });
        }
        Ok(substituted)
    }

    fn subst_const(&mut self, id: ConstId) -> Result<ConstId, InstantiateError<E::Error>> {
        let kind = self.tcx.const_kind(id).clone();
        match kind {
            ConstKind::Param(param) => match self.subst.get(param) {
                Some(GenericArg::Const(bound)) => Ok(bound),
                Some(GenericArg::Ty(_)) => Err(InstantiateError::KindMismatch),
                None => Ok(id),
            },
            ConstKind::Value(_) | ConstKind::Error => Ok(id),
        }
    }

    fn subst_args(&mut self, args: &[GenericArg]) -> Result<Vec<GenericArg>, InstantiateError<E::Error>> {
        let mut substituted = Vec::with_capacity(args.len());
        for arg in args {
            substituted.push(match arg {
                GenericArg::Ty(ty) => GenericArg::Ty(self.subst_ty(*ty)?),
                GenericArg::Const(id) => GenericArg::Const(self.subst_const(*id)?),
            });
        }
        Ok(substituted)
    }

    fn concrete_ty(&mut self, ty: TyId) -> Result<TyId, InstantiateError<E::Error>> {
        let ty = self.subst_ty(ty)?;
        if self.tcx.is_concrete(ty) { Ok(ty) } else { Err(InstantiateError::NotConcrete) }
    }

    fn resolve_instance(&mut self, instance: Instance) -> Result<Instance, InstantiateError<E::Error>> {
        let substituted = Instance {
            def: instance.def,
            args: self.subst_args(&instance.args)?,
        };
        let resolved = self
            .env
            .resolve_method(&mut *self.tcx, &substituted)
            .map_err(InstantiateError::Env)?;
        Ok(resolved.unwrap_or(substituted))
    }

    fn resolve_const(&mut self, value: ConstVal) -> Result<ConstVal, InstantiateError<E::Error>> {
        match value {
            ConstVal::Fn(instance) => Ok(ConstVal::Fn(self.resolve_instance(instance)?)),
            ConstVal::Type(ty) => Ok(ConstVal::Type(self.concrete_ty(ty)?)),
            ConstVal::Deferred(deferred) => self.resolve_deferred(deferred),
            other => Ok(other),
        }
    }

    fn resolve_deferred(&mut self, deferred: Deferred) -> Result<ConstVal, InstantiateError<E::Error>> {
        match deferred {
            Deferred::Param(id) => {
                let id = self.subst_const(id)?;
                match self.tcx.const_kind(id) {
                    ConstKind::Value(ConstValue::Int(value)) => Ok(ConstVal::Int(*value)),
                    ConstKind::Value(ConstValue::Bool(value)) => Ok(ConstVal::Bool(*value)),
                    ConstKind::Value(ConstValue::Char(value)) => Ok(ConstVal::Char(*value)),
                    ConstKind::Param(_) | ConstKind::Error => Err(InstantiateError::NotConcrete),
                }
            }
            Deferred::Predicate(Predicate::TypeEq(lhs, rhs)) => {
                let lhs = self.concrete_ty(lhs)?;
                let rhs = self.concrete_ty(rhs)?;
                Ok(ConstVal::Bool(lhs == rhs))
            }
            Deferred::Predicate(Predicate::Satisfies { ty, constraint }) => {
                let ty = self.concrete_ty(ty)?;
                let constraint = self.concrete_ty(constraint)?;
                let holds = self
                    .env
                    .satisfies(&mut *self.tcx, ty, constraint)
                    .map_err(InstantiateError::Env)?;
                Ok(ConstVal::Bool(holds))
            }
            Deferred::Thunk { owner, index } => {
                let owner = Instance { def: owner, args: self.instance.args.clone() };
                let value = self
                    .env
                    .eval_thunk(&mut *self.tcx, &owner, index)
                    .map_err(InstantiateError::Env)?;
                match value {
                    ConstVal::Deferred(_) => Err(InstantiateError::BadDeferred),
                    other => self.resolve_const(other),
                }
            }
        }
    }

    // -- body contents -------------------------------------------------------

    fn instantiate_operand(&mut self, operand: &mut Operand) -> Result<(), InstantiateError<E::Error>> {
        if let Operand::Const(constant) = operand {
            constant.ty = self.subst_ty(constant.ty)?;
            let value = std::mem::replace(&mut constant.value, ConstVal::Void);
            constant.value = self.resolve_const(value)?;
        }
        Ok(())
    }

    fn instantiate_aggregate(&mut self, kind: &mut AggregateKind) -> Result<(), InstantiateError<E::Error>> {
        match kind {
            AggregateKind::Array { elem } => *elem = self.subst_ty(*elem)?,
            AggregateKind::Struct { ty } | AggregateKind::Union { ty, .. } | AggregateKind::Some { ty } => {
                *ty = self.subst_ty(*ty)?
            }
        }
        Ok(())
    }

    fn instantiate_rvalue(&mut self, rvalue: &mut Rvalue) -> Result<(), InstantiateError<E::Error>> {
        match rvalue {
            Rvalue::Use(operand) | Rvalue::Unary(_, operand) => self.instantiate_operand(operand)?,
            Rvalue::Binary(_, lhs, rhs) => {
                self.instantiate_operand(lhs)?;
                self.instantiate_operand(rhs)?;
            }
            Rvalue::Cast(_, operand, ty) => {
                self.instantiate_operand(operand)?;
                *ty = self.subst_ty(*ty)?;
            }
            Rvalue::Aggregate(kind, operands) => {
                self.instantiate_aggregate(kind)?;
                for operand in operands {
                    self.instantiate_operand(operand)?;
                }
            }
            Rvalue::Repeat(operand, count) => {
                self.instantiate_operand(operand)?;
                *count = self.subst_const(*count)?;
            }
            Rvalue::Ref { .. } | Rvalue::Len(_) | Rvalue::Discriminant(_) => {}
        }
        Ok(())
    }

    fn instantiate_statement(&mut self, kind: &mut StatementKind) -> Result<(), InstantiateError<E::Error>> {
        if let StatementKind::Assign(_, rvalue) = kind {
            self.instantiate_rvalue(rvalue)?;
        }
        Ok(())
    }

    fn instantiate_terminator(&mut self, kind: &mut TerminatorKind) -> Result<(), InstantiateError<E::Error>> {
        match kind {
            TerminatorKind::SwitchInt { discr, .. } => self.instantiate_operand(discr)?,
            TerminatorKind::Call { callee, args, .. } => {
                match callee {
                    Callee::Fn(instance) => {
                        let resolved = self.resolve_instance(instance.clone())?;
                        *instance = resolved;
                    }
                    Callee::Indirect(operand) => self.instantiate_operand(operand)?,
                    Callee::Intrinsic(_) => {}
                }
                for arg in args {
                    self.instantiate_operand(arg)?;
                }
            }
            TerminatorKind::Assert { cond, .. } => self.instantiate_operand(cond)?,
            TerminatorKind::Goto(_)
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::Drop { .. }
            | TerminatorKind::Trap(_) => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::{
        sema::{
            interpreter::{BodySource, Interpreter, Limits, Value},
            mir::{BodyBuilder, Constant, Local, LocalDecl, Place, validate},
            ty::IntTy,
        },
        syntax::span::Span,
    };

    use super::*;

    const OWNER: usize = 0;
    const TRAIT_METHOD: usize = 10;
    const IMPL_METHOD: usize = 11;
    const HASH: usize = 12;

    fn def(index: usize) -> DefId {
        DefId::from_usize(index)
    }

    fn param(index: u32) -> ParamRef {
        ParamRef { owner: def(OWNER), index }
    }

    fn instance_of(args: Vec<GenericArg>) -> Instance {
        Instance { def: def(OWNER), args }
    }

    #[derive(Debug, Error)]
    #[error("{0}")]
    struct MockError(&'static str);

    #[derive(Default)]
    struct MockEnv {
        hash_impls: Vec<TyId>,
        methods: HashMap<Instance, Instance>,
        thunks: HashMap<u32, ConstVal>,
    }

    impl Env for MockEnv {
        type Error = MockError;

        fn satisfies(&mut self, _: &mut TyCtxt, ty: TyId, _: TyId) -> Result<bool, MockError> {
            Ok(self.hash_impls.contains(&ty))
        }

        fn resolve_method(&mut self, _: &mut TyCtxt, instance: &Instance) -> Result<Option<Instance>, MockError> {
            if instance.def != def(TRAIT_METHOD) {
                return Ok(None);
            }
            match self.methods.get(instance) {
                Some(resolved) => Ok(Some(resolved.clone())),
                None => Err(MockError("no impl for this type")),
            }
        }

        fn eval_thunk(&mut self, _: &mut TyCtxt, _: &Instance, index: u32) -> Result<ConstVal, MockError> {
            self.thunks.get(&index).cloned().ok_or(MockError("unknown thunk"))
        }

        fn eval_type_fn(&mut self, _: &mut TyCtxt, _: DefId, _: &[GenericArg]) -> Result<TyId, MockError> {
            Err(MockError("no type functions in this test"))
        }
    }

    struct Single(Rc<mir::Body>);

    impl BodySource for Single {
        fn body(&mut self, _: &Instance) -> Option<Rc<mir::Body>> {
            Some(Rc::clone(&self.0))
        }
    }

    fn decl(ty: TyId) -> LocalDecl {
        LocalDecl {
            ty,
            mutable: true,
            name: None,
            span: Span::default(),
        }
    }

    fn constant(ty: TyId, value: ConstVal) -> Operand {
        Operand::Const(Constant { ty, value })
    }

    fn run(tcx: &TyCtxt, body: mir::Body, args: Vec<Value>) -> Value {
        if let Err(error) = validate(&body) {
            panic!("invalid MIR: {error}\n{body}");
        }
        let mut source = Single(Rc::new(body));
        match Interpreter::new(tcx, &mut source, Limits::default()).eval(instance_of(Vec::new()), args) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        }
    }

    fn concrete<E: std::error::Error + 'static>(result: Result<mir::Body, InstantiateError<E>>) -> mir::Body {
        match result {
            Ok(body) => body,
            Err(error) => panic!("{error}"),
        }
    }

    fn int(value: i128) -> Value {
        Value::Int { value, ty: IntTy::I64 }
    }

    /// `fn id<T>(x: T) -> T { x }` as lowering produces it, including the
    /// conservative drop of the moved-from parameter.
    fn identity(tcx: &mut TyCtxt) -> mir::Body {
        let t = tcx.param(param(0));
        let mut builder = BodyBuilder::new(decl(t), vec![decl(t)], Span::default());
        let arg = Place::local(Local::from_usize(1));
        let after = builder.block();
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Use(Operand::Move(arg.clone())),
            Span::default(),
        );
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::Drop { place: arg, target: after },
            Span::default(),
        );
        builder.terminate(after, TerminatorKind::Return, Span::default());
        builder.finish()
    }

    #[test]
    fn identity_substitutes_and_drops_no_op_drop() {
        let mut tcx = TyCtxt::new();
        let generic = identity(&mut tcx);
        let int_ty = tcx.common.i64;
        let args = vec![GenericArg::Ty(int_ty)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(
            &mut tcx,
            &mut MockEnv::default(),
            &generic,
            &instance_of(args),
            &subst,
        ));
        assert!(body.locals.iter().all(|decl| decl.ty == int_ty));
        assert!(!body.to_string().contains("drop"));
        assert_eq!(run(&tcx, body, vec![int(5)]), int(5));
    }

    #[test]
    fn missing_argument_is_not_concrete() {
        let mut tcx = TyCtxt::new();
        let generic = identity(&mut tcx);
        let result = instantiate(
            &mut tcx,
            &mut MockEnv::default(),
            &generic,
            &instance_of(Vec::new()),
            &Subst::new(),
        );
        assert!(matches!(result, Err(InstantiateError::NotConcrete)));
    }

    /// `fn pick<T>() -> int { comptime if (T == int) { 1 } else { 2 } }`
    fn pick(tcx: &mut TyCtxt) -> mir::Body {
        let t = tcx.param(param(0));
        let int_ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;
        let mut builder = BodyBuilder::new(decl(int_ty), Vec::new(), Span::default());
        let then_block = builder.block();
        let else_block = builder.block();
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::SwitchInt {
                discr: constant(
                    bool_ty,
                    ConstVal::Deferred(Deferred::Predicate(Predicate::TypeEq(t, int_ty))),
                ),
                targets: vec![(0, else_block)],
                otherwise: then_block,
            },
            Span::default(),
        );
        for (block, value) in [(then_block, 1), (else_block, 2)] {
            builder.assign(
                block,
                Place::local(Local::RETURN),
                Rvalue::Use(constant(int_ty, ConstVal::Int(value))),
                Span::default(),
            );
            builder.terminate(block, TerminatorKind::Return, Span::default());
        }
        builder.finish()
    }

    #[test]
    fn comptime_branch_folds_and_dead_block_is_blanked() {
        let mut tcx = TyCtxt::new();
        let generic = pick(&mut tcx);
        let int_ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;

        let args = vec![GenericArg::Ty(int_ty)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(
            &mut tcx,
            &mut MockEnv::default(),
            &generic,
            &instance_of(args),
            &subst,
        ));
        let dead = body.block(BlockId::from_usize(2));
        assert!(dead.stmts.is_empty());
        assert_eq!(
            dead.terminator.as_ref().map(|t| &t.kind),
            Some(&TerminatorKind::Unreachable)
        );
        assert_eq!(run(&tcx, body, Vec::new()), int(1));

        let args = vec![GenericArg::Ty(bool_ty)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(
            &mut tcx,
            &mut MockEnv::default(),
            &generic,
            &instance_of(args),
            &subst,
        ));
        assert_eq!(run(&tcx, body, Vec::new()), int(2));
    }

    /// `fn h<T>(x: T) -> int { comptime if (T is Hash) { x.hash() } else { 0 } }`
    fn hash_or_zero(tcx: &mut TyCtxt) -> mir::Body {
        let t = tcx.param(param(0));
        let int_ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;
        let hash = tcx.type_bound(vec![Bound { trait_def: def(HASH), args: Vec::new() }]);
        let mut builder = BodyBuilder::new(decl(int_ty), vec![decl(t)], Span::default());
        let call_block = builder.block();
        let zero_block = builder.block();
        let done = builder.block();
        builder.terminate(
            BlockId::ENTRY,
            TerminatorKind::SwitchInt {
                discr: constant(
                    bool_ty,
                    ConstVal::Deferred(Deferred::Predicate(Predicate::Satisfies { ty: t, constraint: hash })),
                ),
                targets: vec![(0, zero_block)],
                otherwise: call_block,
            },
            Span::default(),
        );
        builder.terminate(
            call_block,
            TerminatorKind::Call {
                callee: Callee::Fn(Instance {
                    def: def(TRAIT_METHOD),
                    args: vec![GenericArg::Ty(t)],
                }),
                args: vec![Operand::Copy(Place::local(Local::from_usize(1)))],
                dest: Place::local(Local::RETURN),
                target: Some(done),
            },
            Span::default(),
        );
        builder.assign(
            zero_block,
            Place::local(Local::RETURN),
            Rvalue::Use(constant(int_ty, ConstVal::Int(0))),
            Span::default(),
        );
        builder.terminate(zero_block, TerminatorKind::Goto(done), Span::default());
        builder.terminate(done, TerminatorKind::Return, Span::default());
        builder.finish()
    }

    #[test]
    fn trait_calls_resolve_only_in_live_code() {
        let mut tcx = TyCtxt::new();
        let generic = hash_or_zero(&mut tcx);
        let int_ty = tcx.common.i64;
        let bool_ty = tcx.common.bool_;

        let mut env = MockEnv::default();
        env.hash_impls.push(int_ty);
        env.methods.insert(
            Instance {
                def: def(TRAIT_METHOD),
                args: vec![GenericArg::Ty(int_ty)],
            },
            Instance { def: def(IMPL_METHOD), args: Vec::new() },
        );

        let args = vec![GenericArg::Ty(int_ty)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(&mut tcx, &mut env, &generic, &instance_of(args), &subst));
        match body.block(BlockId::from_usize(1)).terminator.as_ref().map(|t| &t.kind) {
            Some(TerminatorKind::Call { callee: Callee::Fn(instance), .. }) => {
                assert_eq!(instance.def, def(IMPL_METHOD))
            }
            other => panic!("expected a resolved call, got {other:?}"),
        }

        let args = vec![GenericArg::Ty(bool_ty)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(&mut tcx, &mut env, &generic, &instance_of(args), &subst));
        assert_eq!(run(&tcx, body, vec![Value::Bool(true)]), int(0));
    }

    #[test]
    fn const_param_and_thunk_resolve() {
        let mut tcx = TyCtxt::new();
        let int_ty = tcx.common.i64;
        let n = tcx.make_const(ConstKind::Param(param(0)));

        let mut builder = BodyBuilder::new(decl(int_ty), Vec::new(), Span::default());
        let sum_block = builder.block();
        let from_param = builder.local(decl(int_ty));
        let from_thunk = builder.local(decl(int_ty));
        builder.assign(
            BlockId::ENTRY,
            Place::local(from_param),
            Rvalue::Use(constant(int_ty, ConstVal::Deferred(Deferred::Param(n)))),
            Span::default(),
        );
        builder.assign(
            BlockId::ENTRY,
            Place::local(from_thunk),
            Rvalue::Use(constant(
                int_ty,
                ConstVal::Deferred(Deferred::Thunk { owner: def(OWNER), index: 0 }),
            )),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Goto(sum_block), Span::default());
        builder.assign(
            sum_block,
            Place::local(Local::RETURN),
            Rvalue::Binary(
                mir::BinOp::Add,
                Operand::Copy(Place::local(from_param)),
                Operand::Copy(Place::local(from_thunk)),
            ),
            Span::default(),
        );
        builder.terminate(sum_block, TerminatorKind::Return, Span::default());
        let generic = builder.finish();

        let mut env = MockEnv::default();
        env.thunks.insert(0, ConstVal::Int(5));
        let seven = tcx.int_const(7);
        let args = vec![GenericArg::Const(seven)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(&mut tcx, &mut env, &generic, &instance_of(args), &subst));
        assert_eq!(run(&tcx, body, Vec::new()), int(12));
    }

    #[test]
    fn generic_repeat_count_substitutes() {
        let mut tcx = TyCtxt::new();
        let int_ty = tcx.common.i64;
        let u64_ty = tcx.common.u64;
        let n = tcx.make_const(ConstKind::Param(param(0)));
        let array = tcx.array(int_ty, n);

        let mut builder = BodyBuilder::new(decl(u64_ty), Vec::new(), Span::default());
        let values = builder.local(decl(array));
        builder.assign(
            BlockId::ENTRY,
            Place::local(values),
            Rvalue::Repeat(constant(int_ty, ConstVal::Int(0)), n),
            Span::default(),
        );
        builder.assign(
            BlockId::ENTRY,
            Place::local(Local::RETURN),
            Rvalue::Len(Place::local(values)),
            Span::default(),
        );
        builder.terminate(BlockId::ENTRY, TerminatorKind::Return, Span::default());
        let generic = builder.finish();

        let three = tcx.int_const(3);
        let args = vec![GenericArg::Const(three)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let body = concrete(instantiate(
            &mut tcx,
            &mut MockEnv::default(),
            &generic,
            &instance_of(args),
            &subst,
        ));
        let concrete_array = tcx.array(int_ty, three);
        assert_eq!(body.local(values).ty, concrete_array);
        assert_eq!(run(&tcx, body, Vec::new()), Value::Int { value: 3, ty: IntTy::U64 });
    }

    #[test]
    fn kind_mismatch_is_reported() {
        let mut tcx = TyCtxt::new();
        let generic = identity(&mut tcx);
        let seven = tcx.int_const(7);
        let args = vec![GenericArg::Const(seven)];
        let subst = Subst::for_owner(def(OWNER), &args);
        let result = instantiate(&mut tcx, &mut MockEnv::default(), &generic, &instance_of(args), &subst);
        assert!(matches!(result, Err(InstantiateError::KindMismatch)));
    }
}
