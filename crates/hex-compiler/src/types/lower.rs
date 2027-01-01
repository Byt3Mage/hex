//! Turns types as they are written into `TyId`s. A type is an expression, so
//! this walks one, with name resolution telling what each name is. It also
//! lowers what types hold: trait references and bounds, origins, and the
//! values of lengths and arguments.
//!
//! A type with a mistake becomes the error type, made from the proof that the
//! mistake is reported, so each is reported once.

use std::rc::Rc;

use hex_syntax::{
    ast::*,
    fx::{HashMap, HashSet},
    list::List,
    span::Span,
    stack,
    symbol::Symbol,
};

use super::{
    Site, TypeErrorKind,
    items::{self, ConstKind, Fact, Generics, Notes, ParamKind, Repr, Written},
    kinds,
    sets::{self, Known},
    subst::Subst,
    traits::{self, Env, Lookup, Wanted},
    ty::{Arg, Bounds, Field, FnMarks, GenericId, Origin, OriginPart, TraitRef, TraitRefId, TyId, TyKind, ValueId},
    value::{Call, Op, Place, Value},
    values::{self, Kind},
};
use crate::{
    bodies::{
        self,
        tree::{FnRef, Names, Stands},
    },
    db::{Db, ParsedFile},
    diagnostics::{Diagnostic, DiagnosticKind, Reported},
    resolve::{Builtin, DefId, DefKind, LocalId, OriginRes, Res, Resolution, Vis},
    source::FileId,
};

/// What an origin that is left out means where the type is (spec 10.8.5).
#[derive(Clone, Copy, Debug)]
pub enum Unwritten {
    /// It must be written.
    Error,
    /// `'static` for a trait object, and otherwise it must be written.
    Field,
    /// The borrow checker finds it, in a body.
    Erased,
    Static,
    /// One of its own, in the type of `param`.
    Fresh {
        param: u32,
        next: u32,
    },
    /// The origins of the one parameter that has any.
    Result,
}

/// The signature of the function, or of a function type, around the type.
struct Binder {
    /// `None` for the function itself.
    ty: Option<ExprId>,
    slots: Vec<Slot>,
}

/// A run-time parameter of a signature.
#[derive(Clone, Copy)]
struct Slot {
    /// Its pattern, for a function's.
    pat: Option<PatId>,
    ty: Option<ExprId>,
    state: SlotState,
}

/// An origin may name a parameter after it, whose type is then lowered first.
#[derive(Clone, Copy)]
enum SlotState {
    Waiting,
    Busy,
    Done(TyId),
}

pub struct Lower<'a> {
    pub db: &'a mut Db,
    /// The declaration the type is in.
    def: DefId,
    file: FileId,
    parsed: Rc<ParsedFile>,
    res: Rc<Resolution>,
    pub unwritten: Unwritten,
    /// Innermost last.
    binders: Vec<Binder>,
    /// The `some(...)`s so far, where one may be written.
    pub opaques: Option<Vec<Bounds>>,
    pub notes: Notes,
    /// `Self` of an impl is kept as a parameter, as it is in a trait.
    keep_self: bool,
    /// The parameters whose shapes are being told.
    shaping: Vec<GenericId>,
    /// Whether a trait among the bounds lowered last has an error.
    bad_bound: bool,
    /// What the parameters stand for, in an instance.
    given: Option<Rc<Subst>>,
    /// What the names of locals stand for, in a body.
    pub names: Option<Names>,
    /// What the expressions give that a body computed for this.
    pub computed: HashMap<ExprId, Result<Arg, Reported>>,
    /// The expressions that are to be computed before this is lowered again, each with
    /// the type of its value, or `None` when it gives a type.
    pub wanted: Vec<(ExprId, Option<TyId>)>,
    /// Whether what code gives is left to be computed later: the value of a constant,
    /// which is had when something uses it.
    leaves_code: bool,
    /// An error in code that ran for this, which is reported there.
    pub failed: Option<Reported>,
}

pub fn marks(quals: FnQuals) -> FnMarks {
    FnMarks {
        is_unsafe: quals.is_unsafe,
        abi: quals.abi.map(|abi| abi.name),
    }
}

/// The operations a value in a type may have.
pub(super) fn op_of(op: BinOp) -> Option<Op> {
    Some(match op {
        BinOp::Add => Op::Add,
        BinOp::Sub => Op::Sub,
        BinOp::Mul => Op::Mul,
        BinOp::Div => Op::Div,
        BinOp::Rem => Op::Rem,
        BinOp::Shl => Op::Shl,
        BinOp::Shr => Op::Shr,
        BinOp::BitAnd => Op::BitAnd,
        BinOp::BitOr => Op::BitOr,
        BinOp::BitXor => Op::BitXor,
        _ => return None,
    })
}

impl<'a> Lower<'a> {
    pub fn new(db: &'a mut Db, def: DefId, unwritten: Unwritten) -> Lower<'a> {
        let file = db.def(def).file;
        Lower {
            parsed: db.file_ast(file),
            res: db.resolution(def),
            given: db.given(def),
            db,
            def,
            file,
            unwritten,
            binders: Vec::new(),
            opaques: None,
            notes: Notes::default(),
            keep_self: false,
            shaping: Vec::new(),
            bad_bound: false,
            names: None,
            computed: HashMap::default(),
            wanted: Vec::new(),
            leaves_code: false,
            failed: None,
        }
    }

    /// What `expr` gives, for which code runs: a value of the type `ty`, or for
    /// `None`, a type. Nothing in it may depend on a parameter. In a body, it is computed
    /// before this is lowered again, since it may name what the body knows.
    fn compute(&mut self, expr: ExprId, ty: Option<TyId>) -> Result<Arg, Reported> {
        if let Some(&known) = self.computed.get(&expr) {
            return known;
        }
        if self.names.is_none() && !self.leaves_code {
            return bodies::computed(self.db, self.def, expr, ty).map_err(|found| {
                self.notes.diagnostics.extend(found);
                // One of the syntax or of a name in it, or that its code met while it ran,
                // is kept elsewhere.
                let own = Reported::earlier(&self.notes.diagnostics);
                let own = own.or_else(|| Reported::earlier(&self.res.diagnostics));
                let own = own.or_else(|| Reported::earlier(&self.parsed.diagnostics));
                own.or_else(|| self.db.late_reported())
                    .expect("what has no value has an error")
            });
        }
        self.wanted.push((expr, ty));
        // It is dropped with all else that was found this time.
        let what = self.source(expr);
        Err(self.error(self.span(expr), TypeErrorKind::NotAValue { what }))
    }

    /// The call `expr`, with an argument for each parameter of its function. `None` when
    /// some have to be inferred, or it is of something else than a declared function.
    fn written_call(&mut self, expr: ExprId) -> Result<Option<Call>, Reported> {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let (name, inferred, args) = match ast[expr].kind {
            ExprKind::Call { callee, inferred, args } => (callee, inferred, args),
            ExprKind::Builtin { args, .. } => (expr, None, args),
            _ => return Ok(None),
        };
        let Some(&Res::Def(def)) = self.res.names.get(&name) else { return Ok(None) };
        let Some((theirs, ItemKind::Fn(decl))) = self.db.decl(def) else { return Ok(None) };
        let is_whole = ast
            .list(args)
            .iter()
            .all(|&arg| !matches!(ast[arg].kind, ExprKind::Spread(_)));
        if !is_whole || !self.db.may_be_in_type(def) {
            return Ok(None);
        }
        let at: Vec<usize> = decl.comptime_generics(&theirs.ast).map(|(at, ..)| at).collect();
        let is_origin = |param: &GenericParam| matches!(param.kind, GenericKind::Origin { .. });
        let declared = theirs.ast.list(decl.generics);
        let inferred = inferred.map_or(&[][..], |inferred| ast.list(inferred));
        if inferred.is_empty() && !declared.iter().all(is_origin) {
            return Ok(None);
        }
        let args = ast.list(args);
        let expected = decl.runtime_params(&theirs.ast).count() + at.len();
        if args.len() != expected {
            let kind = TypeErrorKind::ArgCount {
                name: self.db.name_of(def),
                expected,
                found: args.len(),
            };
            return Err(self.error(self.span(expr), kind));
        }
        let mut written = inferred.to_vec();
        written.extend(at.iter().map(|&at| args[at]));
        let own = self.args(expr, def, &written)?;
        self.written(expr, Written::Args { def, args: own });
        let mut all = self.db.types.list(own).to_vec();
        let subst = Subst::of(def, own);
        let passed = args.iter().enumerate().filter(|(index, _)| !at.contains(index));
        let params = self.db.signature(def).params.clone();
        for ((_, &arg), param) in passed.zip(params) {
            let param = subst.ty(self.db, self.env(), param);
            let param = self.db.types.erase(param);
            all.push(match self.db.types.kind(param) {
                TyKind::Type(_) => self.arg(arg, ParamKind::Type(Bounds::default()))?,
                _ => Arg::Value(self.value_of(arg, param)?),
            });
        }
        Ok(Some(Call { def, args: self.db.types.list_of(&all) }))
    }

    /// The value that the call `expr` gives, or the call while an argument is not known.
    /// `None` when it is no call that a type can hold.
    fn call_value(&mut self, expr: ExprId) -> Result<Option<(Value, TyId)>, Reported> {
        if self.leaves_code {
            return Ok(None);
        }
        match self.written_call(expr)? {
            Some(call) => self.run(call, expr).map(Some),
            None => Ok(None),
        }
    }

    /// What `call`, which `expr` writes, gives.
    fn run(&mut self, call: Call, expr: ExprId) -> Result<(Value, TyId), Reported> {
        let args = self.db.types.list(call.args).to_vec();
        let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
        let call = Call { args: self.db.types.list_of(&args), ..call };
        let ty = self.db.result_of_call(call);
        if !self.db.types.are_known(call.args) {
            return Ok((Value::call(call), ty));
        }
        let at = Site { env: self.env(), span: Some(self.span(expr)) };
        match self.db.called_value(at, call) {
            Some(value) => Ok((value, ty)),
            None => {
                self.failed = self.db.late_reported();
                Err(self.failed.expect("what has no value has an error"))
            }
        }
    }

    /// The value of `whole`, which is `base::name`, a constant of a type. `None` for anything else.
    fn constant_of(&mut self, whole: ExprId, base: ExprId, name: Ident) -> Result<Option<(Value, TyId)>, Reported> {
        let parsed = self.parsed.clone();
        // `(S as Trait(args))::name` reads it from that trait alone.
        let mut from = None;
        let mut base = base;
        if let ExprKind::Paren(inner) = parsed.ast[base].kind
            && let ExprKind::Cast { expr, ty } = parsed.ast[inner].kind
            && self.is_path_type(expr)
        {
            base = expr;
            from = self.trait_ref(ty);
            if from.is_none() {
                return Err(self.earlier(base));
            }
        }
        if !self.is_path_type(base) {
            return Ok(None);
        }
        let of = self.ty(base);
        if let Some(reported) = self.db.types.error_in(of) {
            return Err(reported);
        }
        let found = match self.bound_of(base, name.name, Wanted::Value).filter(|_| from.is_none()) {
            Some(found) => found,
            None => traits::assoc_named(self.db, self.env(), of, from, name.name, Wanted::Value),
        };
        let call = match found {
            Lookup::Trait { args, item } => {
                let mut all = vec![Arg::Ty(of)];
                all.extend_from_slice(self.db.types.list(args));
                if let Some(parent) = self.db.def(item).parent {
                    let by = self.db.types.intern_trait_ref(TraitRef::new(parent, args));
                    self.notes.written.push((name.span, Written::Implements { of, by }));
                }
                let of = self.db.types.erase(of);
                let call = Call { def: item, args: self.db.types.list_of(&all) };
                if let Some(value) = traits::known_value(self.db, self.env(), of, args, item) {
                    let ty = self.db.result_of_call(call);
                    return Ok(Some((self.db.types.value(value).clone(), ty)));
                }
                call
            }
            Lookup::Constant { args, item } if self.is_visible(self.db.def(item).vis, name.span) => {
                Call { def: item, args }
            }
            _ => return Ok(None),
        };
        self.run(call, whole).map(Some)
    }

    fn computed_ty(&mut self, expr: ExprId) -> TyId {
        match self.compute(expr, None) {
            // In a body, the borrow check finds what is missing.
            Ok(Arg::Ty(ty)) if let Unwritten::Erased = self.unwritten => ty,
            Ok(Arg::Ty(ty)) => match self.db.types.settled(ty) {
                Some(ty) => ty,
                None => {
                    let ty = self.db.show(ty);
                    self.fail(expr, TypeErrorKind::NoOriginComputed { ty })
                }
            },
            Ok(_) => self.not_a_type(expr),
            Err(reported) => self.db.types.error(reported),
        }
    }

    /// The type of the value that `local` stands for, when that was computed at
    /// compile time.
    fn value_of_local(&mut self, local: LocalId) -> Option<(FnRef, TyId)> {
        let Some(&Stands::Value(of)) = self.names.as_ref()?.get(&local) else { return None };
        match self.db.const_item(of.def).kind {
            ConstKind::Value { ty, .. } => Some((of, ty)),
            _ => None,
        }
    }

    fn env(&self) -> Env {
        Some(self.db.env_of(self.def))
    }

    fn error(&mut self, span: Span, kind: TypeErrorKind) -> Reported {
        Reported::report(&mut self.notes.diagnostics, Diagnostic::ty(self.file, span, kind))
    }

    fn span(&self, expr: ExprId) -> Span {
        self.parsed.ast[expr].span
    }

    /// The source text of `expr`.
    fn source(&self, expr: ExprId) -> String {
        self.db.source_text(self.file, self.span(expr))
    }

    /// Reports `kind` at `expr`, and gives the error type.
    fn fail(&mut self, expr: ExprId, kind: TypeErrorKind) -> TyId {
        let reported = self.error(self.span(expr), kind);
        self.db.types.error(reported)
    }

    /// The error type for something parsing or name resolution reported.
    fn failed_earlier(&mut self, expr: ExprId) -> TyId {
        let reported = Reported::earlier(&self.res.diagnostics).or_else(|| Reported::earlier(&self.parsed.diagnostics));
        match reported {
            Some(reported) => self.db.types.error(reported),
            None => self.not_a_type(expr),
        }
    }

    /// Whether `expr` calls something that name resolution did not find.
    fn is_unresolved(&self, expr: ExprId) -> bool {
        let ast = &self.parsed.ast;
        match ast[expr].kind {
            ExprKind::Builtin { .. } => !self.res.names.contains_key(&expr),
            ExprKind::Call { callee, .. } => {
                matches!(ast[callee].kind, ExprKind::Name(_)) && !self.res.names.contains_key(&callee)
            }
            _ => false,
        }
    }

    fn not_a_type(&mut self, expr: ExprId) -> TyId {
        let what = self.source(expr);
        self.fail(expr, TypeErrorKind::NotAType { what })
    }

    fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    /// Keeps a type to be checked against its declaration.
    fn written(&mut self, expr: ExprId, what: Written) {
        self.notes.written.push((self.span(expr), what));
    }

    // ---------------------------------------------------------------------
    // Signatures

    /// Puts the run-time parameters of `decl` around what is lowered next.
    pub fn enter_signature(&mut self, decl: &FnDecl) {
        let ast = &self.parsed.ast;
        let slots = decl.runtime_params(ast).map(|param| Slot {
            pat: Some(param.pat),
            ty: param.ty,
            state: SlotState::Waiting,
        });
        let slots = slots.collect();
        self.binders.push(Binder { ty: None, slots });
    }

    pub fn signature_params(&mut self) -> Vec<TyId> {
        let last = self.binders.len() - 1;
        (0..self.binders[last].slots.len())
            .map(|index| self.slot(last, index))
            .collect()
    }

    /// The type of a parameter of the signature `binder`, as seen in it.
    fn slot(&mut self, binder: usize, index: usize) -> TyId {
        let Slot { ty, state, .. } = self.binders[binder].slots[index];
        match (state, ty) {
            (SlotState::Done(ty), _) => ty,
            (SlotState::Busy, Some(expr)) => {
                let ty = self.fail(expr, TypeErrorKind::OriginCycle);
                self.binders[binder].slots[index].state = SlotState::Done(ty);
                ty
            }
            (_, None) => {
                // The parser reports a parameter without a type.
                let reported = Reported::earlier(&self.parsed.diagnostics);
                let ty = match reported {
                    Some(reported) => self.db.types.error(reported),
                    None => self.intern(TyKind::Void),
                };
                self.binders[binder].slots[index].state = SlotState::Done(ty);
                ty
            }
            (SlotState::Waiting, Some(expr)) => {
                self.binders[binder].slots[index].state = SlotState::Busy;
                let inner = self.binders.split_off(binder + 1);
                let fresh = Unwritten::Fresh { param: index as u32, next: 0 };
                let unwritten = std::mem::replace(&mut self.unwritten, fresh);
                let opaques = self.opaques.take();
                let ty = self.value_ty(expr);
                self.opaques = opaques;
                self.unwritten = unwritten;
                self.binders.extend(inner);
                match self.binders[binder].slots[index].state {
                    // It was found to depend on itself.
                    SlotState::Done(ty) => ty,
                    _ => {
                        self.binders[binder].slots[index].state = SlotState::Done(ty);
                        ty
                    }
                }
            }
        }
    }

    /// The result type of a function; `void` when it is not written.
    pub fn result(&mut self, ret: Option<ExprId>) -> TyId {
        match ret {
            Some(ret) => self.value_ty(ret),
            None => self.intern(TyKind::Void),
        }
    }

    /// The parameter types and the result type of the function type `expr`.
    fn fn_type(&mut self, expr: ExprId, params: List<FnTypeParam>, ret: Option<ExprId>) -> (List<TyId>, TyId) {
        let parsed = self.parsed.clone();
        let slots = parsed.ast.list(params).iter().map(|param| Slot {
            pat: None,
            ty: Some(param.ty),
            state: SlotState::Waiting,
        });
        self.binders.push(Binder { ty: Some(expr), slots: slots.collect() });
        let params = self.signature_params();
        let params = self.db.types.list_of(&params);
        let unwritten = std::mem::replace(&mut self.unwritten, Unwritten::Result);
        let opaques = self.opaques.take();
        let ret = self.result(ret);
        self.opaques = opaques;
        self.unwritten = unwritten;
        self.binders.pop();
        (params, ret)
    }

    // ---------------------------------------------------------------------
    // Origins

    /// The origin left out at `span`, of a trait object when `is_object`.
    fn unwritten_origin(&mut self, span: Span, is_object: bool) -> Origin {
        match &mut self.unwritten {
            Unwritten::Static => self.db.types.statics,
            Unwritten::Field if is_object => self.db.types.statics,
            Unwritten::Erased => self.db.types.erased,
            Unwritten::Fresh { param, next } => {
                let part = OriginPart::Fresh { depth: 0, param: *param, index: *next };
                *next += 1;
                self.db.types.list_of(&[part])
            }
            Unwritten::Error | Unwritten::Field => {
                self.error(span, TypeErrorKind::OriginNeeded);
                self.db.types.erased
            }
            Unwritten::Result => match self.elided() {
                Ok(origin) => origin,
                Err(carriers) => {
                    self.error(span, TypeErrorKind::OriginNotElided { carriers });
                    self.db.types.erased
                }
            },
        }
    }

    /// The type of a parameter of the innermost signature, for the origins it
    /// carries. What `Self` holds in an impl is part of `Self`, as it is in a
    /// trait, so an impl's method elides what the trait's does.
    fn carrier(&mut self, index: usize) -> TyId {
        let last = self.binders.len() - 1;
        let in_impl = self
            .db
            .impl_or_trait(self.def)
            .is_some_and(|parent| self.db.def(parent).kind == DefKind::Impl);
        let ty = self.slot(last, index);
        let holds_self = in_impl && !self.keep_self;
        let Some(expr) = self.binders[last].slots[index].ty.filter(|_| holds_self) else { return ty };
        let notes = self.notes.clone();
        let fresh = Unwritten::Fresh { param: index as u32, next: 0 };
        let unwritten = std::mem::replace(&mut self.unwritten, fresh);
        let opaques = self.opaques.take();
        let kept = std::mem::replace(&mut self.keep_self, true);
        let ty = self.ty(expr);
        self.keep_self = kept;
        self.opaques = opaques;
        self.unwritten = unwritten;
        self.notes = notes;
        ty
    }

    /// The origins of the one parameter that carries any, for the result of
    /// the innermost signature, and `'static` when none does. Gives how many
    /// do when they are several.
    fn elided(&mut self) -> Result<Origin, usize> {
        let mut carried = Vec::new();
        let mut carriers = 0;
        let count = self.binders.last().map_or(0, |binder| binder.slots.len());
        for index in 0..count {
            let ty = self.carrier(index);
            let before = carried.len();
            origins_in(&self.db.types, ty, &mut carried);
            carriers += usize::from(carried.len() > before);
        }
        match carriers {
            0 => Ok(self.db.types.statics),
            1 => Ok(self.db.types.origin(carried)),
            _ => Err(carriers),
        }
    }

    /// What an origin names (spec 10.8.2). It is erased when something is wrong
    /// with it, which is reported.
    pub fn origin(&mut self, origin: hex_syntax::ast::Origin) -> Origin {
        self.named_origin(origin).unwrap_or(self.db.types.erased)
    }

    fn named_origin(&mut self, origin: hex_syntax::ast::Origin) -> Option<Origin> {
        let hex_syntax::ast::Origin { name, path, span } = origin;
        let found = *self.res.origins.get(&name.span.start)?;
        let (binder, index) = match found {
            OriginRes::Static | OriginRes::Generic { .. } => {
                if !path.is_empty() {
                    let name = self.db.text(name.name).to_string();
                    self.error(span, TypeErrorKind::OriginPath { name });
                    return None;
                }
                return Some(match found {
                    OriginRes::Generic { owner, index } => {
                        let part = OriginPart::Generic(GenericId { owner, index });
                        self.db.types.list_of(&[part])
                    }
                    _ => self.db.types.statics,
                });
            }
            OriginRes::Param(local) => {
                let pat = self.res.locals[local.index()].pat;
                let slots = &self.binders.first()?.slots;
                (0, slots.iter().position(|slot| slot.pat == Some(pat))?)
            }
            OriginRes::FnTypeParam { ty, index } => {
                let binder = self.binders.iter().position(|binder| binder.ty == Some(ty))?;
                (binder, index as usize)
            }
        };
        let ty = self.slot(binder, index);
        if self.db.types.has_error(Arg::Ty(ty)) {
            return None;
        }
        let depth = (self.binders.len() - 1 - binder) as u32;
        let is_ref = match self.db.types.kind(ty) {
            TyKind::Ref { origin, to, .. } => Some((origin, to)),
            _ => None,
        };
        if !path.is_empty() {
            let Some((_, to)) = is_ref else {
                let name = self.db.text(name.name).trim_start_matches('\'').to_string();
                self.error(span, TypeErrorKind::NotAReference { name });
                return None;
            };
            let path = self.field_path(to, path)?;
            let part = OriginPart::Place { depth, param: index as u32, path };
            return Some(self.db.types.list_of(&[part]));
        }
        let origin = match is_ref {
            Some((origin, _)) => origin,
            None => {
                let mut parts = Vec::new();
                origins_in(&self.db.types, ty, &mut parts);
                self.db.types.origin(parts)
            }
        };
        if origin.is_empty() {
            let name = self.source_of(span);
            self.error(span, TypeErrorKind::NoOriginIn { name });
            return None;
        }
        Some(self.db.types.shift_origin(origin, depth))
    }

    fn source_of(&self, span: Span) -> String {
        self.db.source_text(self.file, span)
    }

    /// The only fields that each run-time parameter of `decl` is used for (spec
    /// 10.12).
    pub fn used_fields(&mut self, decl: &FnDecl, params: &[TyId]) -> Vec<List<List<Field>>> {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let is_method = self
            .db
            .impl_or_trait(self.def)
            .is_some_and(|parent| match self.db.def(parent).kind {
                DefKind::Trait => true,
                _ => self.db.impl_header(parent).trait_ref.is_some(),
            });
        let mut out = Vec::with_capacity(params.len());
        for (param, &ty) in decl.runtime_params(ast).zip(params) {
            let mut paths = Vec::new();
            if !param.fields.is_empty() && !self.db.types.has_error(Arg::Ty(ty)) {
                let of = match self.db.types.kind(ty) {
                    TyKind::Ref { to, .. } => Some(to),
                    _ => None,
                };
                let of = of.filter(|&of| {
                    matches!(self.db.types.kind(of), TyKind::Named { def, .. } if self.db.def(def).kind == DefKind::Struct)
                });
                match of {
                    _ if is_method => {
                        self.error(param.span, TypeErrorKind::FieldListInTrait);
                    }
                    Some(of) => {
                        for path in ast.list(param.fields) {
                            paths.extend(self.field_path(of, path.names));
                        }
                    }
                    None => {
                        let ty = self.db.show(ty);
                        self.error(param.span, TypeErrorKind::FieldListOf { ty });
                    }
                }
            }
            out.push(self.db.types.list_of(&paths));
        }
        out
    }

    /// The names of a path of fields of a struct of the type `ty`, each of
    /// which must be visible wherever the declaration is (spec 10.8.4).
    fn field_path(&mut self, ty: TyId, path: List<FieldName>) -> Option<List<Field>> {
        let parsed = self.parsed.clone();
        let mut names = Vec::new();
        let mut ty = ty;
        for field in parsed.ast.list(path) {
            let (name, span) = match *field {
                FieldName::Named(name) => (Field::Named(name.name), name.span),
                FieldName::Index { index, span } => (Field::Index(index), span),
            };
            // What a reference points at is no part of the struct it is in.
            let is_struct = match self.db.types.kind(ty) {
                TyKind::Named { def, .. } => self.db.def(def).kind == DefKind::Struct,
                kind => matches!(kind, TyKind::Record { union: false, .. }),
            };
            let found = is_struct.then(|| traits::field(self.db, self.env(), ty, name));
            let Some((next, vis)) = found.flatten() else {
                if !self.db.types.has_error(Arg::Ty(ty)) {
                    let (name, ty) = (self.db.show_field(name), self.db.show(ty));
                    self.error(span, TypeErrorKind::NoField { name, ty });
                }
                return None;
            };
            let own = self.db.def(self.def).vis;
            let shown = match (vis, own) {
                (Vis::Pub, _) => true,
                (Vis::In(_), Vis::Pub) => false,
                (Vis::In(field), Vis::In(own)) => self.db.is_within(own, field),
            };
            if !shown {
                let name = self.db.show_field(name);
                self.error(span, TypeErrorKind::HiddenField { name });
                return None;
            }
            names.push(name);
            ty = next;
        }
        Some(self.db.types.list_of(&names))
    }

    // ---------------------------------------------------------------------
    // Types

    /// A type whose values are held here, so it must have a size (spec
    /// 5.2.15).
    pub fn value_ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.ty(expr);
        if kinds::is_unsized(self.db, ty) {
            let ty = self.db.show(ty);
            return self.fail(expr, TypeErrorKind::Unsized { ty });
        }
        ty
    }

    pub fn ty(&mut self, expr: ExprId) -> TyId {
        stack::deep(|| self.ty_kind(expr))
    }

    fn ty_kind(&mut self, expr: ExprId) -> TyId {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let kind = match ast[expr].kind {
            ExprKind::Paren(inner) => return self.ty(inner),
            ExprKind::Name(_) | ExprKind::SelfType | ExprKind::Path { .. } => return self.named(expr, expr, None),
            ExprKind::Call { callee, inferred: None, .. } if matches!(ast[callee].kind, ExprKind::Builtin { .. }) => {
                return self.computed_ty(expr);
            }
            ExprKind::Call { callee, inferred: None, args } => return self.named(expr, callee, Some(ast.list(args))),
            ExprKind::Call { .. } | ExprKind::Builtin { .. } if self.calls_type(expr) => return self.call_ty(expr),
            ExprKind::Ref { mutable, origin, operand } => {
                let origin = match origin {
                    Some(origin) => self.origin(origin),
                    None => self.unwritten_origin(ast[expr].span, false),
                };
                TyKind::Ref { mutable, origin, to: self.ty(operand) }
            }
            ExprKind::Unary { op: UnOp::Deref, operand } => TyKind::Raw { mutable: false, to: self.ty(operand) },
            ExprKind::Unary { op: UnOp::RawMut, operand } => TyKind::Raw { mutable: true, to: self.ty(operand) },
            ExprKind::Unary { op: UnOp::RawOwn, operand } => {
                let to = self.ty(operand);
                if kinds::is_foreign(self.db, to) {
                    let ty = self.db.show(to);
                    return self.fail(expr, TypeErrorKind::OwnedForeign { ty });
                }
                TyKind::Own(to)
            }
            ExprKind::Unary { op: UnOp::Optional, operand } => return self.core_ty(expr, "Option", &[operand]),
            ExprKind::Result { ok, error } => return self.core_ty(expr, "Result", &[ok, error]),
            ExprKind::Array(elems) if elems.len() == 1 => TyKind::Slice(self.value_ty(ast.list(elems)[0])),
            ExprKind::ArrayType { elem, len } => {
                let elem = self.value_ty(elem);
                let usize_ty = self.intern(TyKind::Size { signed: false });
                match self.value_of(len, usize_ty) {
                    Ok(len) => TyKind::Array(elem, len),
                    Err(reported) => return self.db.types.error(reported),
                }
            }
            ExprKind::Is { lhs, set } if self.is_pattern(expr) => return self.pattern_ty(expr, lhs, ast.list(set)),
            // The parser takes a `mut fn` or `move fn` only as a bound.
            ExprKind::FnType { call: CallBy::Shared, quals, params, ret } => {
                let (params, ret) = self.fn_type(expr, params, ret);
                let mut marks = marks(quals);
                // Calling any value of a type with a calling convention is
                // `unsafe`, so that is not said twice (spec 10.10.3).
                marks.is_unsafe &= marks.abi.is_none();
                if let Some(abi) = quals.abi {
                    if let Some(kind) = self.db.unknown_abi(abi.name) {
                        self.error(abi.span, kind);
                    }
                    self.written(expr, Written::Foreign { params, ret });
                }
                TyKind::Fn { marks, params, ret }
            }
            ExprKind::StructType { fields } | ExprKind::UnionType { fields } => {
                let tys = self.field_tys(fields);
                TyKind::Record {
                    union: matches!(ast[expr].kind, ExprKind::UnionType { .. }),
                    fields: self.db.types.list_of(&tys),
                }
            }
            ExprKind::TypeType { .. } => match self.constraint(expr) {
                Some(bounds) => TyKind::Type(bounds),
                None => return self.failed_here(),
            },
            ExprKind::Macro { .. } | ExprKind::Error => return self.failed_earlier(expr),
            _ if self.is_unresolved(expr) => return self.failed_earlier(expr),
            ExprKind::Unary { op: UnOp::Comptime, operand } if bodies::branch_of(ast, operand).is_some() => {
                return self.chosen_ty(expr, operand);
            }
            ExprKind::Builtin { .. }
            | ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::Catch { .. }
            | ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Unary { op: UnOp::Comptime, .. } => return self.computed_ty(expr),
            _ => return self.not_a_type(expr),
        };
        self.intern(kind)
    }

    /// Whether the `is` at `expr` gives a pattern type. It asks whether a type meets a
    /// constraint when a type is all that comes after it.
    pub fn is_pattern(&mut self, expr: ExprId) -> bool {
        let parsed = self.parsed.clone();
        let ExprKind::Is { set, .. } = parsed.ast[expr].kind else { return false };
        match *parsed.ast.list(set) {
            [SetPart::One(part)] => self.is_written_value(part),
            _ => true,
        }
    }

    /// Whether `expr` can only be a value of an integer type or a `char`.
    fn is_written_value(&mut self, expr: ExprId) -> bool {
        let parsed = self.parsed.clone();
        match parsed.ast[expr].kind {
            ExprKind::Paren(inner) => self.is_written_value(inner),
            ExprKind::Lit(_) | ExprKind::Suffixed { .. } | ExprKind::Binary { .. } => true,
            ExprKind::Unary { op: UnOp::Neg | UnOp::BitNot, .. } => true,
            ExprKind::Name(_) | ExprKind::Path { .. } => match self.res.names.get(&expr) {
                Some(&Res::Def(def)) => (self.db.def(def).kind == DefKind::Const) && !self.names_type(expr),
                Some(Res::Generic { .. } | Res::Local(_)) => !self.names_type(expr),
                Some(_) => false,
                None => matches!(parsed.ast[expr].kind, ExprKind::Path { .. }) && !self.names_type(expr),
            },
            _ => false,
        }
    }

    /// `base is set` (spec 5.10).
    fn pattern_ty(&mut self, expr: ExprId, base: ExprId, set: &[SetPart]) -> TyId {
        let base_ty = self.ty(base);
        if let TyKind::Error(_) = self.db.types.kind(base_ty) {
            return base_ty;
        }
        let Some((least, past)) = sets::limits(self.db, base_ty) else {
            let ty = self.db.show(base_ty);
            return self.fail(base, TypeErrorKind::PatternBase { ty });
        };
        let mut ranges = Vec::with_capacity(set.len());
        for &part in set {
            match self.set_range(part, base_ty, (least, past)) {
                Ok(range) => ranges.push(range),
                Err(reported) => return self.db.types.error(reported),
            }
        }
        let kind = self.db.types.pattern(base_ty, &ranges);
        let ty = self.intern(kind);
        match values::misplaced(self.db, ty) {
            Some(kind) => self.fail(expr, kind),
            None => ty,
        }
    }

    /// The range that `part` stands for, among the values of `base`: from the first of
    /// `limits` up to the second.
    fn set_range(&mut self, part: SetPart, base: TyId, limits: Known) -> Result<sets::Range, Reported> {
        let (start, end, inclusive) = match part {
            SetPart::One(value) => (Some(value), Some(value), true),
            SetPart::Range { start, end, inclusive } => (start, end, inclusive),
        };
        let mut limit = |value: i128| self.db.types.intern_value(Value::constant(value));
        let (least, past) = (limit(limits.0), limit(limits.1));
        let from = match start {
            Some(start) => self.value_of(start, base)?,
            None => least,
        };
        let to = match end {
            Some(end) => {
                let last = self.value_of(end, base)?;
                match inclusive {
                    true => {
                        let last = self.db.types.value(last).clone();
                        let at = Place(self.file, self.span(end));
                        let past = self.op(Op::Add, &last, &Value::constant(1), at)?;
                        self.db.types.intern_value(past)
                    }
                    false => last,
                }
            }
            None => past,
        };
        let known = |id| self.db.types.value(id).as_constant();
        if let (Some(from), Some(to)) = (known(from), known(to))
            && (from >= to)
        {
            let spans = part.exprs().map(|expr| self.span(expr));
            let span = spans.reduce(|a, b| a.to(b)).unwrap_or_default();
            return Err(self.error(span, TypeErrorKind::EmptySet));
        }
        Ok((from, to))
    }

    /// The type in the branch that is taken of `operand`, after the `comptime` of
    /// `expr`.
    fn chosen_ty(&mut self, expr: ExprId, operand: ExprId) -> TyId {
        if self.names.is_some() {
            return self.computed_ty(expr);
        }
        let taken = bodies::taken(self.db, self.def, operand);
        match taken {
            Ok(Some(taken)) => self.ty(taken),
            // It depends on a parameter, or on what a pattern binds.
            Ok(None) => self.computed_ty(expr),
            Err(found) => {
                self.notes.diagnostics.extend(found);
                self.failed_here()
            }
        }
    }

    /// The declared type `name` of `core`, which `expr` is short for, applied
    /// to `args`.
    fn core_ty(&mut self, expr: ExprId, name: &str, args: &[ExprId]) -> TyId {
        let mut tys = Vec::with_capacity(args.len());
        for &arg in args {
            tys.push(Arg::Ty(self.value_ty(arg)));
        }
        let Some(def) = self.db.core_def(name) else {
            let name = name.to_string();
            return self.fail(expr, TypeErrorKind::NotInCore { name });
        };
        let args = self.db.types.list_of(&tys);
        self.written(expr, Written::Args { def, args });
        self.intern(TyKind::Named { def, args })
    }

    /// The error type for a mistake reported just before in this lowering.
    fn failed_here(&mut self) -> TyId {
        let here = Reported::earlier(&self.notes.diagnostics);
        match here.or_else(|| Reported::earlier(&self.res.diagnostics)) {
            Some(reported) => self.db.types.error(reported),
            None => self.intern(TyKind::Void),
        }
    }

    /// The fields of a struct or union, whose names must differ (spec 5.3.6).
    pub fn field_tys(&mut self, fields: List<FieldDecl>) -> Vec<(Field, TyId)> {
        let parsed = self.parsed.clone();
        let mut seen: HashSet<Symbol> = HashSet::default();
        let mut out = Vec::new();
        for (index, field) in parsed.ast.list(fields).iter().enumerate() {
            let name = match field.name {
                Some(name) => {
                    if !seen.insert(name.name) {
                        let text = self.db.text(name.name).to_string();
                        self.error(name.span, TypeErrorKind::DuplicateField { name: text });
                    }
                    Field::Named(name.name)
                }
                None => Field::Index(index as u32),
            };
            out.push((name, self.result(field.ty)));
        }
        out
    }

    /// The type before the name of a packed struct, or of a union, whose tag
    /// may be negative (spec 5.3.2, 5.8.1).
    pub fn backing(&mut self, expr: ExprId, is_struct: bool) -> Option<TyId> {
        let ty = self.ty(expr);
        let kind = match (self.db.types.kind(ty), values::kind_of(self.db, ty)) {
            (TyKind::Error(_), _) => return None,
            (TyKind::Pattern { .. }, _) => TypeErrorKind::PatternBacking { ty: self.db.show(ty) },
            (TyKind::Int { signed: false, .. } | TyKind::Size { signed: false }, _) => return Some(ty),
            (_, Some(Kind::Int { .. })) if !is_struct => return Some(ty),
            _ if is_struct => TypeErrorKind::BackingNotUnsigned { ty: self.db.show(ty) },
            _ => TypeErrorKind::TagNotInteger { ty: self.db.show(ty) },
        };
        self.error(self.span(expr), kind);
        None
    }

    /// The value of the tag of each variant: the one written, or one more than
    /// the variant before it, from 0 (spec 5.3.2, 5.3.6). `backing` is the
    /// type written for the tag.
    pub fn tags(&mut self, fields: List<FieldDecl>, backing: Option<TyId>) -> Vec<i128> {
        let parsed = self.parsed.clone();
        let default = TyKind::Int { signed: false, bits: values::TAG_BITS as u8 };
        let ty = backing.unwrap_or_else(|| self.intern(default));
        let mut out: Vec<(Symbol, i128)> = Vec::new();
        // Nothing is said of a value counted on from one with an error.
        let mut sound = true;
        let mut next = 0;
        for field in parsed.ast.list(fields) {
            // The parser reports a variant without a name.
            let Some(name) = field.name else {
                out.push((self.db.interner.intern(""), next));
                next += 1;
                continue;
            };
            let mut value = next;
            if let Some(expr) = field.value {
                sound = false;
                if let Ok(id) = self.value_of(expr, ty) {
                    match self.db.types.value(id).as_constant() {
                        Some(written) => (value, sound) = (written, true),
                        None => {
                            let what = self.source(expr);
                            self.error(self.span(expr), TypeErrorKind::NotYet { what });
                        }
                    }
                }
            } else if sound && !values::fits(self.db, value, ty) {
                let ty = self.db.show(ty);
                let kind = TypeErrorKind::NotAValueOf { value: value.to_string(), ty };
                self.error(name.span, kind);
                sound = false;
            }
            let same = out
                .iter()
                .find(|&&(other, taken)| (taken == value) && (other != name.name));
            if sound && let Some(&(other, _)) = same {
                let kind = TypeErrorKind::DuplicateVariantValue {
                    name: self.db.text(name.name).to_string(),
                    other: self.db.text(other).to_string(),
                    value,
                };
                self.error(name.span, kind);
            }
            out.push((name.name, value));
            next = value + 1;
        }
        out.into_iter().map(|(_, value)| value).collect()
    }

    /// A name or path as a type, applied to `args` when there are any. `whole`
    /// is the type with its arguments.
    fn named(&mut self, whole: ExprId, name: ExprId, args: Option<&[ExprId]>) -> TyId {
        let parsed = self.parsed.clone();
        let Some(&res) = self.res.names.get(&name) else {
            return match parsed.ast[name].kind {
                ExprKind::Path { base, name: item } => self.member_ty(whole, base, item, args),
                ExprKind::Name(_) | ExprKind::SelfType => self.failed_earlier(name),
                _ => self.not_a_type(whole),
            };
        };
        let applied = args.unwrap_or_default();
        let given = self.given.clone().unwrap_or_default();
        let ty = match res {
            Res::Builtin(builtin) => return self.builtin(whole, builtin, args),
            Res::Def(def) => return self.def_ty(whole, def, args),
            Res::Local(local) => {
                let is_type = |db: &Db, ty: TyId| matches!(db.types.kind(ty), TyKind::Type(_));
                if let Some(&Stands::Failed(reported)) = self.names.as_ref().and_then(|names| names.get(&local)) {
                    return self.db.types.error(reported);
                }
                return match self.value_of_local(local) {
                    Some((_, ty)) if args.is_none() && is_type(self.db, ty) => self.computed_ty(whole),
                    // The body tells why.
                    None if args.is_none() && self.names.is_some() => self.computed_ty(whole),
                    _ => self.not_a_type(whole),
                };
            }
            Res::Generic { owner, index } => {
                let id = GenericId { owner, index };
                match self.param(id) {
                    ParamKind::Type(_) => self.intern(TyKind::Param(id)),
                    _ => return self.not_a_type(whole),
                }
            }
            Res::SelfType(owner) => match self.db.def(owner).kind {
                DefKind::Trait => self.intern(TyKind::Param(GenericId::self_of(owner))),
                DefKind::Impl if self.keep_self => self.intern(TyKind::Param(GenericId::self_of(owner))),
                DefKind::Impl => self.db.impl_header(owner).self_ty,
                _ => {
                    let args = self.db.identity_args(owner);
                    self.intern(TyKind::Named { def: owner, args })
                }
            },
        };
        match applied.is_empty() {
            true => given.ty(self.db, self.env(), ty),
            false => self.not_a_type(whole),
        }
    }

    /// What the parameter `id` is. One used before its turn, as in the bound of
    /// one before it, has only its shape.
    fn param(&mut self, id: GenericId) -> ParamKind {
        let is_own = id.owner == self.def;
        let known = match is_own && !self.db.generics.is_started(id.owner) {
            true => None,
            false => self.db.generic_param(id),
        };
        known.map_or_else(|| self.shape(id), |param| param.kind)
    }

    /// What the parameter `id` of this declaration is, without its bounds, by
    /// what is written for it.
    pub fn shape(&mut self, id: GenericId) -> ParamKind {
        let Some(written) = self.written_param(id) else {
            return ParamKind::Origin { outlives: List::EMPTY };
        };
        let Some(expr) = written else { return ParamKind::Type(Bounds::default()) };
        if matches!(self.parsed.ast[expr].kind, ExprKind::TypeType { .. }) {
            return ParamKind::Type(Bounds::default());
        }
        if self.shaping.contains(&id) {
            let name = format!("`{}`", self.source(expr));
            return ParamKind::Value(self.fail(expr, TypeErrorKind::Cycle { name }));
        }
        self.shaping.push(id);
        let kind = match self.param_kind(written) {
            ParamKind::Type(_) => ParamKind::Type(Bounds::default()),
            kind => kind,
        };
        self.shaping.pop();
        kind
    }

    /// What is written after the name of the parameter `id`. `None` for an
    /// origin.
    fn written_param(&self, id: GenericId) -> Option<Option<ExprId>> {
        let ast = &self.parsed.ast;
        let item = self.db.def(id.owner).item?;
        let params = items::declared_params(&ast[item].kind).0;
        let params = ast.list(params);
        match params.get(id.index as usize) {
            Some(param) => match param.kind {
                GenericKind::Value(ty) => Some(ty),
                GenericKind::Origin { .. } => None,
            },
            None => {
                let ItemKind::Fn(decl) = &ast[item].kind else { return None };
                let index = (id.index as usize) - params.len();
                Some(decl.comptime_generics(ast).nth(index)?.1.ty)
            }
        }
    }

    fn builtin(&mut self, whole: ExprId, builtin: Builtin, args: Option<&[ExprId]>) -> TyId {
        let kind = match builtin {
            Builtin::Any => {
                self.bad_bound = false;
                let bounds = self.bounds(whole, args.unwrap_or_default());
                // Without one of its traits it would be another type.
                if self.bad_bound {
                    return self.failed_here();
                }
                let origin = match bounds.outlives.is_empty() {
                    true => self.unwritten_origin(self.span(whole), true),
                    false => bounds.outlives,
                };
                TyKind::Any {
                    traits: self.db.sorted_traits(bounds.traits),
                    origin,
                }
            }
            Builtin::Some => {
                let Some(args) = args else { return self.not_a_type(whole) };
                if self.opaques.is_none() {
                    return self.fail(whole, TypeErrorKind::OpaqueHere);
                }
                let mut bounds = self.bounds(whole, args);
                if bounds.outlives.is_empty() {
                    bounds.outlives = self.unwritten_origin(self.span(whole), true);
                }
                let args = self.db.member_args(self.def);
                let opaques = self.opaques.get_or_insert_default();
                opaques.push(bounds);
                let index = (opaques.len() - 1) as u32;
                TyKind::Opaque { def: self.def, index, args }
            }
            Builtin::Simd => {
                let Some(&[elem, lanes]) = args else {
                    let found = args.map_or(0, <[ExprId]>::len);
                    let kind = TypeErrorKind::ArgCount { name: "simd".to_string(), expected: 2, found };
                    return self.fail(whole, kind);
                };
                let elem_ty = self.ty(elem);
                let usize_ty = self.intern(TyKind::Size { signed: false });
                let lanes = match self.value_of(lanes, usize_ty) {
                    Ok(lanes) => lanes,
                    Err(reported) => return self.db.types.error(reported),
                };
                let ty = self.intern(TyKind::Simd(elem_ty, lanes));
                self.written(elem, Written::Lane(elem_ty));
                return match values::misplaced(self.db, ty) {
                    Some(kind) => self.fail(whole, kind),
                    None => ty,
                };
            }
            _ => match plain(builtin) {
                Some(kind) if args.is_none() => kind,
                _ => return self.not_a_type(whole),
            },
        };
        self.intern(kind)
    }

    /// The declaration `def` as a type.
    fn def_ty(&mut self, whole: ExprId, def: DefId, args: Option<&[ExprId]>) -> TyId {
        let applied = args.unwrap_or_default();
        let kind = self.db.def(def).kind;
        match kind {
            DefKind::Struct | DefKind::Union | DefKind::ForeignType => {
                let args = match self.args(whole, def, applied) {
                    Ok(args) => args,
                    Err(reported) => return self.db.types.error(reported),
                };
                let ty = self.intern(TyKind::Named { def, args });
                self.written(whole, Written::Args { def, args });
                match values::misplaced(self.db, ty) {
                    Some(kind) => self.fail(whole, kind),
                    None => ty,
                }
            }
            DefKind::Const => match self.db.const_item(def).kind {
                ConstKind::Type { value, .. } => {
                    let args = match self.args(whole, def, applied) {
                        Ok(args) => args,
                        Err(reported) => return self.db.types.error(reported),
                    };
                    self.written(whole, Written::Args { def, args });
                    match value {
                        Some(ty) => Subst::of(def, args).ty(self.db, self.env(), ty),
                        None => self.not_a_type(whole),
                    }
                }
                ConstKind::Failed(reported) => self.db.types.error(reported),
                _ => self.not_a_type(whole),
            },
            DefKind::Fn if args.is_some() && self.gives_type(def) => self.call_ty(whole),
            _ => self.not_a_type(whole),
        }
    }

    /// Whether `expr` before a `::` is a type: one that is written out, or a call of a
    /// function that gives one (spec 5.5.1).
    pub fn is_path_type(&mut self, expr: ExprId) -> bool {
        self.is_type_expr(expr) || self.calls_type(expr)
    }

    /// Whether `expr` is a call of a function that gives types.
    pub fn calls_type(&mut self, expr: ExprId) -> bool {
        let callee = match self.parsed.ast[expr].kind {
            ExprKind::Paren(inner) => return self.calls_type(inner),
            ExprKind::Call { callee, .. } => callee,
            ExprKind::Builtin { .. } => expr,
            _ => return false,
        };
        match self.res.names.get(&callee) {
            Some(&Res::Def(def)) => (self.db.def(def).kind == DefKind::Fn) && self.gives_type(def),
            _ => false,
        }
    }

    /// Whether `def` is a function that gives types (spec 5.5.1).
    fn gives_type(&mut self, def: DefId) -> bool {
        let ret = self.db.signature(def).ret;
        matches!(self.db.types.kind(ret), TyKind::Type(_))
    }

    /// The type that the call `whole` gives. It is kept as written while an argument is
    /// a parameter (spec 5.5.3).
    fn call_ty(&mut self, whole: ExprId) -> TyId {
        match self.written_call(whole) {
            Ok(Some(call)) if !self.db.types.are_known(call.args) => {
                let Call { def, args } = call;
                self.intern(TyKind::Call { def, args })
            }
            Ok(Some(call)) => {
                let at = Site { env: self.env(), span: Some(self.span(whole)) };
                let ty = self.db.called_ty(at, call);
                self.failed = self.failed.or(self.db.types.error_in(ty));
                ty
            }
            Ok(None) => self.computed_ty(whole),
            Err(reported) => self.db.types.error(reported),
        }
    }

    /// The arguments `written` after `name` for the parameters of `def`, which
    /// is not a type.
    pub fn applied(&mut self, name: ExprId, def: DefId, written: &[ExprId]) -> Result<List<Arg>, Reported> {
        let args = self.args(name, def, written)?;
        self.written(name, Written::Args { def, args });
        Ok(args)
    }

    /// The arguments `written` for the parameters of `def`. Origins may be
    /// left out, all of them together (spec 7.1.1).
    fn args(&mut self, whole: ExprId, def: DefId, written: &[ExprId]) -> Result<List<Arg>, Reported> {
        let parsed = self.parsed.clone();
        let shapes = self.db.param_shapes(def);
        let is_origin = |expr: ExprId| matches!(parsed.ast[expr].kind, ExprKind::Origin(_));
        let origins = shapes
            .iter()
            .filter(|shape| matches!(shape, ParamKind::Origin { .. }))
            .count();
        let given = written.iter().filter(|&&expr| is_origin(expr)).count();
        let span = self.span(whole);
        if (given != 0) && (given != origins) {
            let name = self.db.name_of(def);
            let kind = TypeErrorKind::OriginCount { name, expected: origins, found: given };
            return Err(self.error(span, kind));
        }
        let (expected, found) = (shapes.len() - origins, written.len() - given);
        if expected != found {
            let name = self.db.name_of(def);
            return Err(self.error(span, TypeErrorKind::ArgCount { name, expected, found }));
        }
        let mut written = written.iter().copied();
        let mut args: Vec<Arg> = Vec::with_capacity(shapes.len());
        for &shape in shapes.iter() {
            let arg = match shape {
                ParamKind::Origin { .. } if given == 0 => Arg::Origin(self.unwritten_origin(span, false)),
                kind => {
                    let Some(expr) = written.next() else { break };
                    let kind = match kind {
                        // The type of a value may name the parameters before.
                        ParamKind::Value(ty) if self.db.types.has_params(Arg::Ty(ty)) => {
                            let before = self.db.types.list_of(&args);
                            ParamKind::Value(Subst::of(def, before).ty(self.db, self.env(), ty))
                        }
                        kind => kind,
                    };
                    self.arg(expr, kind)?
                }
            };
            args.push(arg);
        }
        Ok(self.db.types.list_of(&args))
    }

    fn arg(&mut self, expr: ExprId, kind: ParamKind) -> Result<Arg, Reported> {
        let parsed = self.parsed.clone();
        let written = parsed.ast[expr].kind;
        match (kind, written) {
            (ParamKind::Origin { .. }, ExprKind::Origin(origin)) => Ok(Arg::Origin(self.origin(origin))),
            (ParamKind::Origin { .. }, _) => Err(self.error(self.span(expr), TypeErrorKind::WantedOrigin)),
            (_, ExprKind::Origin(_)) => Err(self.error(self.span(expr), TypeErrorKind::UnwantedOrigin)),
            (ParamKind::Type(_), _) => {
                let ty = self.ty(expr);
                match self.db.types.error_in(ty) {
                    Some(reported) => Err(reported),
                    None => Ok(Arg::Ty(ty)),
                }
            }
            (ParamKind::Value(ty), _) => self.value_of(expr, ty).map(Arg::Value),
        }
    }

    /// Whether the path `whole` names an associated type. What else is wrong with it
    /// is left to who reads it as a type.
    pub fn has_assoc_ty(&mut self, whole: ExprId) -> bool {
        let (errors, written) = (self.notes.diagnostics.len(), self.notes.written.len());
        self.ty(whole);
        let is_missing =
            |error: &Diagnostic| matches!(error.kind, DiagnosticKind::Type(TypeErrorKind::NoAssocType { .. }));
        let found = !self.notes.diagnostics.drain(errors..).any(|error| is_missing(&error));
        self.notes.written.truncate(written);
        found
    }

    /// `base::item` as a type: an associated type (spec 6.1.2).
    fn member_ty(&mut self, whole: ExprId, base: ExprId, item: Ident, args: Option<&[ExprId]>) -> TyId {
        let parsed = self.parsed.clone();
        // `(S as Trait(args))::item` reads it from that trait alone.
        let mut from = None;
        let mut base = base;
        if let ExprKind::Paren(inner) = parsed.ast[base].kind
            && let ExprKind::Cast { expr, ty } = parsed.ast[inner].kind
        {
            base = expr;
            match self.trait_ref(ty) {
                Some(trait_ref) => from = Some(trait_ref),
                None => return self.failed_here(),
            }
        }
        let of = self.ty(base);
        if self.db.types.has_error(Arg::Ty(of)) {
            return of;
        }
        // An associated type of a `Self` that is kept carries no more than it.
        if self.keep_self && matches!(self.db.types.kind(of), TyKind::Param(param) if param.index == GenericId::SELF) {
            return of;
        }
        let found = match self.bound_of(base, item.name, Wanted::Type).filter(|_| from.is_none()) {
            Some(found) => found,
            None => traits::assoc_named(self.db, self.env(), of, from, item.name, Wanted::Type),
        };
        let (trait_args, item_def) = match found {
            Lookup::Trait { args, item } => (args, item),
            Lookup::Inherent(ty, def, own) if args.is_none() => {
                self.written(whole, Written::Args { def, args: own });
                return ty;
            }
            Lookup::Many => {
                let (ty, name) = (self.db.show(of), self.db.text(item.name).to_string());
                return self.fail(whole, TypeErrorKind::AmbiguousAssoc { ty, name });
            }
            Lookup::Busy => {
                let (ty, name) = (self.db.show(of), self.db.text(item.name).to_string());
                return self.fail(whole, TypeErrorKind::AssocInHeader { ty, name });
            }
            Lookup::Inherent(..) | Lookup::Constant { .. } | Lookup::None => {
                let (ty, name) = (self.db.show(of), self.db.text(item.name).to_string());
                return self.fail(whole, TypeErrorKind::NoAssocType { ty, name });
            }
        };
        let args = match self.args(whole, item_def, args.unwrap_or_default()) {
            Ok(args) => args,
            Err(reported) => return self.db.types.error(reported),
        };
        if let Some(parent) = self.db.def(item_def).parent {
            let by = self.db.types.intern_trait_ref(TraitRef::new(parent, trait_args));
            self.written(whole, Written::Implements { of, by });
        }
        match traits::project(self.db, self.env(), of, trait_args, item_def, args) {
            Some(ty) => ty,
            None => self.intern(TyKind::Assoc { of, trait_args, item: item_def, args }),
        }
    }

    /// In an instance, what a bound of the parameter that `base` names says of its
    /// constant `item`, so that it is that of the same trait for all
    /// arguments.
    fn bound_of(&mut self, base: ExprId, item: Symbol, wanted: Wanted) -> Option<Lookup> {
        let given = self.given.take()?;
        let of = match self.res.names.get(&base).copied() {
            Some(Res::Generic { .. } | Res::SelfType(_)) => Some(self.ty(base)),
            _ => None,
        };
        let env = Some(self.db.declared_as(self.db.env_of(self.def)).def);
        let found = of.map(|of| traits::assoc_named(self.db, env, of, None, item, wanted));
        let found = match found {
            Some(Lookup::Trait { args, item }) => {
                let args: Vec<Arg> = self.db.types.list(args).to_vec();
                let args: Vec<Arg> = args.into_iter().map(|arg| given.arg(self.db, None, arg)).collect();
                Some(Lookup::Trait { args: self.db.types.list_of(&args), item })
            }
            _ => None,
        };
        self.given = Some(given);
        found
    }

    /// Whether `expr` is a type expression, whose value is read off without
    /// running code (spec 7.6.8).
    pub fn is_type_expr(&mut self, expr: ExprId) -> bool {
        stack::deep(|| self.is_type_kind(expr))
    }

    fn is_type_kind(&mut self, expr: ExprId) -> bool {
        let parsed = self.parsed.clone();
        match parsed.ast[expr].kind {
            ExprKind::Paren(inner) => self.is_type_expr(inner),
            ExprKind::SelfType
            | ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::TypeType { .. } => true,
            ExprKind::Result { ok, .. } => self.is_type_expr(ok),
            ExprKind::Unary {
                op: UnOp::Optional | UnOp::Deref | UnOp::RawMut | UnOp::RawOwn,
                operand,
            }
            | ExprKind::Ref { operand, .. } => self.is_type_expr(operand),
            ExprKind::Array(elems) => (elems.len() == 1) && self.is_type_expr(parsed.ast.list(elems)[0]),
            ExprKind::ArrayType { .. } => true,
            ExprKind::Is { .. } => self.is_pattern(expr),
            ExprKind::Unary { op: UnOp::Comptime, operand } => {
                bodies::branch_of(&parsed.ast, operand).is_some_and(|branch| self.is_type_expr(branch))
            }
            ExprKind::Call { callee, inferred: None, .. } => self.names_type(callee),
            ExprKind::Name(_) | ExprKind::Path { .. } => self.names_type(expr),
            ExprKind::Builtin { .. } => match self.res.names.get(&expr) {
                Some(&Res::Def(def)) => self.db.name_of(def) == "typeof",
                _ => false,
            },
            _ => false,
        }
    }

    fn names_type(&mut self, name: ExprId) -> bool {
        let parsed = self.parsed.clone();
        match self.res.names.get(&name).copied() {
            Some(Res::Builtin(_) | Res::SelfType(_)) => true,
            Some(Res::Generic { owner, index }) => {
                matches!(self.param(GenericId { owner, index }), ParamKind::Type(_))
            }
            Some(Res::Def(def)) => match self.db.def(def).kind {
                DefKind::Struct | DefKind::Union | DefKind::ForeignType => true,
                DefKind::Const => {
                    let kind = self.db.const_item(def).kind;
                    matches!(kind, ConstKind::Type { .. } | ConstKind::Failed(_))
                }
                _ => false,
            },
            Some(Res::Local(local)) => {
                let found = self.value_of_local(local);
                found.is_some_and(|(_, ty)| matches!(self.db.types.kind(ty), TyKind::Type(_)))
            }
            None => match parsed.ast[name].kind {
                ExprKind::Path { base, name: item } => self.names_assoc_type(base, item.name),
                _ => false,
            },
        }
    }

    /// Whether `base::item` is an associated type rather than a value or a
    /// function.
    fn names_assoc_type(&mut self, base: ExprId, item: Symbol) -> bool {
        let parsed = self.parsed.clone();
        let mut base = base;
        if let ExprKind::Paren(inner) = parsed.ast[base].kind
            && let ExprKind::Cast { expr, .. } = parsed.ast[inner].kind
        {
            base = expr;
        }
        if !self.is_path_type(base) {
            return false;
        }
        let notes = self.notes.clone();
        let of = self.ty(base);
        self.notes = notes;
        let found = traits::assoc_named(self.db, self.env(), of, None, item, Wanted::Type);
        !matches!(found, Lookup::None)
    }

    // ---------------------------------------------------------------------
    // Bounds

    /// The kind of a parameter or constant declared with the type `ty`.
    pub fn param_kind(&mut self, ty: Option<ExprId>) -> ParamKind {
        let Some(expr) = ty else { return ParamKind::Type(Bounds::default()) };
        let parsed = self.parsed.clone();
        if let ExprKind::TypeType { bounds } = parsed.ast[expr].kind {
            let bounds = self.bounds(expr, parsed.ast.list_or_empty(bounds));
            return ParamKind::Type(bounds);
        }
        let ty = self.value_ty(expr);
        match self.db.types.kind(ty) {
            TyKind::Type(bounds) => ParamKind::Type(bounds),
            _ => ParamKind::Value(ty),
        }
    }

    /// Reports a parameter of a type whose values cannot be type arguments
    /// (spec 5.4.1).
    pub fn check_arg_kind(&mut self, expr: ExprId, ty: TyId) {
        if values::kind_of(self.db, ty).is_none() && !self.db.types.has_error(Arg::Ty(ty)) {
            let ty = self.db.show(ty);
            self.error(self.span(expr), TypeErrorKind::ParamOfType { ty });
        }
    }

    /// The traits of `type(...)`, or of a constant that is one.
    pub fn constraint(&mut self, expr: ExprId) -> Option<Bounds> {
        let parsed = self.parsed.clone();
        if let ExprKind::TypeType { bounds } = parsed.ast[expr].kind {
            let mut bounds = self.bounds(expr, parsed.ast.list_or_empty(bounds));
            bounds.traits = self.db.sorted_traits(bounds.traits);
            return Some(bounds);
        }
        let ty = self.ty(expr);
        match self.db.types.kind(ty) {
            TyKind::Type(bounds) => Some(bounds),
            TyKind::Error(_) => None,
            _ => {
                let what = self.source(expr);
                self.error(self.span(expr), TypeErrorKind::NotAConstraint { what });
                None
            }
        }
    }

    /// What is listed in `whole`, a `type(...)`, `any(...)`, or `some(...)`.
    fn bounds(&mut self, whole: ExprId, exprs: &[ExprId]) -> Bounds {
        let parsed = self.parsed.clone();
        let mut traits: Vec<TraitRefId> = Vec::new();
        let mut outlives: Vec<OriginPart> = Vec::new();
        for &expr in exprs {
            match parsed.ast[expr].kind {
                ExprKind::Origin(origin) => {
                    let origin = self.origin(origin);
                    outlives.extend_from_slice(self.db.types.list(origin));
                }
                // `fn(A): R` is `Call(struct { A }, Output = R)`.
                ExprKind::FnType { call, quals, params, ret } => {
                    if quals != FnQuals::default() {
                        self.error(self.span(expr), TypeErrorKind::QualifiedCallTrait);
                    }
                    let (params, ret) = self.fn_type(expr, params, ret);
                    if let Some(trait_ref) = traits::call_ref(self.db, call, params, ret) {
                        traits.push(self.db.types.intern_trait_ref(trait_ref));
                    }
                }
                _ => match self.constraint_const(expr) {
                    Some(bounds) => {
                        traits.extend_from_slice(self.db.types.list(bounds.traits));
                        outlives.extend_from_slice(self.db.types.list(bounds.outlives));
                    }
                    None => match self.trait_ref(expr) {
                        Some(trait_ref) => traits.push(self.db.types.intern_trait_ref(trait_ref)),
                        None => self.bad_bound = true,
                    },
                },
            }
        }
        if traits.len() > 1 {
            let traits = self.db.types.list_of(&traits);
            self.written(whole, Written::Bounds(traits));
        }
        Bounds {
            traits: self.db.types.list_of(&traits),
            outlives: match outlives.is_empty() {
                true => List::EMPTY,
                false => self.db.types.origin(outlives),
            },
        }
    }

    /// The constraint that `expr` names through a constant, whose traits then
    /// stand for it (spec 7.6.8).
    fn constraint_const(&mut self, expr: ExprId) -> Option<Bounds> {
        let parsed = self.parsed.clone();
        let name = match parsed.ast[expr].kind {
            ExprKind::Call { callee, .. } => callee,
            _ => expr,
        };
        let &Res::Def(def) = self.res.names.get(&name)? else { return None };
        if self.db.def(def).kind != DefKind::Const {
            return None;
        }
        let ty = self.ty(expr);
        match self.db.types.kind(ty) {
            TyKind::Type(bounds) => Some(bounds),
            TyKind::Error(_) => Some(Bounds::default()),
            _ => {
                self.not_a_trait(expr);
                Some(Bounds::default())
            }
        }
    }

    fn not_a_trait(&mut self, expr: ExprId) {
        let what = self.source(expr);
        self.error(self.span(expr), TypeErrorKind::NotATrait { what });
    }

    /// A trait with its arguments. `None` for a mistake, which is reported.
    pub fn trait_ref(&mut self, expr: ExprId) -> Option<TraitRef> {
        let parsed = self.parsed.clone();
        let (name, args) = match parsed.ast[expr].kind {
            ExprKind::Paren(inner) => return self.trait_ref(inner),
            ExprKind::Call { callee, inferred: None, args } => (callee, parsed.ast.list(args)),
            _ => (expr, &[][..]),
        };
        let def = match self.res.names.get(&name) {
            Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Trait => def,
            None if matches!(parsed.ast[name].kind, ExprKind::Name(_)) => return None,
            _ => {
                self.not_a_trait(expr);
                return None;
            }
        };
        let assigns = |expr: &ExprId| matches!(parsed.ast[*expr].kind, ExprKind::Assign { .. });
        let split = args.iter().position(assigns).unwrap_or(args.len());
        let (positional, fixed) = args.split_at(split);
        let args = self.args(expr, def, positional).ok()?;
        let mut trait_ref = TraitRef { def, args, fixed: List::EMPTY, is_signature: false };
        let mut pairs: Vec<(DefId, Arg)> = Vec::new();
        for &expr in fixed {
            let ExprKind::Assign { lhs, rhs } = parsed.ast[expr].kind else {
                self.error(self.span(expr), TypeErrorKind::PositionalAfterFixed);
                continue;
            };
            let item = match parsed.ast[lhs].kind {
                ExprKind::Name(name) => self.db.member(def, name.name, DefKind::Const),
                _ => None,
            };
            let Some(item) = item else {
                let (name, trait_name) = (self.source(lhs), self.db.path(def));
                self.error(self.span(lhs), TypeErrorKind::NoConstInTrait { name, trait_name });
                continue;
            };
            let arg = match self.db.const_item(item).kind {
                ConstKind::Type { .. } => Arg::Ty(self.ty(rhs)),
                ConstKind::Value { ty, .. } => match self.value_of(rhs, ty) {
                    Ok(value) => Arg::Value(value),
                    Err(_) => continue,
                },
                ConstKind::Inferred | ConstKind::Failed(_) => continue,
            };
            pairs.push((item, arg));
        }
        trait_ref.fixed = self.db.types.list_of(&pairs);
        let id = self.db.types.intern_trait_ref(trait_ref);
        self.written(expr, Written::Trait(id));
        Some(trait_ref)
    }

    /// One fact of a `where` (spec 7.4).
    pub fn pred(&mut self, pred: WherePred, out: &mut Generics) {
        let parsed = self.parsed.clone();
        match pred {
            WherePred::Bound { subject, bound } => {
                let assoc = self.ty(subject);
                let ParamKind::Type(bounds) = self.param_kind(Some(bound)) else {
                    let what = self.source(bound);
                    self.error(self.span(bound), TypeErrorKind::NotAConstraint { what });
                    return;
                };
                match self.db.types.kind(assoc) {
                    TyKind::Assoc { .. } => out.facts.push(Fact::Bound { assoc, bounds }),
                    TyKind::Error(_) => {}
                    _ => {
                        let what = self.source(subject);
                        self.error(self.span(subject), TypeErrorKind::FactSubject { what });
                    }
                }
            }
            WherePred::Outlives { origin, bound } => {
                let origin = self.origin(origin);
                let outlived = self.origin(bound);
                out.facts.push(Fact::Outlives { origin, outlived });
            }
            WherePred::Expr(expr) => {
                if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = parsed.ast[expr].kind
                    && self.is_type_expr(lhs)
                    && self.is_type_expr(rhs)
                {
                    let (a, b) = (self.ty(lhs), self.ty(rhs));
                    let is_assoc = |types: &super::ty::Types, ty| matches!(types.kind(ty), TyKind::Assoc { .. });
                    if is_assoc(&self.db.types, a) {
                        out.facts.push(Fact::Equal { assoc: a, to: b });
                        return;
                    }
                    if is_assoc(&self.db.types, b) {
                        out.facts.push(Fact::Equal { assoc: b, to: a });
                        return;
                    }
                }
                let what = self.source(expr);
                self.error(self.span(expr), TypeErrorKind::NotAFact { what });
            }
        }
    }

    // ---------------------------------------------------------------------
    // Values

    /// The value `expr` of the type `ty`, checked to be one of it.
    pub fn value_of(&mut self, expr: ExprId, ty: TyId) -> Result<ValueId, Reported> {
        if let Some(reported) = self.db.types.error_in(ty) {
            return Err(reported);
        }
        if values::kind_of(self.db, ty).is_none() {
            // Only the parameters of functions have such a type (spec 7.6.5).
            let known = match self.res.names.get(&expr) {
                Some(Res::Generic { .. }) => Some(self.named_value(expr, ty)?),
                _ => self.call_value(expr)?,
            };
            if let Some((value, found)) = known
                && (self.db.types.erase(found) == self.db.types.erase(ty))
            {
                return Ok(self.db.types.intern_value(value));
            }
            return match self.compute(expr, Some(ty))? {
                Arg::Value(value) => Ok(value),
                _ => unreachable!("a value was asked for"),
            };
        }
        let (value, found) = self.value(expr, ty)?;
        if let Some(reported) = self.db.types.error_in(found) {
            return Err(reported);
        }
        let same = match (values::kind_of(self.db, ty), values::kind_of(self.db, found)) {
            (Some(Kind::Int { .. }), Some(Kind::Int { .. })) | (Some(Kind::Char), Some(Kind::Char)) => true,
            (Some(_), Some(_)) => self.db.types.erase(ty) == self.db.types.erase(found),
            _ => false,
        };
        let known = value.as_constant();
        if !same || known.is_some_and(|value| !values::fits(self.db, value, ty)) {
            let value = match known {
                Some(value) if same => value.to_string(),
                _ => self.source(expr),
            };
            let ty = self.db.show(ty);
            return Err(self.error(self.span(expr), TypeErrorKind::NotAValueOf { value, ty }));
        }
        Ok(self.db.types.intern_value(value))
    }

    /// The value of a constant. `None` when code computes it, or when it is
    /// not a kind that types hold.
    pub fn known_value(&mut self, expr: ExprId, ty: TyId) -> Result<Option<ValueId>, Reported> {
        if values::kind_of(self.db, ty).is_none() {
            return Ok(None);
        }
        let before = self.notes.clone();
        self.leaves_code = true;
        let found = self.value_of(expr, ty);
        self.leaves_code = false;
        if self.wanted.is_empty() {
            return found.map(Some);
        }
        self.wanted.clear();
        self.notes = before;
        Ok(None)
    }

    /// The value `expr`, with its type. `wanted` tells the union of a variant
    /// written `.name`, and the type of a number.
    fn value(&mut self, expr: ExprId, wanted: TyId) -> Result<(Value, TyId), Reported> {
        stack::deep(|| self.value_kind(expr, wanted))
    }

    fn value_kind(&mut self, expr: ExprId, wanted: TyId) -> Result<(Value, TyId), Reported> {
        let parsed = self.parsed.clone();
        let number = match values::kind_of(self.db, wanted) {
            Some(Kind::Int { .. }) => wanted,
            _ => self.intern(TyKind::Size { signed: false }),
        };
        let at = Place(self.file, self.span(expr));
        match parsed.ast[expr].kind {
            ExprKind::Paren(inner) | ExprKind::Unary { op: UnOp::Comptime, operand: inner } => {
                self.value(inner, wanted)
            }
            ExprKind::Lit(Lit::Int(value)) => Ok((Value::constant(value.into()), number)),
            ExprKind::Lit(Lit::Bool(value)) => Ok((Value::constant(value.into()), self.intern(TyKind::Bool))),
            ExprKind::Lit(Lit::Char(value)) => Ok((Value::constant((value as u32).into()), self.intern(TyKind::Char))),
            ExprKind::Unary { op: UnOp::Neg, operand } => {
                let (value, ty) = self.number(operand, number)?;
                Ok((self.op(Op::Sub, &Value::constant(0), &value, at)?, ty))
            }
            ExprKind::Binary { op, lhs, rhs } if let Some(op) = op_of(op) => {
                let (a, ty) = self.number(lhs, number)?;
                let (b, _) = self.number(rhs, number)?;
                Ok((self.op(op, &a, &b, at)?, ty))
            }
            ExprKind::Suffixed { lit, ty } => {
                let ty = self.number_ty(ty);
                match lit {
                    Lit::Int(value) if values::fits(self.db, value.into(), ty) => {
                        Ok((Value::constant(value.into()), ty))
                    }
                    Lit::Int(value) => {
                        let kind = TypeErrorKind::NotAValueOf { value: value.to_string(), ty: self.db.show(ty) };
                        Err(self.error(self.span(expr), kind))
                    }
                    _ => Err(self.not_a_value(expr)),
                }
            }
            ExprKind::Variant(name) => match self.variant(wanted, name)? {
                Some(value) => Ok((value, wanted)),
                None => Err(self.not_a_value(expr)),
            },
            ExprKind::Name(_) | ExprKind::Path { .. } => self.named_value(expr, wanted),
            ExprKind::Macro { .. } | ExprKind::Error => Err(self.earlier(expr)),
            _ if self.is_unresolved(expr) => Err(self.earlier(expr)),
            ExprKind::Lit(_)
            | ExprKind::Array(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::StructLit { .. }
            | ExprKind::Closure { .. }
            | ExprKind::FnType { .. }
            | ExprKind::TypeType { .. } => Err(self.not_a_value(expr)),
            _ => match self.call_value(expr)? {
                Some(found) => Ok(found),
                None => self.computed_value(expr, wanted),
            },
        }
    }

    /// The value `expr`, for which code runs. In a type it is one of `wanted`.
    fn computed_value(&mut self, expr: ExprId, wanted: TyId) -> Result<(Value, TyId), Reported> {
        match self.compute(expr, Some(wanted))? {
            Arg::Value(value) => Ok((self.db.types.value(value).clone(), wanted)),
            _ => Err(self.not_a_value(expr)),
        }
    }

    fn earlier(&mut self, expr: ExprId) -> Reported {
        match Reported::earlier(&self.res.diagnostics).or_else(|| Reported::earlier(&self.parsed.diagnostics)) {
            Some(reported) => reported,
            None => self.not_a_value(expr),
        }
    }

    fn not_a_value(&mut self, expr: ExprId) -> Reported {
        let what = self.source(expr);
        self.error(self.span(expr), TypeErrorKind::NotAValue { what })
    }

    /// An operand of an arithmetic operator.
    fn number(&mut self, expr: ExprId, wanted: TyId) -> Result<(Value, TyId), Reported> {
        let (value, ty) = self.value(expr, wanted)?;
        match values::kind_of(self.db, ty) {
            Some(Kind::Int { .. }) => Ok((value, ty)),
            _ => {
                let (value, ty) = (self.source(expr), self.db.show(wanted));
                Err(self.error(self.span(expr), TypeErrorKind::NotAValueOf { value, ty }))
            }
        }
    }

    fn op(&mut self, op: Op, lhs: &Value, rhs: &Value, at: Place) -> Result<Value, Reported> {
        Value::op(op, lhs, rhs, at).map_err(|failed| {
            let kind = TypeErrorKind::ValueFailed {
                op: failed.op.symbol(),
                lhs: values::show(self.db, &failed.lhs),
                rhs: values::show(self.db, &failed.rhs),
            };
            self.error(failed.at.1, kind)
        })
    }

    /// The `#[repr(...)]`s among `attrs` (spec 4.6.14).
    pub fn repr(&mut self, attrs: List<Attr>) -> Repr {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let mut out = Repr::default();
        for attr in ast.list(attrs) {
            if self.db.text(attr.name.name) != "repr" {
                continue;
            }
            out.span.get_or_insert(attr.span);
            let args = ast.list(attr.args);
            let mut is_right = !args.is_empty();
            for arg in args {
                let (name, arg) = match *arg {
                    AttrArg::Name { name, arg } => (self.db.text(name.name), arg),
                    AttrArg::Path(_) | AttrArg::Lit { .. } => ("", None),
                };
                match (name, arg) {
                    ("C", None) if !out.c => out.c = true,
                    ("align", Some(arg)) if out.align.is_none() => {
                        let usize = self.intern(TyKind::Size { signed: false });
                        let Ok(align) = self.value_of(arg, usize) else { continue };
                        let known = self.db.types.value(align).as_constant();
                        if let Some(align) = known.filter(|align| align.count_ones() != 1) {
                            let align = align.to_string();
                            self.error(self.span(arg), TypeErrorKind::AlignNotAPower { align });
                            continue;
                        }
                        out.align = Some(align);
                    }
                    _ => is_right = false,
                }
            }
            if !is_right {
                self.error(attr.span, TypeErrorKind::ReprArgument);
            }
        }
        out
    }

    /// The type a number's suffix names.
    pub fn number_ty(&mut self, ty: NumberType) -> TyId {
        self.intern(match ty {
            NumberType::Int { signed, bits } => TyKind::Int { signed, bits },
            NumberType::Size { signed } => TyKind::Size { signed },
            NumberType::F32 => TyKind::Float { bits: 32 },
            NumberType::F64 => TyKind::Float { bits: 64 },
        })
    }

    fn is_visible(&self, vis: Vis, span: Span) -> bool {
        self.db
            .visible_at(vis, self.file, span.start, self.db.def(self.def).module)
    }

    /// The variant `name` of the all-void union `ty`, when it is one and has
    /// it.
    fn variant(&mut self, ty: TyId, name: Ident) -> Result<Option<Value>, Reported> {
        let tags = values::tags(self.db, ty).unwrap_or_default();
        let Some(tag) = tags.into_iter().find(|tag| tag.name == name.name) else { return Ok(None) };
        if !self.is_visible(tag.vis, name.span) {
            let (ty, name_text) = (self.db.show(ty), self.db.text(name.name).to_string());
            return Err(self.error(name.span, TypeErrorKind::PrivateVariant { ty, name: name_text }));
        }
        Ok(Some(Value::constant(tag.value)))
    }

    fn named_value(&mut self, expr: ExprId, wanted: TyId) -> Result<(Value, TyId), Reported> {
        let parsed = self.parsed.clone();
        match self.res.names.get(&expr).copied() {
            Some(Res::Generic { owner, index }) => {
                let id = GenericId { owner, index };
                match self.param(id) {
                    ParamKind::Value(ty) => {
                        let given = self.given.clone().unwrap_or_default();
                        let value = super::subst::param_value(&mut self.db.types, id);
                        let value = given.arg(self.db, self.env(), Arg::Value(value));
                        match (value, given.arg(self.db, self.env(), Arg::Ty(ty))) {
                            (Arg::Value(value), Arg::Ty(ty)) => Ok((self.db.types.value(value).clone(), ty)),
                            _ => unreachable!("each stays of its kind"),
                        }
                    }
                    _ => Err(self.not_a_value(expr)),
                }
            }
            Some(Res::Def(def)) if self.db.def(def).kind == DefKind::Const => match items::const_value(self.db, def) {
                Some(found) => Ok(found),
                None => {
                    match self.db.const_item(def).kind {
                        ConstKind::Type { .. } => return Err(self.not_a_value(expr)),
                        ConstKind::Failed(reported) => return Err(reported),
                        _ => {}
                    }
                    self.computed_value(expr, wanted)
                }
            },
            Some(Res::Local(local)) if let Some((of, _)) = self.value_of_local(local) => {
                match items::const_value(self.db, of.def) {
                    Some(found) => Ok(found),
                    None => self.computed_value(expr, wanted),
                }
            }
            Some(Res::Local(_)) if self.names.is_some() => self.computed_value(expr, wanted),
            Some(_) => Err(self.not_a_value(expr)),
            None => {
                let ExprKind::Path { base, name } = parsed.ast[expr].kind else {
                    return Err(self.earlier(expr));
                };
                if self.is_path_type(base) {
                    let ty = self.ty(base);
                    if let Some(reported) = self.db.types.error_in(ty) {
                        return Err(reported);
                    }
                    if let Some(value) = self.variant(ty, name)? {
                        return Ok((value, ty));
                    }
                }
                match self.constant_of(expr, base, name)? {
                    Some(found) => Ok(found),
                    None => self.computed_value(expr, wanted),
                }
            }
        }
    }
}

/// Every origin in `ty`, but for those a function type inside it has as its
/// own. What a type parameter holds is no part of it (spec 10.8.5).
pub(crate) fn origins_in(types: &super::ty::Types, ty: TyId, out: &mut Vec<OriginPart>) {
    let kind = types.kind(ty);
    match kind {
        TyKind::Fn { .. } => {}
        TyKind::Any { traits, origin } => {
            for &id in types.list(traits) {
                let trait_ref = types.trait_ref(id);
                if trait_ref.is_signature {
                    continue;
                }
                let fixed = types.list(trait_ref.fixed).iter().map(|&(_, arg)| arg);
                for arg in types.list(trait_ref.args).iter().copied().chain(fixed) {
                    origins_in_arg(types, arg, out);
                }
            }
            out.extend_from_slice(types.list(origin));
        }
        _ => types.each_part(kind, &mut |part| origins_in_arg(types, part, out)),
    }
}

fn origins_in_arg(types: &super::ty::Types, arg: Arg, out: &mut Vec<OriginPart>) {
    match arg {
        Arg::Ty(ty) => origins_in(types, ty, out),
        Arg::Origin(origin) => out.extend_from_slice(types.list(origin)),
        Arg::Value(_) => {}
    }
}

/// The type that `builtin` is by itself. `None` for one that takes arguments.
pub fn plain(builtin: Builtin) -> Option<TyKind> {
    Some(match builtin {
        Builtin::Any | Builtin::Some | Builtin::Simd => return None,
        Builtin::Bool => TyKind::Bool,
        Builtin::Char => TyKind::Char,
        Builtin::Void => TyKind::Void,
        Builtin::Never => TyKind::Never,
        Builtin::Isize => TyKind::Size { signed: true },
        Builtin::Usize => TyKind::Size { signed: false },
        Builtin::F32 => TyKind::Float { bits: 32 },
        Builtin::F64 => TyKind::Float { bits: 64 },
        Builtin::Str => TyKind::Str,
        Builtin::Module => TyKind::Module,
        Builtin::Int { signed, bits } => TyKind::Int { signed, bits },
    })
}

impl Db {
    /// `traits` in their one order, each once (spec 8.1.3).
    pub(crate) fn sorted_traits(&mut self, traits: List<TraitRefId>) -> List<TraitRefId> {
        let mut keyed: Vec<(String, TraitRefId)> = Vec::new();
        for &id in self.types.list(traits) {
            let def = self.types.trait_ref(id).def;
            if !keyed.iter().any(|&(_, other)| other == id) {
                keyed.push((self.path(def), id));
            }
        }
        keyed.sort_by(|(a, _), (b, _)| a.cmp(b));
        let ids: Vec<TraitRefId> = keyed.into_iter().map(|(_, id)| id).collect();
        self.types.list_of(&ids)
    }
}
