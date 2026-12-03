//! Type checking of bodies: inference, method lookup, coercions and the
//! construction of the THIR.

use std::rc::Rc;

use super::{
    AdtKind, Const, ConstTy, ConstVar, FieldTy, FnSig, GenericArg, IntTy, Level, ParamKind, SemaErrorKind, Subst,
    TraitRef, Ty, TyKind,
    infer::InferCtx,
    lower::{Lowerer, ParamClass, const_param_ty},
    solve::{CoreItems, Obligation, Proof, build_env, default_int},
    thir::*,
    ty::{InferTy, Intrinsic, TyFolder},
};
use crate::{
    db::{Db, ParsedFile},
    diagnostics::Diagnostic,
    resolve::{BlockScopeId, DefId, DefKind, DefResolution, ItemScope, LocalId, PatRes, Res},
    syntax::{ast::*, span::Span, symbol::Symbol},
};

/// The checked body of a function, constant or global.
#[derive(Clone, Debug, PartialEq)]
pub struct BodyCheck {
    pub thir: Thir,
    /// The type of a constant's or global's value; the function's return type
    /// for a function.
    pub ty: Option<Ty>,
    pub diagnostics: Vec<Diagnostic>,
}

pub(crate) fn check_body(db: &mut Db, def: DefId) -> Rc<BodyCheck> {
    let data = db.def(def).clone();
    let empty = |diagnostics| Rc::new(BodyCheck { thir: Thir::default(), ty: None, diagnostics });
    let Some(item_id) = data.item else {
        return empty(Vec::new());
    };
    let file = db.file_ast(data.file);
    let item = file.ast[item_id].clone();
    let mut checker = Checker::new(db, def);
    let ty = match &item.kind {
        ItemKind::Fn(decl) => {
            let Some(body) = &decl.body else {
                return empty(Vec::new());
            };
            let sig = checker.db().fn_sig(def);
            checker.setup_params(&sig, decl);
            checker.ret = Some(sig.ret);
            let value = checker.block(body, Some(sig.ret), false);
            let value = checker.coerce(value, sig.ret, body.span);
            checker.thir.body = Some(value);
            Some(sig.ret)
        }
        ItemKind::Const(decl) => {
            let Some(value) = decl.value else {
                return empty(Vec::new());
            };
            let declared = checker.db().declared_type(def).ty;
            if declared.is_some_and(|t| matches!(checker.db().ty(t), TyKind::Type(_))) {
                // A type-valued constant has no runtime value to check.
                return empty(Vec::new());
            }
            let value = match declared {
                Some(ty) => checker.expr_coerce(value, ty),
                None => checker.expr(value, None),
            };
            checker.thir.body = Some(value);
            Some(checker.ty_of(value))
        }
        ItemKind::Global(decl) => {
            let declared = checker.db().declared_type(def).ty;
            let value = match declared {
                Some(ty) => checker.expr_coerce(decl.value, ty),
                None => checker.expr(decl.value, None),
            };
            checker.thir.body = Some(value);
            Some(checker.ty_of(value))
        }
        _ => return empty(Vec::new()),
    };
    let ty = checker.finish(ty);
    if data.kind == DefKind::Global
        && let Some(ty) = ty
        && checker.holds_reference(ty, &mut Vec::new())
    {
        let name = match &item.kind {
            ItemKind::Global(decl) => decl.name.span,
            _ => item.span,
        };
        let shown = checker.db().display_ty(ty);
        checker.error(name, SemaErrorKind::GlobalHoldsReference { ty: shown });
    }
    let diagnostics = std::mem::take(&mut checker.lower.diagnostics);
    Rc::new(BodyCheck {
        thir: std::mem::take(&mut checker.thir),
        ty,
        diagnostics,
    })
}

/// The type of a `const` or global's value: its declared type, or the type
/// its value was checked to have. `Err` means the value depends on itself.
pub(crate) fn value_ty(db: &mut Db, def: DefId) -> Result<Ty, ()> {
    if let Some(ty) = db.declared_type(def).ty {
        return Ok(ty);
    }
    match db.try_check_body(def) {
        Ok(body) => Ok(body.ty.unwrap_or_else(|| db.error_ty())),
        Err(_) => Err(()),
    }
}

/// A field's name, type, and whether it is visible everywhere.
pub(crate) type FieldInfo = (Option<Symbol>, Ty, bool);

#[derive(Clone, Copy, Debug)]
pub(crate) struct Place {
    pub mutable: bool,
    pub referenceable: bool,
}

struct LoopFrame {
    ast: ExprId,
    node: TExprId,
    /// The type of `break` values, for `loop`; `None` for `while` and `for`.
    break_ty: Option<Ty>,
    broke: bool,
}

struct ClosureFrame {
    captures: Vec<LocalId>,
}

/// A pattern or match to check for exhaustiveness once types are known.
pub(crate) struct ExhaustCheck {
    pub span: Span,
    pub scrutinee: Ty,
    /// Each arm's pattern and whether it has a guard.
    pub arms: Vec<(TPatId, bool)>,
    /// A `let`, a parameter or a `for` pattern, which must be irrefutable.
    pub irrefutable: bool,
}

/// A function instantiated at a use site.
pub(crate) struct FnInst {
    pub def: DefId,
    pub callee: Callee,
    pub subst: Subst,
    pub sig: Rc<FnSig>,
}

pub(crate) struct Checker<'db> {
    pub lower: Lowerer<'db>,
    pub file: Rc<ParsedFile>,
    pub res: Rc<DefResolution>,
    pub infer: InferCtx,
    pub env: Vec<(Ty, super::TraitRef)>,
    pub core: CoreItems,
    pub thir: Thir,
    pub obligations: Vec<Obligation>,
    pub exhaust: Vec<ExhaustCheck>,
    /// The return type of the function or closure being checked.
    pub ret: Option<Ty>,
    loops: Vec<LoopFrame>,
    closures: Vec<ClosureFrame>,
    /// The item scopes of the blocks being checked, innermost last.
    blocks: Vec<BlockScopeId>,
    /// Integer and float literals, checked against their types at the end.
    literals: Vec<TExprId>,
    unsafe_depth: u32,
}

impl<'db> Checker<'db> {
    pub(crate) fn new(db: &'db mut Db, def: DefId) -> Self {
        let env = build_env(db, def);
        let core = CoreItems::load(db);
        let lower = Lowerer::new(db, def);
        let file = lower.file.clone();
        let res = lower.res.clone();
        let mut checker = Checker {
            lower,
            file,
            res,
            infer: InferCtx::default(),
            env,
            core,
            thir: Thir::default(),
            obligations: Vec::new(),
            exhaust: Vec::new(),
            ret: None,
            loops: Vec::new(),
            closures: Vec::new(),
            blocks: Vec::new(),
            literals: Vec::new(),
            unsafe_depth: 0,
        };
        for local in checker.res.locals.clone() {
            let ty = checker.infer.var(checker.lower.db);
            checker.thir.locals.push(TLocal {
                name: local.name.name,
                mutable: local.mutable,
                ty,
                span: local.name.span,
            });
        }
        checker
    }

    pub(crate) fn db(&mut self) -> &mut Db {
        self.lower.db
    }

    pub(crate) fn error(&mut self, span: Span, kind: SemaErrorKind) {
        self.lower.error(span, kind);
    }

    pub(crate) fn mk(&mut self, kind: TyKind) -> Ty {
        self.db().intern_ty(kind)
    }

    pub(crate) fn show(&mut self, ty: Ty) -> String {
        let ty = self.infer.resolve(self.lower.db, ty);
        let ty = self.normalize_deep(ty);
        self.db().display_ty(ty)
    }

    pub(crate) fn ty_of(&self, expr: TExprId) -> Ty {
        self.thir.expr(expr).ty
    }

    pub(crate) fn add(&mut self, kind: TExprKind, ty: Ty, span: Span) -> TExprId {
        self.thir.add_expr(TExpr { kind, ty, span })
    }

    fn error_expr(&mut self, span: Span) -> TExprId {
        let ty = self.db().error_ty();
        self.add(TExprKind::Error, ty, span)
    }

    pub(crate) fn void(&mut self) -> Ty {
        self.mk(TyKind::Void)
    }

    pub(crate) fn never(&mut self) -> Ty {
        self.mk(TyKind::Never)
    }

    /// Replaces every projection inside `ty` that can be normalized.
    pub(crate) fn normalize_deep(&mut self, ty: Ty) -> Ty {
        let mut ty = ty;
        for _ in 0..8 {
            struct Collect {
                found: Vec<Ty>,
            }
            impl TyFolder for Collect {
                fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
                    if matches!(db.ty(ty), TyKind::Projection { .. }) {
                        self.found.push(ty);
                    }
                    None
                }
            }
            let mut collect = Collect { found: Vec::new() };
            self.db().fold_ty(ty, &mut collect);
            if collect.found.is_empty() {
                return ty;
            }
            let mut map = Vec::new();
            for projection in collect.found {
                let normalized = self.norm(projection);
                if normalized != projection {
                    map.push((projection, normalized));
                }
            }
            if map.is_empty() {
                return ty;
            }
            struct Replace {
                map: Vec<(Ty, Ty)>,
            }
            impl TyFolder for Replace {
                fn ty(&mut self, _db: &mut Db, ty: Ty) -> Option<Ty> {
                    self.map.iter().find(|(from, _)| *from == ty).map(|(_, to)| *to)
                }
            }
            ty = self.db().fold_ty(ty, &mut Replace { map });
        }
        ty
    }

    /// Unifies after resolving and normalizing projections on both sides.
    pub(crate) fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let a = self.infer.resolve(self.lower.db, a);
        let b = self.infer.resolve(self.lower.db, b);
        let a = self.normalize_deep(a);
        let b = self.normalize_deep(b);
        let db = &mut *self.lower.db;
        self.infer.unify(db, a, b)
    }

    /// Unifies or reports that `found` is not `expected`.
    pub(crate) fn expect_ty(&mut self, span: Span, expected: Ty, found: Ty) -> bool {
        self.infer.span = span;
        if self.unify(expected, found) {
            return true;
        }
        self.mismatch(span, expected, found);
        false
    }

    pub(crate) fn mismatch(&mut self, span: Span, expected: Ty, found: Ty) {
        let expected = self.show(expected);
        let found = self.show(found);
        if expected.contains("{error}") || found.contains("{error}") {
            return;
        }
        self.error(span, SemaErrorKind::TypeMismatch { expected, found });
    }

    fn setup_params(&mut self, sig: &FnSig, decl: &FnDecl) {
        for (index, (param, param_sig)) in decl.params.iter().zip(&sig.params).enumerate() {
            if param_sig.comptime
                && let Some(PatRes::Binding(local)) = self.res.pats.get(&param.pat).copied()
            {
                let class = if matches!(self.db().ty(param_sig.ty), TyKind::Type(_)) {
                    ParamClass::Type
                } else if const_param_ty(self.lower.db, param_sig.ty).is_some() {
                    ParamClass::Const(param_sig.ty)
                } else {
                    ParamClass::Opaque
                };
                self.lower.value_params.push((local, index as u32, class));
            }
            let pat = self.pat(param.pat, param_sig.ty, None);
            self.require_irrefutable(pat, param_sig.ty, param.span);
            self.thir.params.push(pat);
        }
    }

    /// Makes every binding in a `var` pattern mutable.
    fn mark_mutable(&mut self, pat: TPatId) {
        match self.thir.pat(pat).kind.clone() {
            TPatKind::Bind { local, .. } => self.thir.locals[local.index()].mutable = true,
            TPatKind::Struct { fields } => fields.into_iter().for_each(|(_, p)| self.mark_mutable(p)),
            TPatKind::Union { pat, .. } | TPatKind::Present(pat) | TPatKind::Deref { inner: pat, .. } => {
                self.mark_mutable(pat)
            }
            TPatKind::Or(alts) => alts.into_iter().for_each(|p| self.mark_mutable(p)),
            _ => {}
        }
    }

    pub(crate) fn require_irrefutable(&mut self, pat: TPatId, ty: Ty, span: Span) {
        self.exhaust.push(ExhaustCheck {
            span,
            scrutinee: ty,
            arms: vec![(pat, false)],
            irrefutable: true,
        });
    }

    // ---------------------------------------------------------------------
    // Finishing

    fn finish(&mut self, ty: Option<Ty>) -> Option<Ty> {
        self.select(false);
        self.default_numeric();
        self.select(false);
        self.retry_deferred();
        self.select(true);
        self.writeback();
        self.check_literals();
        let checks = std::mem::take(&mut self.exhaust);
        for check in checks {
            super::exhaust::check(self, check);
        }
        ty.map(|t| {
            let t = self.infer.resolve(self.lower.db, t);
            self.normalize_deep(t)
        })
    }

    fn default_numeric(&mut self) {
        let vars: Vec<Ty> = self
            .thir
            .exprs
            .iter()
            .map(|e| e.ty)
            .chain(self.thir.locals.iter().map(|l| l.ty))
            .collect();
        for ty in vars {
            let ty = self.infer.resolve(self.lower.db, ty);
            self.default_in(ty);
        }
    }

    fn default_in(&mut self, ty: Ty) {
        struct Numeric {
            found: Vec<Ty>,
        }
        impl TyFolder for Numeric {
            fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
                if matches!(db.ty(ty), TyKind::Infer(InferTy::Int(_) | InferTy::Float(_))) {
                    self.found.push(ty);
                }
                None
            }
        }
        let mut numeric = Numeric { found: Vec::new() };
        self.db().fold_ty(ty, &mut numeric);
        for var in numeric.found {
            let target = match self.db().ty(var) {
                TyKind::Infer(InferTy::Int(_)) => default_int(self.lower.db),
                _ => self.mk(TyKind::Float(super::FloatTy::F64)),
            };
            self.unify(var, target);
        }
    }

    fn retry_deferred(&mut self) {
        for _ in 0..4 {
            let deferred = std::mem::take(&mut self.infer.deferred);
            if deferred.is_empty() {
                return;
            }
            for (a, b, span) in deferred {
                self.infer.span = span;
                if !self.infer.unify_const(&a, &b) {
                    let a = self.infer.resolve_const(&a);
                    let b = self.infer.resolve_const(&b);
                    let expected = self.db().display_const(&a);
                    let found = self.db().display_const(&b);
                    self.error(span, SemaErrorKind::TypeMismatch { expected, found });
                }
            }
        }
        for (a, _, span) in std::mem::take(&mut self.infer.deferred) {
            let shown = self.db().display_const(&a);
            self.error(
                span,
                SemaErrorKind::CannotInfer { what: format!("the constant `{shown}`") },
            );
        }
    }

    fn final_ty(&mut self, ty: Ty, span: Span, reported: &mut bool) -> Ty {
        let resolved = self.infer.resolve(self.lower.db, ty);
        let resolved = self.normalize_deep(resolved);
        if self.infer.has_vars(self.lower.db, resolved) {
            if !*reported {
                *reported = true;
                let shown = self.db().display_ty(resolved);
                self.error(span, SemaErrorKind::CannotInfer { what: format!("`{shown}`") });
            }
            struct Erase;
            impl TyFolder for Erase {
                fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
                    matches!(db.ty(ty), TyKind::Infer(_)).then(|| db.error_ty())
                }
                fn konst(&mut self, _db: &mut Db, value: &Const) -> Option<Const> {
                    let has = match value {
                        Const::Int(p) => p
                            .terms()
                            .any(|(m, _)| m.iter().any(|v| matches!(v, ConstVar::Infer(_)))),
                        Const::Param(ConstVar::Infer(_)) => true,
                        _ => false,
                    };
                    has.then_some(Const::Error)
                }
            }
            return self.db().fold_ty(resolved, &mut Erase);
        }
        resolved
    }

    fn final_args(&mut self, args: &[GenericArg], span: Span, reported: &mut bool) -> Vec<GenericArg> {
        args.iter()
            .map(|arg| match arg {
                GenericArg::Type(ty) => GenericArg::Type(self.final_ty(*ty, span, reported)),
                GenericArg::Const(value) => GenericArg::Const(self.final_const(value, span, reported)),
            })
            .collect()
    }

    fn final_const(&mut self, value: &Const, span: Span, reported: &mut bool) -> Const {
        if self.infer.const_has_vars(value) {
            if !*reported {
                *reported = true;
                self.error(span, SemaErrorKind::CannotInfer { what: "a constant".to_string() });
            }
            return Const::Error;
        }
        self.infer.resolve_const(value)
    }

    fn final_callee(&mut self, callee: &Callee, span: Span, reported: &mut bool) -> Callee {
        let comptime = |this: &mut Self, list: &[(u32, GenericArg)], reported: &mut bool| -> Vec<(u32, GenericArg)> {
            list.iter()
                .map(|(i, a)| (*i, this.final_args(std::slice::from_ref(a), span, reported).remove(0)))
                .collect()
        };
        match callee {
            Callee::Fn { def, generics, comptime: list } => Callee::Fn {
                def: *def,
                generics: self.final_args(generics, span, reported),
                comptime: comptime(self, list, reported),
            },
            Callee::Trait {
                trait_ref,
                self_ty,
                method,
                generics,
                comptime: list,
            } => {
                let args = self.final_args(&trait_ref.args, span, reported);
                let bindings = trait_ref
                    .bindings
                    .iter()
                    .map(|&(n, t)| (n, self.final_ty(t, span, reported)))
                    .collect();
                Callee::Trait {
                    trait_ref: TraitRef { def: trait_ref.def, args, bindings },
                    self_ty: self.final_ty(*self_ty, span, reported),
                    method: *method,
                    generics: self.final_args(generics, span, reported),
                    comptime: comptime(self, list, reported),
                }
            }
            Callee::Value(e) => Callee::Value(*e),
        }
    }

    fn writeback(&mut self) {
        let mut reported = false;
        for index in 0..self.thir.locals.len() {
            let (ty, span) = (self.thir.locals[index].ty, self.thir.locals[index].span);
            self.thir.locals[index].ty = self.final_ty(ty, span, &mut reported);
        }
        for index in 0..self.thir.exprs.len() {
            let (ty, span) = (self.thir.exprs[index].ty, self.thir.exprs[index].span);
            let ty = self.final_ty(ty, span, &mut reported);
            self.thir.exprs[index].ty = ty;
            let kind = self.thir.exprs[index].kind.clone();
            let kind = match kind {
                TExprKind::Call { callee, args } => TExprKind::Call {
                    callee: self.final_callee(&callee, span, &mut reported),
                    args,
                },
                TExprKind::FnItem { def, generics } => TExprKind::FnItem {
                    def,
                    generics: self.final_args(&generics, span, &mut reported),
                },
                TExprKind::Const { def, generics } => TExprKind::Const {
                    def,
                    generics: self.final_args(&generics, span, &mut reported),
                },
                TExprKind::ComptimeValue(value) => {
                    TExprKind::ComptimeValue(self.final_const(&value, span, &mut reported))
                }
                TExprKind::ArrayRepeat { elem, count } => TExprKind::ArrayRepeat {
                    elem,
                    count: self.final_const(&count, span, &mut reported),
                },
                TExprKind::Coerce { kind: Coercion::ToDyn { source }, expr } => TExprKind::Coerce {
                    kind: Coercion::ToDyn { source: self.final_ty(source, span, &mut reported) },
                    expr,
                },
                other => other,
            };
            self.thir.exprs[index].kind = kind;
        }
        for index in 0..self.thir.pats.len() {
            let (ty, span) = (self.thir.pats[index].ty, self.thir.pats[index].span);
            self.thir.pats[index].ty = self.final_ty(ty, span, &mut reported);
        }
        for index in 0..self.thir.closures.len() {
            let ret = self.thir.closures[index].ret;
            let span = self.thir.expr(self.thir.closures[index].body).span;
            self.thir.closures[index].ret = self.final_ty(ret, span, &mut reported);
        }
    }

    /// Checks each integer and float literal against its final type.
    fn check_literals(&mut self) {
        for expr in std::mem::take(&mut self.literals) {
            let node = self.thir.expr(expr).clone();
            let TExprKind::Lit(lit) = node.kind else {
                continue;
            };
            match (lit, self.db().ty(node.ty).clone()) {
                (TLit::Int(value), TyKind::Int(int)) if !int.contains(value) => {
                    let kind = if value < 0 && !int.signed() {
                        SemaErrorKind::NegativeUnsigned { ty: int.name().to_string() }
                    } else {
                        SemaErrorKind::LiteralOutOfRange {
                            value: value.to_string(),
                            ty: int.name().to_string(),
                        }
                    };
                    self.error(node.span, kind);
                }
                (TLit::Float(bits), TyKind::Float(super::FloatTy::F32)) => {
                    let value = f64::from_bits(bits);
                    if value.is_finite() && (value.abs() > f64::from(f32::MAX)) {
                        let kind = SemaErrorKind::LiteralOutOfRange { value: value.to_string(), ty: "f32".to_string() };
                        self.error(node.span, kind);
                    }
                }
                _ => {}
            }
        }
    }

    // ---------------------------------------------------------------------
    // Places

    fn captured(&self, local: LocalId) -> bool {
        self.closures.iter().any(|frame| frame.captures.contains(&local))
    }

    /// Whether `expr` denotes storage, whether it may be written, and whether
    /// it may be referenced.
    pub(crate) fn place(&mut self, expr: TExprId) -> Option<Place> {
        let node = self.thir.expr(expr).clone();
        match node.kind {
            TExprKind::Local(local) => Some(Place {
                mutable: self.thir.locals[local.index()].mutable && !self.captured(local),
                referenceable: false,
            }),
            TExprKind::Global(_) => Some(Place { mutable: true, referenceable: true }),
            TExprKind::Const { .. } => Some(Place { mutable: false, referenceable: true }),
            TExprKind::Deref(inner) => {
                let inner_ty = self.ty_of(inner);
                let inner_ty = self.norm(inner_ty);
                match self.db().ty(inner_ty) {
                    TyKind::Owned(_) => {
                        let mutable = self.place(inner).is_none_or(|p| p.mutable);
                        Some(Place { mutable, referenceable: true })
                    }
                    TyKind::RefMut(_) | TyKind::Raw(_) => Some(Place { mutable: true, referenceable: true }),
                    _ => Some(Place { mutable: false, referenceable: true }),
                }
            }
            TExprKind::Field { base, .. } | TExprKind::UnionField { base, .. } => self.place(base),
            TExprKind::Index { base, .. } | TExprKind::Slice { base, .. } => {
                let base_ty = self.ty_of(base);
                let base_ty = self.norm(base_ty);
                match self.db().ty(base_ty) {
                    TyKind::Intrinsic { .. } => {
                        let mutable = self.place(base).is_none_or(|p| p.mutable);
                        Some(Place { mutable, referenceable: true })
                    }
                    _ => self.place(base),
                }
            }
            _ => None,
        }
    }

    fn require_mutable_place(&mut self, expr: TExprId, span: Span) {
        match self.place(expr) {
            None => self.error(span, SemaErrorKind::NotAPlace),
            Some(place) if !place.mutable => {
                let what = self.place_name(expr);
                self.error(span, SemaErrorKind::ImmutablePlace { what });
            }
            Some(_) => {}
        }
    }

    fn place_name(&self, expr: TExprId) -> String {
        match &self.thir.expr(expr).kind {
            TExprKind::Local(local) => {
                let name = self.thir.locals[local.index()].name;
                if self.captured(*local) {
                    format!("captured variable `{}`", self.lower.db.name(name))
                } else {
                    format!("`{}`, which is not declared `var`", self.lower.db.name(name))
                }
            }
            TExprKind::Const { .. } => "a constant".to_string(),
            TExprKind::Deref(inner) => match self
                .lower
                .db
                .ty(self.infer.shallow(self.lower.db, self.thir.expr(*inner).ty))
            {
                TyKind::Owned(_) => format!("an owner: {}", self.place_name(*inner)),
                _ => "data behind a `&` reference".to_string(),
            },
            TExprKind::Field { base, .. } | TExprKind::UnionField { base, .. } | TExprKind::Index { base, .. } => {
                self.place_name(*base)
            }
            _ => "this value".to_string(),
        }
    }

    /// Wraps `expr` in one dereference if its type is a pointer.
    fn deref_once(&mut self, expr: TExprId) -> Option<TExprId> {
        let ty = self.ty_of(expr);
        let ty = self.norm(ty);
        let span = self.thir.expr(expr).span;
        let inner = match self.db().ty(ty).clone() {
            TyKind::Owned(inner) | TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => inner,
            TyKind::Raw(inner) => {
                if self.unsafe_depth == 0 {
                    self.error(span, SemaErrorKind::RawDerefOutsideUnsafe);
                }
                inner
            }
            _ => return None,
        };
        Some(self.add(TExprKind::Deref(expr), inner, span))
    }

    // ---------------------------------------------------------------------
    // Coercions

    pub(crate) fn expr_coerce(&mut self, expr: ExprId, ty: Ty) -> TExprId {
        let span = self.file.ast[expr].span;
        let value = self.expr(expr, Some(ty));
        self.coerce(value, ty, span)
    }

    /// Converts `expr` to `target` at a coercion site, or reports a mismatch.
    pub(crate) fn coerce(&mut self, expr: TExprId, target: Ty, span: Span) -> TExprId {
        let actual = self.ty_of(expr);
        self.infer.span = span;
        let actual_norm = self.norm(actual);
        if matches!(self.db().ty(actual_norm), TyKind::Never) {
            // `never` converts to anything without deciding what it is.
            let target_norm = self.norm(target);
            if matches!(self.db().ty(target_norm), TyKind::Never) {
                return expr;
            }
            return self.add(TExprKind::Coerce { kind: Coercion::NeverToAny, expr }, target, span);
        }
        if self.try_unify_checked(actual, target) {
            return expr;
        }
        if let Some(coerced) = self.try_coerce(expr, target) {
            return coerced;
        }
        self.mismatch(span, target, actual);
        expr
    }

    fn try_unify_checked(&mut self, a: Ty, b: Ty) -> bool {
        let saved = self.infer.clone();
        if self.unify(a, b) {
            true
        } else {
            self.infer = saved;
            false
        }
    }

    fn try_coerce(&mut self, expr: TExprId, target: Ty) -> Option<TExprId> {
        let actual = self.ty_of(expr);
        let actual = self.norm(actual);
        let target = self.norm(target);
        let span = self.thir.expr(expr).span;
        let (ka, kt) = (self.db().ty(actual).clone(), self.db().ty(target).clone());
        let wrap =
            |this: &mut Self, kind: Coercion, expr: TExprId| this.add(TExprKind::Coerce { kind, expr }, target, span);
        if matches!(ka, TyKind::Never) {
            return Some(wrap(self, Coercion::NeverToAny, expr));
        }
        if matches!(ka, TyKind::Infer(InferTy::Var(_))) {
            return None;
        }
        match (&ka, &kt) {
            (TyKind::Owned(a), TyKind::Ref(b)) if self.try_unify_checked(*a, *b) => {
                return Some(wrap(self, Coercion::OwnedToRef { mutable: false }, expr));
            }
            (TyKind::Owned(a), TyKind::RefMut(b)) if self.try_unify_checked(*a, *b) => {
                return Some(wrap(self, Coercion::OwnedToRef { mutable: true }, expr));
            }
            (TyKind::RefMut(a), TyKind::Ref(b)) if self.try_unify_checked(*a, *b) => {
                return Some(wrap(self, Coercion::RefMutToRef, expr));
            }
            (TyKind::RefStatic(a), TyKind::Ref(b)) if self.try_unify_checked(*a, *b) => {
                return Some(wrap(self, Coercion::StaticToRef, expr));
            }
            (TyKind::Intrinsic { kind: Intrinsic::Vec, args }, TyKind::Ref(slice) | TyKind::RefMut(slice)) => {
                let mutable = matches!(kt, TyKind::RefMut(_));
                if let TyKind::Slice(elem) = self.db().ty(*slice).clone()
                    && self.try_unify_checked(args[0], elem)
                {
                    return Some(wrap(self, Coercion::VecToSlice { mutable }, expr));
                }
            }
            (TyKind::Closure { params, ret, captures, .. }, TyKind::Fn { params: p2, ret: r2 })
                if captures.is_empty() && params.len() == p2.len() =>
            {
                let (params, p2, ret, r2) = (params.clone(), p2.clone(), *ret, *r2);
                let fits =
                    self.probe(|this| params.iter().zip(&p2).all(|(a, b)| this.unify(*a, *b)) && this.unify(ret, r2));
                if fits {
                    return Some(wrap(self, Coercion::ClosureToFn, expr));
                }
            }
            _ => {}
        }
        // Pointers to sized values become trait objects behind the same
        // pointer kind.
        let pointee = |kind: &TyKind| match kind {
            TyKind::Owned(t) => Some((0, *t)),
            TyKind::Ref(t) => Some((1, *t)),
            TyKind::RefMut(t) => Some((2, *t)),
            _ => None,
        };
        if let (Some((pa, inner)), Some((pt, object))) = (pointee(&ka), pointee(&kt))
            && pa == pt
            && let TyKind::Dyn(bounds) = self.db().ty(object).clone()
        {
            let inner = self.norm(inner);
            match self.db().ty(inner).clone() {
                TyKind::Dyn(from) if bounds.is_empty() && !from.is_empty() => {
                    return Some(wrap(self, Coercion::DynToEmpty, expr));
                }
                TyKind::Dyn(_) | TyKind::Slice(_) | TyKind::Str => {}
                _ => {
                    for bound in &bounds {
                        if !self.object_safe(bound.def) {
                            let trait_name = self.db().def_name(bound.def);
                            self.error(span, SemaErrorKind::NotObjectSafe { trait_name });
                        }
                        self.obligation(inner, bound.clone(), span);
                    }
                    let has_destroy = bounds.iter().any(|b| Some(b.def) == self.core.destroy);
                    if !has_destroy && self.is_discard(inner, &mut Vec::new()) == Proof::No {
                        let ty = self.show(inner);
                        self.error(span, SemaErrorKind::LinearToDyn { ty });
                    }
                    return Some(wrap(self, Coercion::ToDyn { source: inner }, expr));
                }
            }
        }
        if let TyKind::Optional(inner) = kt
            && !matches!(ka, TyKind::Optional(_))
        {
            let saved = self.infer.clone();
            let inner_expr =
                if self.try_unify_checked(actual, inner) { Some(expr) } else { self.try_coerce(expr, inner) };
            match inner_expr {
                Some(inner_expr) => return Some(wrap(self, Coercion::WrapOptional, inner_expr)),
                None => self.infer = saved,
            }
        }
        None
    }

    /// The common type of two branches: the one that is not `never`, or the
    /// first if the second coerces to it, or the second if the first does.
    fn join(&mut self, a: TExprId, b: TExprId, span: Span) -> (TExprId, TExprId, Ty) {
        let (ta, tb) = (self.ty_of(a), self.ty_of(b));
        let (na, nb) = (self.norm(ta), self.norm(tb));
        if matches!(self.db().ty(na), TyKind::Never) {
            return (a, b, tb);
        }
        if matches!(self.db().ty(nb), TyKind::Never) {
            return (a, b, ta);
        }
        if self.try_unify_checked(ta, tb) {
            return (a, b, ta);
        }
        if let Some(b2) = self.try_coerce(b, ta) {
            return (a, b2, ta);
        }
        if let Some(a2) = self.try_coerce(a, tb) {
            return (a2, b, tb);
        }
        self.mismatch(span, ta, tb);
        (a, b, ta)
    }

    // ---------------------------------------------------------------------
    // Blocks and statements

    pub(crate) fn block(&mut self, block: &Block, expect: Option<Ty>, unsafe_: bool) -> TExprId {
        let scope = block.stmts.iter().find_map(|&s| match self.file.ast[s].kind {
            StmtKind::Item(item) => Some(item),
            _ => None,
        });
        let scope = scope.and_then(|item| {
            let package = self.lower.db.def(self.lower.def).package;
            let items = self.lower.db.package_items(package);
            items.block_of_item.get(&(self.file.file, item)).copied()
        });
        if let Some(scope) = scope {
            self.blocks.push(scope);
        }
        if unsafe_ {
            self.unsafe_depth += 1;
        }
        let mut stmts = Vec::new();
        let mut diverges = false;
        for &stmt in &block.stmts {
            if let Some(id) = self.stmt(stmt, &mut diverges) {
                stmts.push(id);
            }
        }
        let tail = block.tail.map(|tail| self.expr(tail, expect));
        if unsafe_ {
            self.unsafe_depth -= 1;
        }
        if scope.is_some() {
            self.blocks.pop();
        }
        let ty = match tail {
            Some(tail) => self.ty_of(tail),
            None if diverges => self.never(),
            None => self.void(),
        };
        self.add(TExprKind::Block { stmts, tail, unsafe_ }, ty, block.span)
    }

    fn stmt(&mut self, stmt: StmtId, diverges: &mut bool) -> Option<TStmtId> {
        let node = self.file.ast[stmt].clone();
        let kind = match node.kind {
            StmtKind::Item(_) => return None,
            StmtKind::Let { mutable, pat, ty, value } => {
                let declared = ty.map(|ty| self.lower.expect_type(ty));
                let init = value.map(|value| match declared {
                    Some(ty) => self.expr_coerce(value, ty),
                    None => self.expr(value, None),
                });
                let ty = match (declared, init) {
                    (Some(ty), _) => ty,
                    (None, Some(init)) => self.ty_of(init),
                    (None, None) => self.infer.var(self.lower.db),
                };
                if let Some(init) = init {
                    let t = self.ty_of(init);
                    let t = self.norm(t);
                    *diverges |= matches!(self.db().ty(t), TyKind::Never);
                }
                let pat = self.pat(pat, ty, None);
                if mutable {
                    self.mark_mutable(pat);
                }
                self.require_irrefutable(pat, ty, node.span);
                TStmtKind::Let { pat, init }
            }
            StmtKind::Expr { expr, .. } => {
                let value = self.expr(expr, None);
                let ty = self.ty_of(value);
                let ty = self.norm(ty);
                *diverges |= matches!(self.db().ty(ty), TyKind::Never);
                TStmtKind::Expr(value)
            }
        };
        Some(self.thir.add_stmt(TStmt { kind, span: node.span }))
    }

    // ---------------------------------------------------------------------
    // Expressions

    pub(crate) fn expr(&mut self, expr: ExprId, expect: Option<Ty>) -> TExprId {
        let file = self.file.clone();
        let node = &file.ast[expr];
        let span = node.span;
        let expect = expect.map(|t| self.norm(t));
        if let Some(&res) = self.res.names.get(&expr)
            && matches!(
                node.kind,
                ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType
            )
        {
            return self.res_value(expr, res, span);
        }
        match &node.kind {
            ExprKind::Lit(lit) => self.lit(*lit, expect, span, false),
            ExprKind::Name(_) | ExprKind::SelfType => self.error_expr(span),
            ExprKind::Path { base, name } => self.value_path(*base, *name, span),
            ExprKind::Paren(inner) => self.expr(*inner, expect),
            ExprKind::Field { base, name } => {
                let base = self.expr(*base, None);
                self.field(base, *name, span)
            }
            ExprKind::OptField { base, name } => {
                let (name, base) = (*name, *base);
                self.optional_chain(base, span, |this, temp| this.field(temp, name, span))
            }
            ExprKind::Call { callee, inferred, args } => self.call(*callee, inferred.as_deref(), args, span),
            ExprKind::Builtin { name, args } => self.builtin(*name, args, span, expect),
            ExprKind::Index { base, index } => self.index(*base, *index, span),
            ExprKind::Unwrap(inner) => {
                let inner_expect = expect.map(|t| self.mk(TyKind::Optional(t)));
                let value = self.expr(*inner, inner_expect);
                let ty = self.ty_of(value);
                let inner_ty = self.infer.var(self.lower.db);
                let optional = self.mk(TyKind::Optional(inner_ty));
                self.expect_ty(span, optional, ty);
                self.add(TExprKind::Unwrap(value), inner_ty, span)
            }
            ExprKind::StructLit { ty, fields } => self.struct_lit(*ty, fields, span, expect),
            ExprKind::EnumLit(name) => self.enum_lit(*name, span, expect),
            ExprKind::Array(elems) => {
                let elem_expect = expect.and_then(|t| match self.lower.db.ty(t) {
                    TyKind::Array(elem, _) => Some(*elem),
                    _ => None,
                });
                let elem_ty = elem_expect.unwrap_or_else(|| self.infer.var(self.lower.db));
                let values: Vec<TExprId> = elems.iter().map(|&e| self.expr_coerce(e, elem_ty)).collect();
                let len = Const::Int(super::Poly::constant(values.len() as i128));
                let ty = self.mk(TyKind::Array(elem_ty, len));
                self.add(TExprKind::Array(values), ty, span)
            }
            ExprKind::ArrayRepeat { elem, len } => {
                let elem_expect = expect.and_then(|t| match self.lower.db.ty(t) {
                    TyKind::Array(elem, _) => Some(*elem),
                    _ => None,
                });
                let elem_ty = elem_expect.unwrap_or_else(|| self.infer.var(self.lower.db));
                let value = self.expr_coerce(*elem, elem_ty);
                let int = default_int(self.lower.db);
                let count = self.lower.eval_const(*len, int);
                if let Const::Int(poly) = &count
                    && poly.as_constant().is_some_and(|v| v < 0)
                {
                    self.error(file.ast[*len].span, SemaErrorKind::NegativeLength);
                }
                self.require(elem_ty, self.core.copy, span);
                let ty = self.mk(TyKind::Array(elem_ty, count.clone()));
                self.add(TExprKind::ArrayRepeat { elem: value, count }, ty, span)
            }
            ExprKind::Unary { op, operand } => self.unary(*op, *operand, span, expect),
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, *lhs, *rhs, span, expect),
            ExprKind::Is { .. } => self.comptime_value(expr, span),
            ExprKind::Cast { expr: inner, ty } => self.cast(*inner, *ty, span),
            ExprKind::Catch { lhs, binding, handler } => self.catch(*lhs, *binding, *handler, span),
            ExprKind::Assign { lhs, rhs } => {
                let place = self.expr(*lhs, None);
                self.require_mutable_place(place, file.ast[*lhs].span);
                let ty = self.ty_of(place);
                let value = self.expr_coerce(*rhs, ty);
                let void = self.void();
                self.add(TExprKind::Assign { place, value }, void, span)
            }
            ExprKind::CompoundAssign { op, lhs, rhs } => {
                let place = self.expr(*lhs, None);
                self.require_mutable_place(place, file.ast[*lhs].span);
                let ty = self.ty_of(place);
                let value = self.operand_rhs(*op, ty, *rhs, span);
                let void = self.void();
                self.add(TExprKind::CompoundAssign { op: *op, place, value }, void, span)
            }
            ExprKind::Range { start, end, inclusive } => self.range(*start, *end, *inclusive, span, expect),
            ExprKind::Block(block) => self.block(block, expect, false),
            ExprKind::Unsafe(block) => self.block(block, expect, true),
            ExprKind::If { cond, then, otherwise } => self.if_expr(*cond, then, *otherwise, span, expect),
            ExprKind::Match { scrutinee, arms } => self.match_expr(*scrutinee, arms, span, expect),
            ExprKind::While { cond, body, .. } => self.while_expr(expr, *cond, body, span),
            ExprKind::For { pat, iter, body, .. } => self.for_expr(expr, *pat, *iter, body, span),
            ExprKind::Loop { body, .. } => {
                let void = self.void();
                let node_id = self.add(TExprKind::Pending, void, span);
                let break_ty = expect.unwrap_or_else(|| self.infer.var(self.lower.db));
                self.loops.push(LoopFrame {
                    ast: expr,
                    node: node_id,
                    break_ty: Some(break_ty),
                    broke: false,
                });
                let body = self.block(body, Some(void), false);
                let body = self.coerce(body, void, span);
                let frame = self.loops.pop().expect("pushed above");
                let ty = if frame.broke { break_ty } else { self.never() };
                self.thir.exprs[node_id.index()] = TExpr { kind: TExprKind::Loop { body }, ty, span };
                node_id
            }
            ExprKind::Break { value, .. } => self.break_expr(expr, *value, span),
            ExprKind::Continue { .. } => {
                let never = self.never();
                match self.loop_target(expr) {
                    Some(index) => {
                        let target = self.loops[index].node;
                        self.add(TExprKind::Continue { target }, never, span)
                    }
                    None => self.add(TExprKind::Error, never, span),
                }
            }
            ExprKind::Return(value) => {
                let never = self.never();
                let Some(ret) = self.ret else {
                    self.error(span, SemaErrorKind::ReturnOutsideFn);
                    return self.add(TExprKind::Error, never, span);
                };
                let value = match value {
                    Some(value) => Some(self.expr_coerce(*value, ret)),
                    None => {
                        let void = self.void();
                        self.expect_ty(span, ret, void);
                        None
                    }
                };
                self.add(TExprKind::Return(value), never, span)
            }
            ExprKind::Closure { params, ret, body } => self.closure(expr, params, *ret, *body, span, expect),
            ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::EnumType { .. }
            | ExprKind::TypeType { .. } => {
                self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                self.error_expr(span)
            }
            ExprKind::Error => self.error_expr(span),
        }
    }

    pub(crate) fn lit(&mut self, lit: Lit, expect: Option<Ty>, span: Span, negate: bool) -> TExprId {
        let (value, ty) = match lit {
            Lit::Int(value) => {
                let ty = match expect.map(|t| self.lower.db.ty(t).clone()) {
                    Some(TyKind::Int(_) | TyKind::Infer(InferTy::Int(_))) => expect.expect("checked"),
                    _ => self.infer.int_var(self.lower.db),
                };
                let value = i128::from(value);
                (TLit::Int(if negate { -value } else { value }), ty)
            }
            Lit::Float(bits) => {
                let ty = match expect.map(|t| self.lower.db.ty(t).clone()) {
                    Some(TyKind::Float(_) | TyKind::Infer(InferTy::Float(_))) => expect.expect("checked"),
                    _ => self.infer.float_var(self.lower.db),
                };
                let bits = if negate { (-f64::from_bits(bits)).to_bits() } else { bits };
                (TLit::Float(bits), ty)
            }
            Lit::Str(symbol) => {
                let str_ty = self.mk(TyKind::Str);
                (TLit::Str(symbol), self.mk(TyKind::Ref(str_ty)))
            }
            Lit::Char(c) => (TLit::Char(c), self.mk(TyKind::Char)),
            Lit::Bool(b) => (TLit::Bool(b), self.mk(TyKind::Bool)),
            Lit::Null => {
                let ty = match expect.map(|t| self.lower.db.ty(t).clone()) {
                    Some(TyKind::Optional(_)) => expect.expect("checked"),
                    _ => {
                        let inner = self.infer.var(self.lower.db);
                        self.mk(TyKind::Optional(inner))
                    }
                };
                (TLit::Null, ty)
            }
        };
        let id = self.add(TExprKind::Lit(value), ty, span);
        if matches!(value, TLit::Int(_) | TLit::Float(_)) {
            self.literals.push(id);
        }
        id
    }

    /// A name or path that name resolution resolved, in value position.
    fn res_value(&mut self, expr: ExprId, res: Res, span: Span) -> TExprId {
        match res {
            Res::Local(local) => {
                let ty = self.thir.locals[local.index()].ty;
                let resolved = self.norm(ty);
                if matches!(self.db().ty(resolved), TyKind::Type(_)) {
                    self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                    return self.error_expr(span);
                }
                self.add(TExprKind::Local(local), ty, span)
            }
            Res::Def(def) => self.def_value(def, None, span),
            Res::Generic { .. } => self.comptime_value(expr, span),
            Res::SelfType(_) | Res::Builtin(_) => {
                self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                self.error_expr(span)
            }
        }
    }

    /// A definition used as a value: a function, constant or global.
    fn def_value(&mut self, def: DefId, impl_self: Option<Ty>, span: Span) -> TExprId {
        let kind = self.db().def(def).kind;
        match kind {
            DefKind::Fn => {
                let inst = self.inst_fn(def, impl_self, span);
                self.fn_value(inst, span)
            }
            DefKind::Const | DefKind::Global => {
                let ty = match value_ty(self.lower.db, def) {
                    Ok(ty) => ty,
                    Err(()) => {
                        let name = self.db().def_name(def);
                        self.error(span, SemaErrorKind::ConstCycle { name });
                        self.db().error_ty()
                    }
                };
                if kind == DefKind::Global {
                    return self.add(TExprKind::Global(def), ty, span);
                }
                let mut generics = Vec::new();
                let mut ty = ty;
                if let Some(parent) = self.db().def(def).parent
                    && self.db().def(parent).kind == DefKind::Impl
                {
                    let mut subst = Subst::default();
                    generics = self.extend_fresh(parent, &mut subst);
                    let header = self.db().impl_header(parent);
                    let self_ty = self.db().subst_ty(header.self_ty, &subst);
                    if let Some(target) = impl_self {
                        self.unify(self_ty, target);
                    }
                    ty = self.db().subst_ty(ty, &subst);
                }
                if matches!(self.db().ty(ty), TyKind::Type(_)) {
                    self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                    return self.error_expr(span);
                }
                self.add(TExprKind::Const { def, generics }, ty, span)
            }
            _ => {
                let what = match kind {
                    DefKind::Module => "a module",
                    DefKind::Trait => "a trait",
                    _ => "a type",
                };
                self.error(span, SemaErrorKind::NotAValue { what: what.to_string() });
                self.error_expr(span)
            }
        }
    }

    fn fn_value(&mut self, inst: FnInst, span: Span) -> TExprId {
        if inst.sig.params.iter().any(|p| p.comptime) {
            let what = "a function with comptime parameters".to_string();
            self.error(span, SemaErrorKind::NotAValue { what });
            return self.error_expr(span);
        }
        let params: Vec<Ty> = inst
            .sig
            .params
            .iter()
            .map(|p| self.lower.db.subst_ty(p.ty, &inst.subst))
            .collect();
        let ret = self.db().subst_ty(inst.sig.ret, &inst.subst);
        let ty = self.mk(TyKind::Fn { params, ret });
        match inst.callee {
            Callee::Fn { def, generics, .. } => self.add(TExprKind::FnItem { def, generics }, ty, span),
            _ => {
                let what = "a trait method".to_string();
                self.error(span, SemaErrorKind::NotAValue { what });
                self.error_expr(span)
            }
        }
    }

    /// An expression evaluated at compile time, such as a const generic
    /// parameter or an `is` test.
    fn comptime_value(&mut self, expr: ExprId, span: Span) -> TExprId {
        if let ExprKind::Is { lhs, rhs } = self.file.ast[expr].kind {
            let ty = self.lower.expect_type(lhs);
            let bool_ty = self.mk(TyKind::Bool);
            let Some(bounds) = self.lower.constraint(rhs) else {
                return self.add(TExprKind::Error, bool_ty, span);
            };
            let mut all = true;
            for bound in bounds {
                let saved = self.infer.clone();
                let saved_obligations = self.obligations.len();
                match self.prove(ty, &bound, span) {
                    Proof::Yes => {}
                    Proof::No if !self.generic(ty) => all = false,
                    _ => {
                        self.infer = saved;
                        self.obligations.truncate(saved_obligations);
                        let what = "an `is` test on a generic type".to_string();
                        self.error(span, SemaErrorKind::NeedsInterpreter { what });
                        return self.add(TExprKind::Error, bool_ty, span);
                    }
                }
            }
            return self.add(TExprKind::Lit(TLit::Bool(all)), bool_ty, span);
        }
        match self.lower.eval(expr) {
            Level::Const(value, const_ty) => {
                let ty = match const_ty {
                    ConstTy::Int(Some(int)) => self.mk(TyKind::Int(int)),
                    ConstTy::Int(None) => self.infer.int_var(self.lower.db),
                    ConstTy::Bool => self.mk(TyKind::Bool),
                    ConstTy::Char => self.mk(TyKind::Char),
                    ConstTy::Enum(def) => self.mk(TyKind::Adt { def, args: Vec::new() }),
                };
                self.add(TExprKind::ComptimeValue(value), ty, span)
            }
            Level::Error => self.error_expr(span),
            _ => {
                self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                self.error_expr(span)
            }
        }
    }

    /// Whether `ty` mentions a type parameter, so a failed proof may still
    /// succeed for some instantiation.
    fn generic(&mut self, ty: Ty) -> bool {
        struct Finder {
            found: bool,
        }
        impl TyFolder for Finder {
            fn ty(&mut self, db: &mut Db, ty: Ty) -> Option<Ty> {
                if matches!(
                    db.ty(ty),
                    TyKind::Param(_) | TyKind::TraitSelf(_) | TyKind::Projection { .. }
                ) {
                    self.found = true;
                }
                None
            }
        }
        let mut finder = Finder { found: false };
        self.db().fold_ty(ty, &mut finder);
        finder.found
    }

    /// `base::name` in value position, where `base` is a type or trait.
    fn value_path(&mut self, base: ExprId, name: Ident, span: Span) -> TExprId {
        match self.lower.eval(base) {
            Level::Type(ty) => self.type_member(ty, name, span),
            Level::Ctor(def) => {
                let args = self.fresh_args(def);
                let ty = self.mk(TyKind::Adt { def, args });
                self.type_member(ty, name, span)
            }
            Level::Trait(trait_def) => self.trait_member(trait_def, None, name, span),
            Level::TraitRef(trait_ref) => self.trait_member(trait_ref.def, Some(trait_ref.args), name, span),
            Level::Error => self.error_expr(span),
            _ => {
                let what = format!("`{}`", self.db().name(name.name));
                self.error(span, SemaErrorKind::NotAValue { what });
                self.error_expr(span)
            }
        }
    }

    pub(crate) fn fresh_args(&mut self, def: DefId) -> Vec<GenericArg> {
        let mut subst = Subst::default();
        self.extend_fresh(def, &mut subst)
    }

    /// A function or constant reached through a type: an enum variant, an
    /// item of an inherent impl, or a method of a trait the type implements.
    fn type_member(&mut self, ty: Ty, name: Ident, span: Span) -> TExprId {
        let ty = self.norm(ty);
        if let TyKind::Adt { def, .. } = self.db().ty(ty).clone() {
            if self.db().def(def).kind == DefKind::Enum {
                let adt = self.db().adt(def);
                return match adt.variants.iter().find(|v| v.name == name.name) {
                    Some(variant) => self.add(TExprKind::EnumValue(variant.value), ty, span),
                    None => {
                        let (name, ty) = (self.db().name(name.name).to_string(), self.db().def_name(def));
                        self.error(span, SemaErrorKind::NoSuchVariant { name, ty });
                        self.error_expr(span)
                    }
                };
            }
            let impls = self.db().inherent_impls(def);
            for &imp in impls.iter() {
                if let Some(member) = self.member_named(imp, name.name) {
                    return self.def_value(member, Some(ty), span);
                }
            }
        }
        if let TyKind::Enum { variants, .. } = self.db().ty(ty).clone()
            && let Some(&(_, value)) = variants.iter().find(|(n, _)| *n == name.name)
        {
            return self.add(TExprKind::EnumValue(value), ty, span);
        }
        let traits = self.traits_in_scope(ty);
        let mut found = Vec::new();
        for trait_def in traits {
            let info = self.db().trait_def(trait_def);
            if info.methods.iter().any(|(n, _)| *n == name.name) {
                let args = self.fresh_args(trait_def);
                let trait_ref = TraitRef { def: trait_def, args, bindings: Vec::new() };
                let saved = self.infer.clone();
                let saved_obligations = self.obligations.len();
                let proof = self.prove(ty, &trait_ref, span);
                self.infer = saved;
                self.obligations.truncate(saved_obligations);
                if proof != Proof::No {
                    found.push(trait_def);
                }
            }
        }
        match found.as_slice() {
            [trait_def] => {
                let trait_def = *trait_def;
                let method = self.trait_method(trait_def, name.name).expect("found above");
                let inst = self.inst_trait_method(trait_def, method, ty, None, span);
                self.fn_value(inst, span)
            }
            [] => {
                let (name, ty) = (self.db().name(name.name).to_string(), self.show(ty));
                self.error(span, SemaErrorKind::NoMember { name, ty });
                self.error_expr(span)
            }
            _ => {
                let name = self.db().name(name.name).to_string();
                self.error(span, SemaErrorKind::AmbiguousMethod { name });
                self.error_expr(span)
            }
        }
    }

    fn trait_member(&mut self, trait_def: DefId, args: Option<Vec<GenericArg>>, name: Ident, span: Span) -> TExprId {
        match self.trait_method(trait_def, name.name) {
            Some(method) => {
                let self_ty = self.infer.var(self.lower.db);
                let inst = self.inst_trait_method(trait_def, method, self_ty, args, span);
                self.fn_value(inst, span)
            }
            None => {
                let (name, ty) = (self.db().name(name.name).to_string(), self.db().def_name(trait_def));
                self.error(span, SemaErrorKind::NoMember { name, ty });
                self.error_expr(span)
            }
        }
    }

    fn trait_method(&mut self, trait_def: DefId, name: Symbol) -> Option<DefId> {
        self.db()
            .trait_def(trait_def)
            .methods
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, m)| *m)
    }

    fn member_named(&mut self, owner: DefId, name: Symbol) -> Option<DefId> {
        let package = self.db().def(owner).package;
        let items = self.db().package_items(package);
        items.defs.iter().copied().find(|&d| {
            let data = self.lower.db.def(d);
            data.parent == Some(owner) && data.name == Some(name)
        })
    }

    /// Every trait whose methods `x.f()` may find on a value of type `ty`:
    /// traits named in the enclosing scopes and the prelude, those bounding
    /// type parameters, and those of a trait object.
    pub(crate) fn traits_in_scope(&mut self, ty: Ty) -> Vec<DefId> {
        let mut out: Vec<DefId> = Vec::new();
        let push = |out: &mut Vec<DefId>, def: DefId| {
            if !out.contains(&def) {
                out.push(def);
            }
        };
        for def in self.scope_defs() {
            if self.db().def(def).kind == DefKind::Trait {
                push(&mut out, def);
            }
        }
        for (_, trait_ref) in self.env.clone() {
            push(&mut out, trait_ref.def);
        }
        let ty = self.norm(ty);
        let mut current = Some(ty);
        while let Some(t) = current {
            current = None;
            match self.db().ty(t).clone() {
                TyKind::Dyn(bounds) => {
                    let mut env: Vec<(Ty, TraitRef)> = bounds.into_iter().map(|b| (t, b)).collect();
                    super::solve::elaborate(self.lower.db, &mut env);
                    for (_, b) in env {
                        push(&mut out, b.def);
                    }
                }
                TyKind::Owned(inner) | TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => {
                    current = Some(self.norm(inner));
                }
                _ => {}
            }
        }
        out
    }

    /// Every definition visible by name from the body, innermost first: the
    /// blocks being checked, the blocks around the definition, its module,
    /// then the prelude.
    fn scope_defs(&mut self) -> Vec<DefId> {
        let mut out = Vec::new();
        for &scope in self.blocks.iter().rev() {
            out.extend(self.lower.db.block_scope(scope).items.values().copied());
        }
        let def = self.lower.def;
        let data = self.db().def(def).clone();
        let mut scope = data.scope;
        loop {
            match scope {
                ItemScope::Block(block) => {
                    let block = self.lower.db.block_scope(block).clone();
                    out.extend(block.items.values().copied());
                    scope = block.parent;
                }
                ItemScope::Module(module) => {
                    let map = self.db().def_map(data.package);
                    if let Some(names) = map.modules.get(&module) {
                        out.extend(names.names.values().map(|b| b.def));
                    }
                    break;
                }
            }
        }
        let core = self.db().core_package();
        if data.package != core {
            let root = self.db().package_items(core).root;
            let map = self.db().def_map(core);
            if let Some(names) = map.modules.get(&root) {
                out.extend(names.names.values().filter(|b| b.vis == Visibility::Pub).map(|b| b.def));
            }
        }
        out
    }

    /// The function a bare name finds from the body, if it is one.
    fn scope_fn(&mut self, name: Symbol) -> Option<DefId> {
        let defs = self.scope_defs();
        defs.into_iter()
            .find(|&d| self.lower.db.def(d).name == Some(name))
            .filter(|&d| self.lower.db.def(d).kind == DefKind::Fn)
    }

    // ---------------------------------------------------------------------
    // Function instantiation and calls

    /// Instantiates a free function or an impl function with fresh variables
    /// for its own and its impl's parameters. `impl_self` is unified with the
    /// impl's self type.
    pub(crate) fn inst_fn(&mut self, def: DefId, impl_self: Option<Ty>, span: Span) -> FnInst {
        let mut subst = Subst::default();
        let mut generics = Vec::new();
        if let Some(parent) = self.db().def(def).parent {
            match self.db().def(parent).kind {
                DefKind::Impl => {
                    generics.extend(self.extend_fresh(parent, &mut subst));
                    let header = self.db().impl_header(parent);
                    let self_ty = self.db().subst_ty(header.self_ty, &subst);
                    if let Some(target) = impl_self {
                        self.unify(self_ty, target);
                    }
                    self.require_generics(parent, &subst, span);
                }
                DefKind::Trait => {
                    let method = def;
                    let self_ty = impl_self.unwrap_or_else(|| self.infer.var(self.lower.db));
                    return self.inst_trait_method(parent, method, self_ty, None, span);
                }
                _ => {}
            }
        }
        generics.extend(self.extend_fresh(def, &mut subst));
        self.require_generics(def, &subst, span);
        let sig = self.db().fn_sig(def);
        FnInst {
            def,
            callee: Callee::Fn { def, generics, comptime: Vec::new() },
            subst,
            sig,
        }
    }

    pub(crate) fn inst_trait_method(
        &mut self,
        trait_def: DefId,
        method: DefId,
        self_ty: Ty,
        args: Option<Vec<GenericArg>>,
        span: Span,
    ) -> FnInst {
        let mut subst = Subst {
            trait_self: Some((trait_def, self_ty)),
            ..Subst::default()
        };
        let args = match args {
            Some(args) => {
                for (index, arg) in args.iter().enumerate() {
                    subst
                        .vars
                        .insert(ConstVar::Generic { owner: trait_def, index: index as u32 }, arg.clone());
                }
                args
            }
            None => self.extend_fresh(trait_def, &mut subst),
        };
        let generics = self.extend_fresh(method, &mut subst);
        self.require_generics(method, &subst, span);
        let trait_ref = TraitRef { def: trait_def, args, bindings: Vec::new() };
        self.obligation(self_ty, trait_ref.clone(), span);
        let sig = self.db().fn_sig(method);
        FnInst {
            def: method,
            callee: Callee::Trait {
                trait_ref,
                self_ty,
                method,
                generics,
                comptime: Vec::new(),
            },
            subst,
            sig,
        }
    }

    /// Applies explicit `<...>` arguments to the instantiated function's own
    /// parameters.
    fn apply_inferred(&mut self, inst: &FnInst, inferred: &[ExprId], span: Span) {
        let generics = self.db().generics(inst.def);
        if generics.params.len() != inferred.len() {
            let name = self.db().def_name(inst.def);
            let kind = SemaErrorKind::WrongArgCount {
                name,
                expected: generics.params.len(),
                found: inferred.len(),
            };
            self.error(span, kind);
        }
        for (index, (param, &arg)) in generics.params.iter().zip(inferred).enumerate() {
            let var = ConstVar::Generic { owner: inst.def, index: index as u32 };
            match (&param.kind, inst.subst.vars.get(&var).cloned()) {
                (ParamKind::Type(_), Some(GenericArg::Type(fresh))) => {
                    let ty = self.lower.expect_type(arg);
                    self.unify(fresh, ty);
                }
                (ParamKind::Const(ty), Some(GenericArg::Const(fresh))) => {
                    let value = self.lower.eval_const(arg, *ty);
                    self.infer.unify_const(&fresh, &value);
                }
                _ => {}
            }
        }
    }

    /// Checks the arguments of a call to an instantiated function and builds
    /// the call. `receiver` is the already-adjusted first argument of a method
    /// call.
    fn call_inst(
        &mut self,
        mut inst: FnInst,
        receiver: Option<TExprId>,
        inferred: Option<&[ExprId]>,
        args: &[ExprId],
        span: Span,
    ) -> TExprId {
        if let Some(inferred) = inferred {
            self.apply_inferred(&inst, inferred, span);
        }
        let offset = usize::from(receiver.is_some());
        let expected = inst.sig.params.len();
        if expected != (args.len() + offset) {
            let kind = SemaErrorKind::ArgCount { expected: expected - offset, found: args.len() };
            self.error(span, kind);
        }
        let mut values = Vec::new();
        if let Some(receiver) = receiver {
            values.push(receiver);
        }
        let mut comptime = Vec::new();
        for (index, param) in inst.sig.params.iter().enumerate().skip(offset) {
            let Some(&arg) = args.get(index - offset) else {
                break;
            };
            let param_ty = self.db().subst_ty(param.ty, &inst.subst);
            if param.comptime {
                let arg_span = self.file.ast[arg].span;
                let value = match self.db().ty(param_ty).clone() {
                    TyKind::Type(bounds) => {
                        let ty = self.lower.expect_type(arg);
                        for bound in bounds {
                            self.obligation(ty, bound, arg_span);
                        }
                        Some(GenericArg::Type(ty))
                    }
                    _ if const_param_ty(self.lower.db, param_ty).is_some() => {
                        Some(GenericArg::Const(self.lower.eval_const(arg, param_ty)))
                    }
                    _ => {
                        let what = format!("a comptime argument of type `{}`", self.show(param_ty));
                        self.error(arg_span, SemaErrorKind::NeedsInterpreter { what });
                        None
                    }
                };
                if let Some(value) = value {
                    inst.subst
                        .vars
                        .insert(ConstVar::Param { owner: inst.def, index: index as u32 }, value.clone());
                    comptime.push((index as u32, value));
                }
                continue;
            }
            values.push(self.expr_coerce(arg, param_ty));
        }
        for &extra in args.iter().skip(expected.saturating_sub(offset)) {
            self.expr(extra, None);
        }
        let ret = self.db().subst_ty(inst.sig.ret, &inst.subst);
        let callee = match inst.callee {
            Callee::Fn { def, generics, .. } => Callee::Fn { def, generics, comptime },
            Callee::Trait { trait_ref, self_ty, method, generics, .. } => {
                Callee::Trait { trait_ref, self_ty, method, generics, comptime }
            }
            Callee::Value(e) => Callee::Value(e),
        };
        self.add(TExprKind::Call { callee, args: values }, ret, span)
    }

    fn call(&mut self, callee: ExprId, inferred: Option<&[ExprId]>, args: &[ExprId], span: Span) -> TExprId {
        let file = self.file.clone();
        match &file.ast[callee].kind {
            ExprKind::Field { base, name: FieldName::Named(name) } => {
                let receiver = self.expr(*base, None);
                return self.method_call(receiver, *name, inferred, args, span);
            }
            ExprKind::OptField { base, name: FieldName::Named(name) } => {
                let name = *name;
                let base = *base;
                let args = args.to_vec();
                let inferred = inferred.map(|i| i.to_vec());
                return self.optional_chain(base, span, move |this, temp| {
                    this.method_call(temp, name, inferred.as_deref(), &args, span)
                });
            }
            _ => {}
        }
        // A direct call of a function item.
        let target = match self.res.names.get(&callee).copied() {
            Some(Res::Def(def)) if self.db().def(def).kind == DefKind::Fn => Some((def, None)),
            Some(Res::Def(def))
                if matches!(
                    self.db().def(def).kind,
                    DefKind::Struct | DefKind::Union | DefKind::Enum
                ) =>
            {
                self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                return self.error_expr(span);
            }
            None => match &file.ast[callee].kind {
                ExprKind::Path { base, name } => match self.path_fn(*base, *name, span) {
                    PathFn::Inst(inst) => return self.call_inst(*inst, None, inferred, args, span),
                    PathFn::Value => None,
                    PathFn::Error => {
                        for &arg in args {
                            self.expr(arg, None);
                        }
                        return self.error_expr(span);
                    }
                },
                _ => None,
            },
            _ => None,
        };
        if let Some((def, impl_self)) = target {
            let inst = self.inst_fn(def, impl_self, span);
            return self.call_inst(inst, None, inferred, args, span);
        }
        let value = self.expr(callee, None);
        self.call_value(value, args, span)
    }

    /// Calls a value of function type, or one that implements `Call`.
    fn call_value(&mut self, value: TExprId, args: &[ExprId], span: Span) -> TExprId {
        let ty = self.ty_of(value);
        let ty = self.norm(ty);
        let signature = match self.db().ty(ty).clone() {
            TyKind::Fn { params, ret } | TyKind::Closure { params, ret, .. } => Some((params, ret)),
            TyKind::Param(_) | TyKind::TraitSelf(_) => self.env_call_signature(ty),
            TyKind::Error => {
                for &arg in args {
                    self.expr(arg, None);
                }
                return self.error_expr(span);
            }
            _ => None,
        };
        let (params, ret) = match signature {
            Some(sig) => sig,
            None => {
                let Some(call) = self.core.call else {
                    return self.error_expr(span);
                };
                if matches!(self.db().ty(ty), TyKind::Infer(_)) || !self.callable_somehow(ty, call) {
                    let shown = self.show(ty);
                    self.error(span, SemaErrorKind::NotCallable { ty: shown });
                    for &arg in args {
                        self.expr(arg, None);
                    }
                    return self.error_expr(span);
                }
                let params: Vec<Ty> = args.iter().map(|_| self.infer.var(self.lower.db)).collect();
                let ret = self.infer.var(self.lower.db);
                let fields = params.iter().map(|&p| FieldTy { name: None, ty: p }).collect();
                let args_ty = self.mk(TyKind::Struct(fields));
                let output = self.db().interner.intern("Output");
                let trait_ref = TraitRef {
                    def: call,
                    args: vec![GenericArg::Type(args_ty)],
                    bindings: vec![(output, ret)],
                };
                self.obligation(ty, trait_ref, span);
                (params, ret)
            }
        };
        if params.len() != args.len() {
            self.error(
                span,
                SemaErrorKind::ArgCount { expected: params.len(), found: args.len() },
            );
        }
        let mut values = Vec::new();
        for (index, &arg) in args.iter().enumerate() {
            match params.get(index) {
                Some(&param) => values.push(self.expr_coerce(arg, param)),
                None => {
                    self.expr(arg, None);
                }
            }
        }
        self.add(
            TExprKind::Call { callee: Callee::Value(value), args: values },
            ret,
            span,
        )
    }

    /// Whether any impl of `Call` could cover `ty`.
    fn callable_somehow(&mut self, ty: Ty, call: DefId) -> bool {
        let impls = self.db().trait_impls(call);
        let head_matches = impls.impls.iter().any(|&imp| {
            let header = self.lower.db.impl_header(imp);
            std::mem::discriminant(self.lower.db.ty(header.self_ty)) == std::mem::discriminant(self.lower.db.ty(ty))
        });
        head_matches || matches!(self.db().ty(ty), TyKind::Dyn(_) | TyKind::Projection { .. })
    }

    /// The parameter and return types of a `Call` bound on `ty` in the
    /// environment.
    fn env_call_signature(&mut self, ty: Ty) -> Option<(Vec<Ty>, Ty)> {
        let call = self.core.call?;
        let output = self.db().interner.intern("Output");
        for (ety, trait_ref) in self.env.clone() {
            if ety != ty || trait_ref.def != call {
                continue;
            }
            let Some(GenericArg::Type(args)) = trait_ref.args.first() else {
                continue;
            };
            let TyKind::Struct(fields) = self.db().ty(*args).clone() else {
                continue;
            };
            let ret = trait_ref.bindings.iter().find(|(n, _)| *n == output).map(|(_, t)| *t)?;
            return Some((fields.iter().map(|f| f.ty).collect(), ret));
        }
        None
    }

    /// The function a `base::name` callee names, if it is one.
    fn path_fn(&mut self, base: ExprId, name: Ident, span: Span) -> PathFn {
        let level = self.lower.eval(base);
        let ty = match level {
            Level::Type(ty) => ty,
            Level::Ctor(def) => {
                let args = self.fresh_args(def);
                self.mk(TyKind::Adt { def, args })
            }
            Level::Trait(trait_def) => {
                return match self.trait_method(trait_def, name.name) {
                    Some(method) => {
                        let self_ty = self.infer.var(self.lower.db);
                        PathFn::Inst(Box::new(self.inst_trait_method(trait_def, method, self_ty, None, span)))
                    }
                    None => {
                        let (name, ty) = (self.db().name(name.name).to_string(), self.db().def_name(trait_def));
                        self.error(span, SemaErrorKind::NoMember { name, ty });
                        PathFn::Error
                    }
                };
            }
            Level::TraitRef(trait_ref) => {
                return match self.trait_method(trait_ref.def, name.name) {
                    Some(method) => {
                        let self_ty = self.infer.var(self.lower.db);
                        PathFn::Inst(Box::new(self.inst_trait_method(
                            trait_ref.def,
                            method,
                            self_ty,
                            Some(trait_ref.args),
                            span,
                        )))
                    }
                    None => {
                        let (name, ty) = (self.db().name(name.name).to_string(), self.db().def_name(trait_ref.def));
                        self.error(span, SemaErrorKind::NoMember { name, ty });
                        PathFn::Error
                    }
                };
            }
            Level::Error => return PathFn::Error,
            _ => return PathFn::Value,
        };
        let ty = self.norm(ty);
        if let TyKind::Adt { def, .. } = self.db().ty(ty).clone() {
            let impls = self.db().inherent_impls(def);
            for &imp in impls.iter() {
                if let Some(member) = self.member_named(imp, name.name)
                    && self.db().def(member).kind == DefKind::Fn
                {
                    return PathFn::Inst(Box::new(self.inst_fn(member, Some(ty), span)));
                }
            }
        }
        let traits = self.traits_in_scope(ty);
        let mut found = Vec::new();
        for trait_def in traits {
            if let Some(method) = self.trait_method(trait_def, name.name) {
                let args = self.fresh_args(trait_def);
                let trait_ref = TraitRef { def: trait_def, args, bindings: Vec::new() };
                let saved = self.infer.clone();
                let saved_obligations = self.obligations.len();
                let proof = self.prove(ty, &trait_ref, span);
                self.infer = saved;
                self.obligations.truncate(saved_obligations);
                if proof != Proof::No {
                    found.push((trait_def, method));
                }
            }
        }
        match found.as_slice() {
            [(trait_def, method)] => {
                let (trait_def, method) = (*trait_def, *method);
                PathFn::Inst(Box::new(self.inst_trait_method(trait_def, method, ty, None, span)))
            }
            [] => PathFn::Value,
            _ => {
                let name = self.db().name(name.name).to_string();
                self.error(span, SemaErrorKind::AmbiguousMethod { name });
                PathFn::Error
            }
        }
    }

    // ---------------------------------------------------------------------
    // Method calls

    /// The receiver types reached by dereferencing through owners and
    /// references, starting with the receiver's own type.
    fn deref_chain(&mut self, receiver: TExprId) -> Vec<Ty> {
        let mut out = Vec::new();
        let mut ty = self.ty_of(receiver);
        for _ in 0..8 {
            let t = self.norm(ty);
            out.push(t);
            match self.db().ty(t).clone() {
                TyKind::Owned(inner) | TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => {
                    ty = inner;
                }
                _ => break,
            }
        }
        out
    }

    /// How a receiver at dereference step `step` is passed to a first
    /// parameter of type `param`: by value, or by automatic reference.
    fn receiver_fits(&mut self, step_ty: Ty, param: Ty) -> Option<Option<bool>> {
        if self.try_unify_checked(step_ty, param) {
            return Some(None);
        }
        let param = self.norm(param);
        match self.db().ty(param).clone() {
            TyKind::Ref(inner) if self.try_unify_checked(step_ty, inner) => Some(Some(false)),
            TyKind::RefMut(inner) if self.try_unify_checked(step_ty, inner) => Some(Some(true)),
            _ => None,
        }
    }

    /// Builds the receiver argument: `steps` dereferences, then a reference
    /// if `by_ref` asks for one.
    fn adjust_receiver(&mut self, receiver: TExprId, steps: usize, by_ref: Option<bool>, span: Span) -> TExprId {
        let mut value = receiver;
        for _ in 0..steps {
            value = self.deref_once(value).expect("the chain had a pointer here");
        }
        match by_ref {
            None => value,
            Some(mutable) => self.reference(value, mutable, span),
        }
    }

    fn method_call(
        &mut self,
        receiver: TExprId,
        name: Ident,
        inferred: Option<&[ExprId]>,
        args: &[ExprId],
        span: Span,
    ) -> TExprId {
        let chain = self.deref_chain(receiver);
        if chain
            .first()
            .is_some_and(|&t| matches!(self.lower.db.ty(t), TyKind::Infer(InferTy::Var(_))))
        {
            self.error(
                span,
                SemaErrorKind::CannotInfer { what: "the receiver's type".to_string() },
            );
            for &arg in args {
                self.expr(arg, None);
            }
            return self.error_expr(span);
        }
        if chain.iter().any(|&t| matches!(self.lower.db.ty(t), TyKind::Error)) {
            for &arg in args {
                self.expr(arg, None);
            }
            return self.error_expr(span);
        }
        // Tier 1: inherent impls of the receiver's type.
        for (step, &step_ty) in chain.iter().enumerate() {
            let TyKind::Adt { def, .. } = self.db().ty(step_ty).clone() else {
                continue;
            };
            let impls = self.db().inherent_impls(def);
            let mut candidates = Vec::new();
            for &imp in impls.iter() {
                if let Some(member) = self.member_named(imp, name.name)
                    && self.db().def(member).kind == DefKind::Fn
                {
                    candidates.push(member);
                }
            }
            if let Some(&member) = candidates.first() {
                if candidates.len() > 1 {
                    let name = self.db().name(name.name).to_string();
                    self.error(span, SemaErrorKind::AmbiguousMethod { name });
                }
                let inst = self.inst_fn(member, Some(step_ty), span);
                return self.finish_method(inst, receiver, step, step_ty, inferred, args, span);
            }
        }
        // Tier 2: traits in scope that the receiver's type implements.
        let traits = self.traits_in_scope(chain[0]);
        for (step, &step_ty) in chain.iter().enumerate() {
            let mut found = Vec::new();
            for &trait_def in &traits {
                let Some(method) = self.trait_method(trait_def, name.name) else {
                    continue;
                };
                let saved = self.infer.clone();
                let saved_obligations = self.obligations.len();
                let args_fresh = self.fresh_args(trait_def);
                let trait_ref = TraitRef {
                    def: trait_def,
                    args: args_fresh,
                    bindings: Vec::new(),
                };
                let proof = self.prove(step_ty, &trait_ref, span);
                self.infer = saved;
                self.obligations.truncate(saved_obligations);
                if proof != Proof::No {
                    found.push((trait_def, method));
                }
            }
            if let Some(&(trait_def, method)) = found.first() {
                if found.len() > 1 {
                    let name = self.db().name(name.name).to_string();
                    self.error(span, SemaErrorKind::AmbiguousMethod { name });
                }
                let inst = self.inst_trait_method(trait_def, method, step_ty, None, span);
                return self.finish_method(inst, receiver, step, step_ty, inferred, args, span);
            }
        }
        // Tier 3: a free function in scope whose first parameter accepts the
        // receiver.
        if let Some(def) = self.scope_fn(name.name)
            && self
                .db()
                .def(def)
                .parent
                .is_none_or(|p| self.lower.db.def(p).kind == DefKind::Module)
        {
            let sig = self.db().fn_sig(def);
            if !sig.params.is_empty() {
                for (step, &step_ty) in chain.iter().enumerate() {
                    let saved = self.infer.clone();
                    let saved_obligations = self.obligations.len();
                    let inst = self.inst_fn(def, None, span);
                    let first = self.db().subst_ty(inst.sig.params[0].ty, &inst.subst);
                    let fits = self.receiver_fits(step_ty, first).is_some();
                    self.infer = saved;
                    self.obligations.truncate(saved_obligations);
                    if fits {
                        let inst = self.inst_fn(def, None, span);
                        return self.finish_method(inst, receiver, step, step_ty, inferred, args, span);
                    }
                }
            }
        }
        let shown = self.show(chain[0]);
        let name = self.db().name(name.name).to_string();
        self.error(span, SemaErrorKind::NoMethod { name, ty: shown });
        for &arg in args {
            self.expr(arg, None);
        }
        self.error_expr(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_method(
        &mut self,
        inst: FnInst,
        receiver: TExprId,
        step: usize,
        step_ty: Ty,
        inferred: Option<&[ExprId]>,
        args: &[ExprId],
        span: Span,
    ) -> TExprId {
        let Some(first) = inst.sig.params.first() else {
            let name = self.db().def_name(inst.def);
            self.error(span, SemaErrorKind::NoMethod { name, ty: "a value".to_string() });
            return self.error_expr(span);
        };
        let first = self.db().subst_ty(first.ty, &inst.subst);
        let by_ref = match self.receiver_fits(step_ty, first) {
            Some(by_ref) => by_ref,
            None => {
                self.mismatch(span, first, step_ty);
                None
            }
        };
        let receiver = self.adjust_receiver(receiver, step, by_ref, span);
        self.call_inst(inst, Some(receiver), inferred, args, span)
    }

    // ---------------------------------------------------------------------
    // Fields, indexing and optionals

    fn field(&mut self, base: TExprId, name: FieldName, span: Span) -> TExprId {
        let mut value = base;
        for _ in 0..8 {
            let ty = self.ty_of(value);
            let ty = self.norm(ty);
            if let Some(found) = self.field_of(value, ty, name, span) {
                return found;
            }
            match self.deref_once(value) {
                Some(inner) => value = inner,
                None => break,
            }
        }
        let ty = self.ty_of(base);
        if !matches!(self.db().ty(ty), TyKind::Error) {
            let shown = self.show(ty);
            let name = match name {
                FieldName::Named(ident) => self.db().name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            let shallow = self.infer.shallow(self.lower.db, ty);
            if matches!(self.db().ty(shallow), TyKind::Infer(_)) {
                self.error(
                    span,
                    SemaErrorKind::CannotInfer { what: "the type of this value".to_string() },
                );
            } else {
                self.error(span, SemaErrorKind::UnknownField { name, ty: shown });
            }
        }
        self.error_expr(span)
    }

    /// The field `name` of a value of type `ty`, without dereferencing.
    fn field_of(&mut self, base: TExprId, ty: Ty, name: FieldName, span: Span) -> Option<TExprId> {
        let (fields, is_union, owner) = self.fields_of(ty)?;
        let index = match name {
            FieldName::Named(ident) => fields.iter().position(|f| f.0 == Some(ident.name))?,
            FieldName::Index { index, .. } => {
                if fields.iter().any(|f| f.0.is_some()) || (index as usize) >= fields.len() {
                    return None;
                }
                index as usize
            }
        };
        if let Some(owner) = owner
            && !fields[index].2
            && !self.can_see_private(owner)
        {
            let shown = match name {
                FieldName::Named(ident) => self.db().name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            self.error(span, SemaErrorKind::PrivateField { name: shown });
        }
        let field_ty = fields[index].1;
        Some(if is_union {
            let ty = self.mk(TyKind::Optional(field_ty));
            self.add(TExprKind::UnionField { base, index: index as u32 }, ty, span)
        } else {
            self.add(TExprKind::Field { base, index: index as u32 }, field_ty, span)
        })
    }

    /// The fields of a struct, union or tuple type: name, type, and whether
    /// the field is visible everywhere; whether it is a union; and the named
    /// type that declares the fields.
    pub(crate) fn fields_of(&mut self, ty: Ty) -> Option<(Vec<FieldInfo>, bool, Option<DefId>)> {
        match self.db().ty(ty).clone() {
            TyKind::Struct(fields) => Some((fields.iter().map(|f| (f.name, f.ty, true)).collect(), false, None)),
            TyKind::Union(fields) => Some((fields.iter().map(|f| (f.name, f.ty, true)).collect(), true, None)),
            TyKind::Adt { def, args } => {
                let adt = self.db().adt(def);
                if adt.kind == AdtKind::Enum {
                    return None;
                }
                let subst = self.adt_subst(def, &args);
                let fields = adt
                    .fields
                    .iter()
                    .map(|f| (f.name, self.lower.db.subst_ty(f.ty, &subst), f.vis == Visibility::Pub))
                    .collect();
                Some((fields, adt.kind == AdtKind::Union, Some(def)))
            }
            _ => None,
        }
    }

    /// Whether the body may see private fields of the named type `owner`:
    /// its module is the type's module or nested inside it.
    pub(crate) fn can_see_private(&mut self, owner: DefId) -> bool {
        let target = self.db().def(owner).module;
        let def = self.lower.def;
        let mut module = Some(self.db().def(def).module);
        while let Some(m) = module {
            if m == target {
                return true;
            }
            module = self.db().def(m).parent;
        }
        false
    }

    /// `base?.rest`: `then` builds `rest` from a temporary holding the
    /// present value.
    fn optional_chain(
        &mut self,
        base: ExprId,
        span: Span,
        then: impl FnOnce(&mut Self, TExprId) -> TExprId,
    ) -> TExprId {
        let base = self.expr(base, None);
        let ty = self.ty_of(base);
        let inner = self.infer.var(self.lower.db);
        let optional = self.mk(TyKind::Optional(inner));
        self.expect_ty(span, optional, ty);
        let temp = LocalId::new(self.thir.locals.len());
        let symbol = self.db().interner.intern("<optional>");
        self.thir
            .locals
            .push(TLocal { name: symbol, mutable: false, ty: inner, span });
        let temp_expr = self.add(TExprKind::Local(temp), inner, span);
        let result = then(self, temp_expr);
        let result_ty = self.ty_of(result);
        let ty = self.mk(TyKind::Optional(result_ty));
        self.add(TExprKind::OptionalChain { base, temp, then: result }, ty, span)
    }

    fn index(&mut self, base: ExprId, index: ExprId, span: Span) -> TExprId {
        let base = self.expr(base, None);
        let index_expr = self.expr(index, None);
        let index_ty = self.ty_of(index_expr);
        let index_ty = self.norm(index_ty);
        let range = match self.db().ty(index_ty).clone() {
            TyKind::Adt { def, args } => {
                let ranges = [
                    self.core.range,
                    self.core.range_inclusive,
                    self.core.range_from,
                    self.core.range_to,
                    self.core.range_to_inclusive,
                ];
                if ranges.contains(&Some(def)) {
                    if let Some(GenericArg::Type(elem)) = args.first() {
                        let int = default_int(self.lower.db);
                        self.expect_ty(span, int, *elem);
                    }
                    true
                } else {
                    Some(def) == self.core.range_full
                }
            }
            _ => false,
        };
        if !range {
            let int = default_int(self.lower.db);
            self.expect_ty(self.thir.expr(index_expr).span, int, index_ty);
        }
        let mut value = base;
        for _ in 0..8 {
            let ty = self.ty_of(value);
            let ty = self.norm(ty);
            let elem = match self.db().ty(ty).clone() {
                TyKind::Array(elem, _) | TyKind::Slice(elem) => Some(elem),
                TyKind::Intrinsic { kind: Intrinsic::Vec | Intrinsic::Pool, args }
                    if !range || matches!(self.db().ty(ty), TyKind::Intrinsic { kind: Intrinsic::Vec, .. }) =>
                {
                    Some(args[0])
                }
                TyKind::Str if range => {
                    let str_ty = self.mk(TyKind::Str);
                    return self.add(TExprKind::Slice { base: value, range: index_expr }, str_ty, span);
                }
                _ => None,
            };
            if let Some(elem) = elem {
                if range {
                    let slice = self.mk(TyKind::Slice(elem));
                    return self.add(TExprKind::Slice { base: value, range: index_expr }, slice, span);
                }
                return self.add(TExprKind::Index { base: value, index: index_expr }, elem, span);
            }
            match self.deref_once(value) {
                Some(inner) => value = inner,
                None => break,
            }
        }
        let ty = self.ty_of(base);
        if !matches!(self.db().ty(ty), TyKind::Error) {
            let shown = self.show(ty);
            self.error(span, SemaErrorKind::NotIndexable { ty: shown });
        }
        self.error_expr(span)
    }

    // ---------------------------------------------------------------------
    // Literals of structs, unions, enums and ranges

    fn struct_lit(&mut self, ty: Option<ExprId>, fields: &[FieldInit], span: Span, expect: Option<Ty>) -> TExprId {
        let target = match ty {
            Some(ty_expr) => match self.lower.eval(ty_expr) {
                Level::Type(t) => Some(t),
                Level::Ctor(def) => {
                    let args = self.fresh_args(def);
                    Some(self.mk(TyKind::Adt { def, args }))
                }
                Level::Error => None,
                _ => {
                    self.error(span, SemaErrorKind::NotAStruct { ty: "this".to_string() });
                    None
                }
            },
            None => match expect {
                Some(t) => {
                    let t = self.norm(t);
                    match self.db().ty(t).clone() {
                        TyKind::Optional(inner) => Some(self.norm(inner)),
                        TyKind::Infer(_) => None,
                        _ => Some(t),
                    }
                }
                None => None,
            },
        };
        let Some(target) = target else {
            if ty.is_none() && fields.iter().all(|f| matches!(f, FieldInit::Positional(_))) {
                return self.tuple(fields, span);
            }
            if ty.is_none() {
                self.error(
                    span,
                    SemaErrorKind::CannotInfer { what: "the type of this literal".to_string() },
                );
            }
            for field in fields {
                let (FieldInit::Named { value, .. } | FieldInit::Positional(value)) = field;
                self.expr(*value, None);
            }
            return self.error_expr(span);
        };
        let target = self.norm(target);
        let Some((decl, is_union, owner)) = self.fields_of(target) else {
            if matches!(self.db().ty(target), TyKind::Error) {
                return self.error_expr(span);
            }
            if ty.is_none() && fields.iter().all(|f| matches!(f, FieldInit::Positional(_))) {
                return self.tuple(fields, span);
            }
            let shown = self.show(target);
            self.error(span, SemaErrorKind::NotAStruct { ty: shown });
            return self.error_expr(span);
        };
        let named = decl.iter().any(|f| f.0.is_some());
        let private = owner.is_some_and(|o| !self.can_see_private(o));
        let mut values: Vec<Option<TExprId>> = vec![None; decl.len()];
        let file = self.file.clone();
        for (position, field) in fields.iter().enumerate() {
            let (index, value_expr, field_span) = match field {
                FieldInit::Named { name, value } => (
                    decl.iter().position(|f| f.0 == Some(name.name)),
                    Some(*value),
                    name.span,
                ),
                FieldInit::Positional(value) => {
                    let value_span = file.ast[*value].span;
                    if named {
                        let ExprKind::Name(ident) = file.ast[*value].kind else {
                            self.error(value_span, SemaErrorKind::PositionalInNamed);
                            self.expr(*value, None);
                            continue;
                        };
                        (
                            decl.iter().position(|f| f.0 == Some(ident.name)),
                            Some(*value),
                            value_span,
                        )
                    } else {
                        (Some(position), Some(*value), value_span)
                    }
                }
            };
            let Some(index) = index else {
                let name = match field {
                    FieldInit::Named { name, .. } => self.db().name(name.name).to_string(),
                    FieldInit::Positional(value) => match file.ast[*value].kind {
                        ExprKind::Name(ident) => self.db().name(ident.name).to_string(),
                        _ => position.to_string(),
                    },
                };
                let shown = self.show(target);
                self.error(field_span, SemaErrorKind::UnknownField { name, ty: shown });
                if let Some(value) = value_expr {
                    self.expr(value, None);
                }
                continue;
            };
            if private && !decl[index].2 {
                let name = decl[index]
                    .0
                    .map_or(index.to_string(), |n| self.lower.db.name(n).to_string());
                self.error(field_span, SemaErrorKind::PrivateField { name });
            }
            if values[index].is_some() {
                let name = decl[index]
                    .0
                    .map_or(index.to_string(), |n| self.lower.db.name(n).to_string());
                self.error(field_span, SemaErrorKind::DuplicateMember { name });
                continue;
            }
            let field_ty = decl[index].1;
            let value_expr = value_expr.expect("every field has a value expression");
            // `.{ idle }` for a void union variant constructs it.
            let void_variant =
                is_union && matches!(field, FieldInit::Positional(_)) && matches!(self.db().ty(field_ty), TyKind::Void);
            let value = if void_variant {
                self.add(TExprKind::Lit(TLit::Void), field_ty, field_span)
            } else {
                self.expr_coerce(value_expr, field_ty)
            };
            values[index] = Some(value);
        }
        if is_union {
            let present: Vec<(usize, TExprId)> = values
                .iter()
                .enumerate()
                .filter_map(|(i, v)| v.map(|v| (i, v)))
                .collect();
            return match present.as_slice() {
                [(index, value)] => self.add(TExprKind::Union { index: *index as u32, value: *value }, target, span),
                _ => {
                    if fields.len() != 1 {
                        self.error(span, SemaErrorKind::UnionFieldCount { found: fields.len() });
                    }
                    self.error_expr(span)
                }
            };
        }
        let missing: Vec<String> = values
            .iter()
            .enumerate()
            .filter(|(_, v)| v.is_none())
            .map(|(i, _)| decl[i].0.map_or(i.to_string(), |n| self.lower.db.name(n).to_string()))
            .collect();
        if !missing.is_empty() {
            self.error(span, SemaErrorKind::MissingFields { names: missing.join(", ") });
            return self.error_expr(span);
        }
        let values = values.into_iter().map(|v| v.expect("checked above")).collect();
        self.add(TExprKind::Struct(values), target, span)
    }

    fn tuple(&mut self, fields: &[FieldInit], span: Span) -> TExprId {
        let mut values = Vec::new();
        let mut tys = Vec::new();
        for field in fields {
            let (FieldInit::Named { value, .. } | FieldInit::Positional(value)) = field;
            let value = self.expr(*value, None);
            tys.push(FieldTy { name: None, ty: self.ty_of(value) });
            values.push(value);
        }
        let ty = self.mk(TyKind::Struct(tys));
        self.add(TExprKind::Struct(values), ty, span)
    }

    fn enum_lit(&mut self, name: Ident, span: Span, expect: Option<Ty>) -> TExprId {
        let target = expect.map(|t| {
            let t = self.norm(t);
            match self.lower.db.ty(t).clone() {
                TyKind::Optional(inner) => self.norm(inner),
                _ => t,
            }
        });
        let Some(target) = target else {
            let name = self.db().name(name.name).to_string();
            self.error(span, SemaErrorKind::UninferredEnumLit { name });
            return self.error_expr(span);
        };
        let variants: Option<Vec<(Symbol, i128)>> = match self.db().ty(target).clone() {
            TyKind::Adt { def, .. } if self.db().def(def).kind == DefKind::Enum => {
                Some(self.db().adt(def).variants.iter().map(|v| (v.name, v.value)).collect())
            }
            TyKind::Enum { variants, .. } => Some(variants),
            _ => None,
        };
        match variants {
            Some(variants) => match variants.iter().find(|(n, _)| *n == name.name) {
                Some(&(_, value)) => self.add(TExprKind::EnumValue(value), target, span),
                None => {
                    let (name, ty) = (self.db().name(name.name).to_string(), self.show(target));
                    self.error(span, SemaErrorKind::NoSuchVariant { name, ty });
                    self.error_expr(span)
                }
            },
            None => {
                let name = self.db().name(name.name).to_string();
                self.error(span, SemaErrorKind::UninferredEnumLit { name });
                self.error_expr(span)
            }
        }
    }

    fn range(
        &mut self,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        span: Span,
        expect: Option<Ty>,
    ) -> TExprId {
        let def = match (start.is_some(), end.is_some(), inclusive) {
            (true, true, false) => self.core.range,
            (true, true, true) => self.core.range_inclusive,
            (true, false, _) => self.core.range_from,
            (false, true, false) => self.core.range_to,
            (false, true, true) => self.core.range_to_inclusive,
            (false, false, _) => self.core.range_full,
        };
        let Some(def) = def else {
            return self.error_expr(span);
        };
        if start.is_none() && end.is_none() {
            let ty = self.mk(TyKind::Adt { def, args: Vec::new() });
            return self.add(TExprKind::Struct(Vec::new()), ty, span);
        }
        let elem = match expect.map(|t| self.lower.db.ty(t).clone()) {
            Some(TyKind::Adt { def: d, args }) if d == def => match args.first() {
                Some(GenericArg::Type(t)) => *t,
                _ => self.infer.var(self.lower.db),
            },
            _ => self.infer.var(self.lower.db),
        };
        let mut values = Vec::new();
        for bound in [start, end].into_iter().flatten() {
            values.push(self.expr_coerce(bound, elem));
        }
        let ty = self.mk(TyKind::Adt { def, args: vec![GenericArg::Type(elem)] });
        self.add(TExprKind::Struct(values), ty, span)
    }

    // ---------------------------------------------------------------------
    // Operators

    pub(crate) fn reference(&mut self, place: TExprId, mutable: bool, span: Span) -> TExprId {
        match self.place(place) {
            None => self.error(
                span,
                SemaErrorKind::NotReferenceable { what: "a temporary value".to_string() },
            ),
            Some(p) if !p.referenceable => {
                let what = "a local variable".to_string();
                self.error(span, SemaErrorKind::NotReferenceable { what });
            }
            Some(p) if mutable && !p.mutable => {
                let what = self.place_name(place);
                self.error(span, SemaErrorKind::ImmutablePlace { what });
            }
            Some(_) => {}
        }
        let inner = self.ty_of(place);
        let ty = if mutable { self.mk(TyKind::RefMut(inner)) } else { self.mk(TyKind::Ref(inner)) };
        self.add(TExprKind::Ref { mutable, place }, ty, span)
    }

    fn unary(&mut self, op: UnOp, operand: ExprId, span: Span, expect: Option<Ty>) -> TExprId {
        let file = self.file.clone();
        match op {
            UnOp::Neg => {
                if let ExprKind::Lit(lit @ (Lit::Int(_) | Lit::Float(_))) = file.ast[operand].kind {
                    // A negated literal is one literal; its range check
                    // rejects negative values of unsigned types.
                    return self.lit(lit, expect, span, true);
                }
                let value = self.expr(operand, expect);
                let ty = self.ty_of(value);
                self.require(ty, self.core.neg, span);
                self.add(TExprKind::Unary { op: TUnOp::Neg, operand: value }, ty, span)
            }
            UnOp::BitNot => {
                let value = self.expr(operand, expect);
                let ty = self.ty_of(value);
                self.require(ty, self.core.bit_not, span);
                self.add(TExprKind::Unary { op: TUnOp::BitNot, operand: value }, ty, span)
            }
            UnOp::Not => {
                let bool_ty = self.mk(TyKind::Bool);
                let value = self.expr_coerce(operand, bool_ty);
                self.add(TExprKind::Unary { op: TUnOp::Not, operand: value }, bool_ty, span)
            }
            UnOp::Deref => {
                let value = self.expr(operand, None);
                match self.deref_once(value) {
                    Some(deref) => {
                        self.thir.exprs[deref.index()].span = span;
                        deref
                    }
                    None => {
                        let ty = self.ty_of(value);
                        if !matches!(self.db().ty(ty), TyKind::Error) {
                            let shown = self.show(ty);
                            self.error(span, SemaErrorKind::DerefNonPointer { ty: shown });
                        }
                        self.error_expr(span)
                    }
                }
            }
            UnOp::Ref | UnOp::RefMut => {
                let place = self.expr(operand, None);
                self.reference(place, op == UnOp::RefMut, span)
            }
            UnOp::RawPtr | UnOp::Optional => {
                self.error(span, SemaErrorKind::NotAValue { what: "a type".to_string() });
                self.error_expr(span)
            }
            UnOp::Try => self.try_expr(operand, span),
            UnOp::Comptime => {
                let expr = match file.ast[operand].kind {
                    ExprKind::Paren(inner) => inner,
                    _ => operand,
                };
                self.comptime_value(expr, span)
            }
        }
    }

    /// Checks the right operand of `op` given the left operand's type.
    fn operand_rhs(&mut self, op: BinOp, lhs_ty: Ty, rhs: ExprId, span: Span) -> TExprId {
        let lhs_ty = self.norm(lhs_ty);
        if matches!(op, BinOp::Shl | BinOp::Shr)
            && matches!(self.db().ty(lhs_ty), TyKind::Int(_) | TyKind::Infer(InferTy::Int(_)))
        {
            let value = self.expr(rhs, None);
            let rhs_ty = self.ty_of(value);
            let int_var = self.infer.int_var(self.lower.db);
            self.expect_ty(self.thir.expr(value).span, int_var, rhs_ty);
            self.require(lhs_ty, self.core.op_trait(op), span);
            return value;
        }
        let value = self.expr_coerce(rhs, lhs_ty);
        if matches!(self.db().ty(lhs_ty), TyKind::Bool) && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) {
            return value;
        }
        self.require(lhs_ty, self.core.op_trait(op), span);
        value
    }

    fn binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span, expect: Option<Ty>) -> TExprId {
        let bool_ty = self.mk(TyKind::Bool);
        match op {
            BinOp::And => {
                let l = self.expr_coerce(lhs, bool_ty);
                let r = self.expr_coerce(rhs, bool_ty);
                return self.add(TExprKind::Binary { op, lhs: l, rhs: r }, bool_ty, span);
            }
            BinOp::Or => {
                let l = self.expr(lhs, None);
                let lhs_ty = self.ty_of(l);
                let lhs_ty = self.norm(lhs_ty);
                return match self.db().ty(lhs_ty).clone() {
                    TyKind::Bool => {
                        let r = self.expr_coerce(rhs, bool_ty);
                        self.add(TExprKind::Binary { op, lhs: l, rhs: r }, bool_ty, span)
                    }
                    TyKind::Optional(inner) => {
                        let r = self.expr_coerce(rhs, inner);
                        self.add(TExprKind::OptionalOr { lhs: l, rhs: r }, inner, span)
                    }
                    TyKind::Error => {
                        self.expr(rhs, None);
                        self.error_expr(span)
                    }
                    TyKind::Infer(_) => {
                        self.error(span, SemaErrorKind::OrNeedsType);
                        self.expr(rhs, None);
                        self.error_expr(span)
                    }
                    _ => {
                        let shown = self.show(lhs_ty);
                        self.error(span, SemaErrorKind::BadOperand { op: "or", ty: shown });
                        self.expr(rhs, None);
                        self.error_expr(span)
                    }
                };
            }
            BinOp::Concat => {
                let l = self.expr(lhs, None);
                let r = self.expr(rhs, None);
                let elem = self.infer.var(self.lower.db);
                let n = self.infer.const_var(true);
                let m = self.infer.const_var(true);
                let left_ty = self.mk(TyKind::Array(elem, n.clone()));
                let right_ty = self.mk(TyKind::Array(elem, m.clone()));
                let (lt, rt) = (self.ty_of(l), self.ty_of(r));
                self.expect_ty(self.thir.expr(l).span, left_ty, lt);
                self.expect_ty(self.thir.expr(r).span, right_ty, rt);
                let n = self.infer.resolve_const(&n);
                let m = self.infer.resolve_const(&m);
                let len = match (&n, &m) {
                    (Const::Int(a), Const::Int(b)) => a.add(b).map_or(Const::Error, Const::Int),
                    _ => Const::Error,
                };
                let ty = self.mk(TyKind::Array(elem, len));
                return self.add(TExprKind::Concat { lhs: l, rhs: r }, ty, span);
            }
            _ => {}
        }
        let comparison = matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        );
        let l = self.expr(lhs, if comparison { None } else { expect });
        let lhs_ty = self.ty_of(l);
        let r = self.operand_rhs(op, lhs_ty, rhs, span);
        let ty = if comparison { bool_ty } else { lhs_ty };
        self.add(TExprKind::Binary { op, lhs: l, rhs: r }, ty, span)
    }

    fn cast(&mut self, inner: ExprId, ty: ExprId, span: Span) -> TExprId {
        let target = self.lower.expect_type(ty);
        let value = self.expr(inner, None);
        let source = self.ty_of(value);
        let source = self.norm(source);
        if matches!(self.db().ty(source), TyKind::Infer(InferTy::Int(_))) {
            // An unsuffixed literal cast to an integer type is just that type.
            let target_kind = self.db().ty(target).clone();
            if matches!(target_kind, TyKind::Int(_)) {
                self.unify(source, target);
                return self.add(TExprKind::Cast(value), target, span);
            }
        }
        let (from, to) = (self.db().ty(source).clone(), self.db().ty(target).clone());
        let is_enum = |db: &Db, kind: &TyKind| match kind {
            TyKind::Enum { .. } => true,
            TyKind::Adt { def, .. } => db.def(*def).kind == DefKind::Enum,
            _ => false,
        };
        let allowed = match (&from, &to) {
            (TyKind::Error, _) | (_, TyKind::Error) => true,
            (
                TyKind::Int(_) | TyKind::Float(_) | TyKind::Infer(InferTy::Int(_) | InferTy::Float(_)),
                TyKind::Int(_) | TyKind::Float(_),
            ) => true,
            (TyKind::Bool | TyKind::Char, TyKind::Int(_)) => true,
            (TyKind::Int(IntTy::U8), TyKind::Char) => true,
            (kind, TyKind::Int(_)) if is_enum(self.lower.db, kind) => true,
            _ => false,
        };
        if !allowed {
            let (from, to) = (self.show(source), self.show(target));
            self.error(span, SemaErrorKind::InvalidCast { from, to });
        }
        self.add(TExprKind::Cast(value), target, span)
    }

    // ---------------------------------------------------------------------
    // Control flow

    fn cond(&mut self, cond: Cond) -> Result<TExprId, (TPatId, TExprId)> {
        match cond {
            Cond::Expr(expr) => {
                let bool_ty = self.mk(TyKind::Bool);
                Ok(self.expr_coerce(expr, bool_ty))
            }
            Cond::Let { mutable, pat, value } => {
                let scrutinee = self.expr(value, None);
                let ty = self.ty_of(scrutinee);
                let pat = self.pat(pat, ty, None);
                if mutable {
                    self.mark_mutable(pat);
                }
                Err((pat, scrutinee))
            }
        }
    }

    fn if_expr(
        &mut self,
        cond: Cond,
        then: &Block,
        otherwise: Option<ExprId>,
        span: Span,
        expect: Option<Ty>,
    ) -> TExprId {
        let cond = self.cond(cond);
        let branch_expect = if otherwise.is_some() { expect } else { None };
        let then_id = self.block(then, branch_expect, false);
        let (then_id, otherwise_id, ty) = match otherwise {
            Some(other) => {
                let other_id = self.expr(other, branch_expect);
                let (a, b, ty) = self.join(then_id, other_id, span);
                (a, Some(b), ty)
            }
            None => {
                let void = self.void();
                let then_ty = self.ty_of(then_id);
                let then_norm = self.norm(then_ty);
                if !matches!(self.db().ty(then_norm), TyKind::Never) && !self.try_unify_checked(then_ty, void) {
                    let shown = self.show(then_ty);
                    self.error(then.span, SemaErrorKind::IfWithoutElse { ty: shown });
                }
                (then_id, None, void)
            }
        };
        let kind = match cond {
            Ok(cond) => TExprKind::If { cond, then: then_id, otherwise: otherwise_id },
            Err((pat, scrutinee)) => TExprKind::IfLet {
                pat,
                scrutinee,
                then: then_id,
                otherwise: otherwise_id,
            },
        };
        self.add(kind, ty, span)
    }

    fn match_expr(&mut self, scrutinee: ExprId, arms: &[MatchArm], span: Span, expect: Option<Ty>) -> TExprId {
        let scrutinee_id = self.expr(scrutinee, None);
        let scrutinee_ty = self.ty_of(scrutinee_id);
        let bool_ty = self.mk(TyKind::Bool);
        let mut checked = Vec::new();
        let mut arms_out = Vec::new();
        for arm in arms {
            let pat = self.pat(arm.pat, scrutinee_ty, None);
            let guard = arm.guard.map(|g| self.expr_coerce(g, bool_ty));
            let body = self.expr(arm.body, expect);
            checked.push((pat, guard.is_some()));
            arms_out.push(TArm { pat, guard, body });
        }
        // The arms' type is the expected type if there is one, else the
        // first arm's type that is not `never`; every arm is coerced to it.
        let mut ty = expect;
        if ty.is_none() {
            for arm in &arms_out {
                let arm_ty = self.ty_of(arm.body);
                let arm_norm = self.norm(arm_ty);
                if !matches!(self.db().ty(arm_norm), TyKind::Never) {
                    ty = Some(arm_ty);
                    break;
                }
            }
        }
        let ty = ty.unwrap_or_else(|| self.never());
        for arm in &mut arms_out {
            let body_span = self.thir.expr(arm.body).span;
            arm.body = self.coerce(arm.body, ty, body_span);
        }
        self.exhaust.push(ExhaustCheck {
            span,
            scrutinee: scrutinee_ty,
            arms: checked,
            irrefutable: false,
        });
        self.add(TExprKind::Match { scrutinee: scrutinee_id, arms: arms_out }, ty, span)
    }

    fn loop_target(&mut self, expr: ExprId) -> Option<usize> {
        let target = *self.res.labels.get(&expr)?;
        self.loops.iter().rposition(|frame| frame.ast == target)
    }

    fn while_expr(&mut self, expr: ExprId, cond: Cond, body: &Block, span: Span) -> TExprId {
        let void = self.void();
        let node_id = self.add(TExprKind::Pending, void, span);
        let cond = self.cond(cond);
        self.loops.push(LoopFrame {
            ast: expr,
            node: node_id,
            break_ty: None,
            broke: false,
        });
        let body_id = self.block(body, Some(void), false);
        let body_id = self.coerce(body_id, void, body.span);
        self.loops.pop();
        let kind = match cond {
            Ok(cond) => TExprKind::While { cond, body: body_id },
            Err((pat, scrutinee)) => TExprKind::WhileLet { pat, scrutinee, body: body_id },
        };
        self.thir.exprs[node_id.index()] = TExpr { kind, ty: void, span };
        node_id
    }

    fn for_expr(&mut self, expr: ExprId, pat: PatId, iter: ExprId, body: &Block, span: Span) -> TExprId {
        let void = self.void();
        let node_id = self.add(TExprKind::Pending, void, span);
        let file = self.file.clone();
        let (iter_id, kind, item_ty) = self.iterable(&file, iter);
        let pat_id = self.pat(pat, item_ty, None);
        self.require_irrefutable(pat_id, item_ty, file.ast[pat].span);
        self.loops.push(LoopFrame {
            ast: expr,
            node: node_id,
            break_ty: None,
            broke: false,
        });
        let body_id = self.block(body, Some(void), false);
        let body_id = self.coerce(body_id, void, body.span);
        self.loops.pop();
        let kind = TExprKind::For { pat: pat_id, iter: iter_id, kind, body: body_id };
        self.thir.exprs[node_id.index()] = TExpr { kind, ty: void, span };
        node_id
    }

    /// The iterable of a `for` loop, its protocol and its element type.
    fn iterable(&mut self, file: &ParsedFile, iter: ExprId) -> (TExprId, ForKind, Ty) {
        let span = file.ast[iter].span;
        // `&v` and `&mut v` on a `Vec` or `Pool` place iterate its elements
        // without referencing the place itself.
        if let ExprKind::Unary { op: op @ (UnOp::Ref | UnOp::RefMut), operand } = file.ast[iter].kind {
            let place = self.expr(operand, None);
            let mut value = place;
            for _ in 0..8 {
                let ty = self.ty_of(value);
                let ty = self.norm(ty);
                if let TyKind::Intrinsic {
                    kind: kind @ (Intrinsic::Vec | Intrinsic::Pool),
                    args,
                } = self.db().ty(ty).clone()
                {
                    let mutable = op == UnOp::RefMut;
                    if mutable {
                        self.require_mutable_place(value, span);
                    } else if self.place(value).is_none() {
                        self.error(span, SemaErrorKind::NotAPlace);
                    }
                    let item = if mutable { self.mk(TyKind::RefMut(args[0])) } else { self.mk(TyKind::Ref(args[0])) };
                    let for_kind = if kind == Intrinsic::Vec {
                        ForKind::VecPlace { mutable }
                    } else {
                        ForKind::PoolPlace { mutable }
                    };
                    return (value, for_kind, item);
                }
                if !matches!(self.db().ty(ty), TyKind::Owned(_)) {
                    break;
                }
                match self.deref_once(value) {
                    Some(inner) => value = inner,
                    None => break,
                }
            }
            let iter_id = self.reference(place, op == UnOp::RefMut, span);
            return self.iterable_value(iter_id, span);
        }
        let iter_id = self.expr(iter, None);
        self.iterable_value(iter_id, span)
    }

    fn iterable_value(&mut self, iter_id: TExprId, span: Span) -> (TExprId, ForKind, Ty) {
        let ty = self.ty_of(iter_id);
        let ty = self.norm(ty);
        let error = |this: &mut Self| {
            let error_ty = this.db().error_ty();
            (iter_id, ForKind::Array, error_ty)
        };
        match self.db().ty(ty).clone() {
            TyKind::Adt { def, args } => {
                let kind = if Some(def) == self.core.range {
                    ForKind::Range
                } else if Some(def) == self.core.range_inclusive {
                    ForKind::RangeInclusive
                } else if Some(def) == self.core.range_from {
                    ForKind::RangeFrom
                } else {
                    let shown = self.show(ty);
                    self.error(span, SemaErrorKind::NotIterable { ty: shown });
                    return error(self);
                };
                let Some(GenericArg::Type(elem)) = args.first() else {
                    return error(self);
                };
                let elem_norm = self.norm(*elem);
                if !matches!(
                    self.db().ty(elem_norm),
                    TyKind::Int(_) | TyKind::Char | TyKind::Infer(InferTy::Int(_)) | TyKind::Error
                ) {
                    let shown = self.show(ty);
                    self.error(span, SemaErrorKind::NotIterable { ty: shown });
                }
                (iter_id, kind, *elem)
            }
            TyKind::Array(elem, _) => (iter_id, ForKind::Array, elem),
            TyKind::Ref(inner) | TyKind::RefMut(inner) | TyKind::RefStatic(inner) => {
                let mutable = matches!(self.db().ty(ty), TyKind::RefMut(_));
                let inner = self.norm(inner);
                let elem = match self.db().ty(inner).clone() {
                    TyKind::Slice(elem) | TyKind::Array(elem, _) => Some(elem),
                    TyKind::Intrinsic { kind: Intrinsic::Vec | Intrinsic::Pool, args } => Some(args[0]),
                    _ => None,
                };
                match elem {
                    Some(elem) => {
                        let item = if mutable { self.mk(TyKind::RefMut(elem)) } else { self.mk(TyKind::Ref(elem)) };
                        (iter_id, ForKind::Slice { mutable }, item)
                    }
                    None => {
                        let shown = self.show(ty);
                        self.error(span, SemaErrorKind::NotIterable { ty: shown });
                        error(self)
                    }
                }
            }
            TyKind::Error => error(self),
            TyKind::Infer(InferTy::Var(_)) => {
                self.error(
                    span,
                    SemaErrorKind::CannotInfer { what: "the type of this iterable".to_string() },
                );
                error(self)
            }
            _ => {
                let shown = self.show(ty);
                self.error(span, SemaErrorKind::NotIterable { ty: shown });
                error(self)
            }
        }
    }

    fn break_expr(&mut self, expr: ExprId, value: Option<ExprId>, span: Span) -> TExprId {
        let never = self.never();
        let Some(index) = self.loop_target(expr) else {
            if let Some(value) = value {
                self.expr(value, None);
            }
            return self.add(TExprKind::Error, never, span);
        };
        self.loops[index].broke = true;
        let target = self.loops[index].node;
        let value = match (self.loops[index].break_ty, value) {
            (Some(ty), Some(value)) => Some(self.expr_coerce(value, ty)),
            (Some(ty), None) => {
                let void = self.void();
                self.expect_ty(span, ty, void);
                None
            }
            (None, Some(value)) => {
                self.error(span, SemaErrorKind::BreakWithValue);
                self.expr(value, None);
                None
            }
            (None, None) => None,
        };
        self.add(TExprKind::Break { target, value }, never, span)
    }

    // ---------------------------------------------------------------------
    // Closures, try and catch

    fn closure(
        &mut self,
        expr: ExprId,
        params: &[Param],
        ret: Option<ExprId>,
        body: ExprId,
        span: Span,
        expect: Option<Ty>,
    ) -> TExprId {
        let expected_sig = match expect.map(|t| self.lower.db.ty(t).clone()) {
            Some(TyKind::Fn { params, ret }) => Some((params, ret)),
            Some(TyKind::Param(_) | TyKind::TraitSelf(_)) => self.env_call_signature(expect.expect("checked")),
            _ => None,
        };
        let mut param_tys = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let ty = match param.ty {
                Some(ty) => self.lower.expect_type(ty),
                None => match &expected_sig {
                    Some((tys, _)) if index < tys.len() => tys[index],
                    _ => self.infer.var(self.lower.db),
                },
            };
            param_tys.push(ty);
        }
        let ret_ty = match ret {
            Some(ret) => self.lower.expect_type(ret),
            None => match &expected_sig {
                Some((_, ret)) => *ret,
                None => self.infer.var(self.lower.db),
            },
        };
        let captures = self.res.captures.get(&expr).cloned().unwrap_or_default();
        let capture_tys: Vec<Ty> = captures.iter().map(|l| self.thir.locals[l.index()].ty).collect();
        let index = self.thir.closures.len() as u32;
        let placeholder = self.error_expr(span);
        self.thir.closures.push(TClosure {
            params: Vec::new(),
            ret: ret_ty,
            body: placeholder,
            captures: captures.clone(),
        });
        let saved_ret = self.ret.replace(ret_ty);
        let saved_loops = std::mem::take(&mut self.loops);
        self.closures.push(ClosureFrame { captures });
        let mut pats = Vec::new();
        for (param, &ty) in params.iter().zip(&param_tys) {
            let pat = self.pat(param.pat, ty, None);
            self.require_irrefutable(pat, ty, param.span);
            pats.push(pat);
        }
        let body_id = self.expr_coerce(body, ret_ty);
        self.closures.pop();
        self.loops = saved_loops;
        self.ret = saved_ret;
        let closure = &mut self.thir.closures[index as usize];
        closure.params = pats;
        closure.body = body_id;
        let ty = self.mk(TyKind::Closure {
            owner: self.lower.def,
            index,
            params: param_tys,
            ret: ret_ty,
            captures: capture_tys,
        });
        self.add(TExprKind::Closure(index), ty, span)
    }

    /// The `Output` and `Residual` of `ty: Try`, as fresh variables tied to
    /// an obligation.
    fn try_parts(&mut self, ty: Ty, span: Span) -> Option<(Ty, Ty)> {
        let try_def = self.core.try_?;
        let output = self.infer.var(self.lower.db);
        let residual = self.infer.var(self.lower.db);
        let names = (
            self.db().interner.intern("Output"),
            self.db().interner.intern("Residual"),
        );
        let trait_ref = TraitRef {
            def: try_def,
            args: Vec::new(),
            bindings: vec![(names.0, output), (names.1, residual)],
        };
        self.obligation(ty, trait_ref, span);
        Some((output, residual))
    }

    fn try_expr(&mut self, operand: ExprId, span: Span) -> TExprId {
        let value = self.expr(operand, None);
        let ty = self.ty_of(value);
        let Some((output, residual)) = self.try_parts(ty, span) else {
            return self.error_expr(span);
        };
        match (self.ret, self.core.from_residual) {
            (Some(ret), Some(from_residual)) => {
                let trait_ref = TraitRef {
                    def: from_residual,
                    args: vec![GenericArg::Type(residual)],
                    bindings: Vec::new(),
                };
                self.obligation(ret, trait_ref, span);
            }
            (None, _) => self.error(span, SemaErrorKind::ReturnOutsideFn),
            _ => {}
        }
        self.add(TExprKind::Try(value), output, span)
    }

    fn catch(&mut self, lhs: ExprId, binding: Option<PatId>, handler: ExprId, span: Span) -> TExprId {
        let value = self.expr(lhs, None);
        let ty = self.ty_of(value);
        let Some((output, residual)) = self.try_parts(ty, span) else {
            return self.error_expr(span);
        };
        let binding = binding.map(|pat| {
            let pat_span = self.file.ast[pat].span;
            let id = self.pat(pat, residual, None);
            self.require_irrefutable(id, residual, pat_span);
            id
        });
        let handler = self.expr_coerce(handler, output);
        self.add(TExprKind::Catch { lhs: value, binding, handler }, output, span)
    }

    // ---------------------------------------------------------------------
    // Builtins

    fn builtin(&mut self, name: Ident, args: &[ExprId], span: Span, expect: Option<Ty>) -> TExprId {
        let text = self.db().name(name.name).to_string();
        let arity = |this: &mut Self, expected: usize| -> bool {
            if args.len() != expected {
                let kind = SemaErrorKind::BuiltinArgs { name: text.clone(), expected, found: args.len() };
                this.error(span, kind);
                for &arg in args {
                    this.expr(arg, None);
                }
                return false;
            }
            true
        };
        match text.as_str() {
            "alloc" => {
                if !arity(self, 1) {
                    return self.error_expr(span);
                }
                let inner_expect = expect.and_then(|t| match self.lower.db.ty(t) {
                    TyKind::Owned(inner) => Some(*inner),
                    _ => None,
                });
                let value = match inner_expect {
                    Some(inner) => self.expr_coerce(args[0], inner),
                    None => self.expr(args[0], None),
                };
                let inner = self.ty_of(value);
                let ty = self.mk(TyKind::Owned(inner));
                self.add(
                    TExprKind::Builtin { builtin: Builtin::Alloc, args: vec![value] },
                    ty,
                    span,
                )
            }
            "destroy" => {
                if !arity(self, 1) {
                    return self.error_expr(span);
                }
                let value = self.expr(args[0], None);
                let ty = self.ty_of(value);
                let ty = self.norm(ty);
                let target = match self.db().ty(ty).clone() {
                    TyKind::Owned(inner) => inner,
                    TyKind::Intrinsic { kind: Intrinsic::Vec | Intrinsic::Pool, args } => args[0],
                    _ => ty,
                };
                let target_norm = self.norm(target);
                match self.db().ty(target_norm).clone() {
                    TyKind::Dyn(bounds) => {
                        if !bounds.iter().any(|b| Some(b.def) == self.core.destroy) {
                            let shown = self.show(target);
                            self.error(
                                span,
                                SemaErrorKind::Unsatisfied { ty: shown, trait_name: "Destroy".to_string() },
                            );
                        }
                    }
                    _ => self.require(target, self.core.destroy, span),
                }
                let void = self.void();
                self.add(
                    TExprKind::Builtin { builtin: Builtin::Destroy, args: vec![value] },
                    void,
                    span,
                )
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                if !arity(self, 2) {
                    return self.error_expr(span);
                }
                let int = self.infer.int_var(self.lower.db);
                let int = match expect {
                    Some(t) if self.try_unify_checked(int, t) => t,
                    _ => int,
                };
                let a = self.expr_coerce(args[0], int);
                let b = self.expr_coerce(args[1], int);
                let builtin = match text.as_str() {
                    "wrapping_add" => Builtin::WrappingAdd,
                    "wrapping_sub" => Builtin::WrappingSub,
                    _ => Builtin::WrappingMul,
                };
                self.add(TExprKind::Builtin { builtin, args: vec![a, b] }, int, span)
            }
            "wrapping_neg" => {
                if !arity(self, 1) {
                    return self.error_expr(span);
                }
                let int = self.infer.int_var(self.lower.db);
                let a = self.expr_coerce(args[0], int);
                self.add(
                    TExprKind::Builtin { builtin: Builtin::WrappingNeg, args: vec![a] },
                    int,
                    span,
                )
            }
            "type_info" | "type_name" | "field" => {
                let what = format!("`@{text}`");
                self.error(span, SemaErrorKind::NeedsInterpreter { what });
                self.error_expr(span)
            }
            "replace" | "take" | "swap" => {
                let what = format!("`@{text}`");
                self.error(span, SemaErrorKind::IntrinsicPendingReview { what });
                for &arg in args {
                    self.expr(arg, None);
                }
                self.error_expr(span)
            }
            _ => {
                self.error(span, SemaErrorKind::UnknownBuiltin { name: text });
                for &arg in args {
                    self.expr(arg, None);
                }
                self.error_expr(span)
            }
        }
    }

    /// Whether a global of type `ty` would hold a reference other than
    /// `&static T`.
    fn holds_reference(&mut self, ty: Ty, seen: &mut Vec<Ty>) -> bool {
        let ty = self.norm(ty);
        match self.db().ty(ty).clone() {
            TyKind::Ref(_) | TyKind::RefMut(_) => true,
            TyKind::Owned(inner) | TyKind::Optional(inner) | TyKind::Array(inner, _) | TyKind::Slice(inner) => {
                self.holds_reference(inner, seen)
            }
            TyKind::Intrinsic { args, .. } => args.into_iter().any(|a| self.holds_reference(a, seen)),
            TyKind::Struct(fields) | TyKind::Union(fields) => {
                fields.into_iter().any(|f| self.holds_reference(f.ty, seen))
            }
            TyKind::Closure { captures, .. } => captures.into_iter().any(|c| self.holds_reference(c, seen)),
            TyKind::Adt { def, args } => {
                if seen.contains(&ty) {
                    return false;
                }
                seen.push(ty);
                let adt = self.db().adt(def);
                let subst = self.adt_subst(def, &args);
                let found = adt.fields.iter().any(|f| {
                    let field_ty = self.lower.db.subst_ty(f.ty, &subst);
                    self.holds_reference(field_ty, seen)
                });
                seen.pop();
                found
            }
            _ => false,
        }
    }
}

enum PathFn {
    Inst(Box<FnInst>),
    /// Not a function; check the callee as a value.
    Value,
    Error,
}
