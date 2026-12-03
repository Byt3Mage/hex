use std::rc::Rc;

use super::{
    Const, ConstTy, ConstVar, FieldTy, FloatTy, GenericArg, IntTy, Intrinsic, Level, ParamKind, Poly, Pred,
    SemaErrorKind, TraitRef, Ty, TyKind,
};
use crate::{
    db::{Db, ParsedFile},
    diagnostics::Diagnostic,
    resolve::{Builtin, DefId, DefKind, DefResolution, LocalId, Res},
    syntax::{ast::*, span::Span, symbol::Symbol},
};

/// How a comptime parameter may be used inside types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ParamClass {
    Type,
    Const(Ty),
    /// A comptime value of a type that cannot appear in types.
    Opaque,
}

impl ParamClass {
    pub(crate) fn of(kind: &ParamKind) -> ParamClass {
        match kind {
            ParamKind::Type(_) => ParamClass::Type,
            ParamKind::Const(ty) => ParamClass::Const(*ty),
        }
    }
}

/// Evaluates the type-level expressions of one definition.
pub(crate) struct Lowerer<'db> {
    pub db: &'db mut Db,
    pub def: DefId,
    pub file: Rc<ParsedFile>,
    pub res: Rc<DefResolution>,
    /// The classes of `def`'s own generic parameters while `generics(def)`
    /// is being computed, so references among them need no query.
    pub own_classes: Option<Vec<ParamClass>>,
    /// The function's comptime value parameters lowered so far.
    pub value_params: Vec<(LocalId, u32, ParamClass)>,
    /// The enum whose variants are being evaluated, with the variants so far.
    pub enum_ctx: Option<(DefId, Vec<(Symbol, i128)>)>,
    /// Lowering the self type of the impl `def`, where `Self` is an error.
    pub in_impl_head: bool,
    /// The self type of the impl `def`, once lowered, so `Self` in its trait
    /// reference and predicates does not ask for the header being computed.
    pub impl_self: Option<Ty>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Whether a type may be the type of a const parameter.
pub(crate) fn const_param_ty(db: &mut Db, ty: Ty) -> Option<ConstTy> {
    match db.ty(ty).clone() {
        TyKind::Int(int) => Some(ConstTy::Int(Some(int))),
        TyKind::Bool => Some(ConstTy::Bool),
        TyKind::Char => Some(ConstTy::Char),
        TyKind::Adt { def, args } if args.is_empty() && db.def(def).kind == DefKind::Enum => Some(ConstTy::Enum(def)),
        _ => None,
    }
}

impl<'db> Lowerer<'db> {
    pub(crate) fn new(db: &'db mut Db, def: DefId) -> Self {
        let data = db.def(def).clone();
        let file = db.file_ast(data.file);
        let res = db.resolve_def(def);
        Lowerer {
            db,
            def,
            file,
            res,
            own_classes: None,
            value_params: Vec::new(),
            enum_ctx: None,
            in_impl_head: false,
            impl_self: None,
            diagnostics: Vec::new(),
        }
    }

    pub(crate) fn ast(&self) -> Rc<ParsedFile> {
        self.file.clone()
    }

    pub(crate) fn error(&mut self, span: Span, kind: SemaErrorKind) {
        let file = self.file.file;
        self.diagnostics.push(Diagnostic::sema(file, span, kind));
    }

    fn text(&self, symbol: Symbol) -> String {
        self.db.name(symbol).to_string()
    }

    fn ty(&mut self, kind: TyKind) -> Ty {
        self.db.intern_ty(kind)
    }

    fn describe(&self, level: &Level) -> String {
        match level {
            Level::Type(ty) => format!("the type `{}`", self.db.display_ty(*ty)),
            Level::Const(value, _) => format!("the constant `{}`", self.db.display_const(value)),
            Level::Ctor(def) => format!("`{}`, which needs arguments", self.db.def_name(*def)),
            Level::IntrinsicCtor(_) => "a container that needs an element type".to_string(),
            Level::Trait(def) => format!("the trait `{}`", self.db.def_name(*def)),
            Level::TraitRef(trait_ref) => format!("the trait `{}`", self.db.display_trait_ref(trait_ref)),
            Level::Fn(def) => format!("the function `{}`", self.db.def_name(*def)),
            Level::Error => "an error".to_string(),
        }
    }

    // ---------------------------------------------------------------------
    // Names

    fn class_of(&mut self, owner: DefId, index: u32) -> ParamClass {
        if owner == self.def
            && let Some(classes) = &self.own_classes
        {
            return classes.get(index as usize).copied().unwrap_or(ParamClass::Type);
        }
        let generics = self.db.generics(owner);
        generics
            .params
            .get(index as usize)
            .map_or(ParamClass::Type, |p| ParamClass::of(&p.kind))
    }

    fn param_level(&mut self, var: ConstVar, class: ParamClass, name: &str, span: Span) -> Level {
        match class {
            ParamClass::Type => {
                let ty = self.ty(TyKind::Param(var));
                Level::Type(ty)
            }
            ParamClass::Const(ty) => match const_param_ty(self.db, ty) {
                Some(ConstTy::Int(int)) => Level::Const(Const::Int(Poly::var(var)), ConstTy::Int(int)),
                Some(const_ty) => Level::Const(Const::Param(var), const_ty),
                None => Level::Error,
            },
            ParamClass::Opaque => {
                self.error(span, SemaErrorKind::NeedsInterpreter { what: format!("`{name}`") });
                Level::Error
            }
        }
    }

    fn res_level(&mut self, res: Res, span: Span) -> Level {
        match res {
            Res::Builtin(builtin) => {
                let kind = match builtin {
                    Builtin::Bool => TyKind::Bool,
                    Builtin::Char => TyKind::Char,
                    Builtin::Void => TyKind::Void,
                    Builtin::Never => TyKind::Never,
                    Builtin::I8 => TyKind::Int(IntTy::I8),
                    Builtin::I16 => TyKind::Int(IntTy::I16),
                    Builtin::I32 => TyKind::Int(IntTy::I32),
                    Builtin::I64 | Builtin::Int => TyKind::Int(IntTy::I64),
                    Builtin::U8 => TyKind::Int(IntTy::U8),
                    Builtin::U16 => TyKind::Int(IntTy::U16),
                    Builtin::U32 => TyKind::Int(IntTy::U32),
                    Builtin::U64 | Builtin::Uint => TyKind::Int(IntTy::U64),
                    Builtin::F32 => TyKind::Float(FloatTy::F32),
                    Builtin::F64 | Builtin::Float => TyKind::Float(FloatTy::F64),
                    Builtin::Str => TyKind::Str,
                    Builtin::Any => TyKind::Dyn(Vec::new()),
                    Builtin::String => TyKind::Intrinsic { kind: Intrinsic::String, args: Vec::new() },
                    Builtin::Vec => return Level::IntrinsicCtor(Intrinsic::Vec),
                };
                Level::Type(self.ty(kind))
            }
            Res::Def(def) => {
                let data = self.db.def(def).clone();
                let name = self.db.def_name(def);
                match data.kind {
                    DefKind::Struct | DefKind::Union | DefKind::Enum => {
                        if self.db.generics(def).params.is_empty() {
                            Level::Type(self.ty(TyKind::Adt { def, args: Vec::new() }))
                        } else {
                            Level::Ctor(def)
                        }
                    }
                    DefKind::Trait => Level::Trait(def),
                    DefKind::Fn => Level::Fn(def),
                    DefKind::Const => match self.db.const_level(def) {
                        Ok(value) => value.level.clone(),
                        Err(_) => {
                            self.error(span, SemaErrorKind::ConstCycle { name });
                            Level::Error
                        }
                    },
                    DefKind::Global => {
                        self.error(span, SemaErrorKind::RuntimeValue { name });
                        Level::Error
                    }
                    DefKind::Module | DefKind::Impl => {
                        self.error(span, SemaErrorKind::NotTypeLevel { what: format!("module `{name}`") });
                        Level::Error
                    }
                }
            }
            Res::Generic { owner, index } => {
                let class = self.class_of(owner, index);
                self.param_level(ConstVar::Generic { owner, index }, class, "parameter", span)
            }
            Res::Local(local) => {
                let name = self.text(self.res.locals[local.index()].name.name);
                match self.value_params.iter().find(|(l, _, _)| *l == local).copied() {
                    Some((_, index, class)) => {
                        self.param_level(ConstVar::Param { owner: self.def, index }, class, &name, span)
                    }
                    None => {
                        self.error(span, SemaErrorKind::RuntimeValue { name });
                        Level::Error
                    }
                }
            }
            Res::SelfType(owner) => self.self_level(owner, span),
        }
    }

    fn self_level(&mut self, owner: DefId, span: Span) -> Level {
        match self.db.def(owner).kind {
            DefKind::Struct | DefKind::Union | DefKind::Enum => {
                let count = match (&self.own_classes, owner == self.def) {
                    (Some(classes), true) => classes.len(),
                    _ => self.db.generics(owner).params.len(),
                };
                let mut args = Vec::with_capacity(count);
                for index in 0..(count as u32) {
                    let var = ConstVar::Generic { owner, index };
                    let class = self.class_of(owner, index);
                    args.push(match self.param_level(var, class, "parameter", span) {
                        Level::Type(ty) => GenericArg::Type(ty),
                        Level::Const(value, _) => GenericArg::Const(value),
                        _ => GenericArg::Const(Const::Error),
                    });
                }
                Level::Type(self.ty(TyKind::Adt { def: owner, args }))
            }
            DefKind::Trait => Level::Type(self.ty(TyKind::TraitSelf(owner))),
            DefKind::Impl => {
                if self.in_impl_head && owner == self.def {
                    self.error(span, SemaErrorKind::SelfInImplHead);
                    return Level::Error;
                }
                if owner == self.def
                    && let Some(ty) = self.impl_self
                {
                    return Level::Type(ty);
                }
                Level::Type(self.db.impl_header(owner).self_ty)
            }
            _ => Level::Error,
        }
    }

    // ---------------------------------------------------------------------
    // Expressions

    pub(crate) fn eval(&mut self, expr: ExprId) -> Level {
        let file = self.ast();
        let ast = &file.ast;
        let span = ast[expr].span;
        if let Some(&res) = self.res.names.get(&expr) {
            return self.res_level(res, span);
        }
        match &ast[expr].kind {
            ExprKind::Name(_) | ExprKind::SelfType | ExprKind::Error => Level::Error,
            ExprKind::Paren(inner) => self.eval(*inner),
            ExprKind::Lit(lit) => match *lit {
                Lit::Int(value) => Level::Const(Const::Int(Poly::constant(i128::from(value))), ConstTy::Int(None)),
                Lit::Bool(value) => Level::Const(Const::Bool(value), ConstTy::Bool),
                Lit::Char(value) => Level::Const(Const::Char(value), ConstTy::Char),
                Lit::Float(_) | Lit::Str(_) | Lit::Null => {
                    let what = format!("`{}`", ast[expr].span.text(&self.db.sources.get(file.file).text));
                    self.error(span, SemaErrorKind::NotTypeLevel { what });
                    Level::Error
                }
            },
            ExprKind::Path { base, name } => {
                let (base, name) = (*base, *name);
                match self.eval(base) {
                    Level::Type(ty) => {
                        if let TyKind::Adt { def, .. } = self.db.ty(ty).clone()
                            && self.db.def(def).kind == DefKind::Enum
                        {
                            return self.enum_variant(def, name);
                        }
                        Level::Type(self.ty(TyKind::Projection { base: ty, name: name.name }))
                    }
                    Level::Error => Level::Error,
                    other => {
                        let found = self.describe(&other);
                        self.error(span, SemaErrorKind::ExpectedType { found });
                        Level::Error
                    }
                }
            }
            ExprKind::EnumLit(name) => {
                let name = self.text(name.name);
                self.error(span, SemaErrorKind::UninferredEnumLit { name });
                Level::Error
            }
            ExprKind::Unary { op, operand } => self.unary(*op, *operand, span),
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, *lhs, *rhs, span),
            ExprKind::Cast { expr: inner, ty } => self.cast(*inner, *ty, span),
            ExprKind::Array(elems) => {
                if elems.len() == 1 {
                    let elem = self.expect_type(elems[0]);
                    return Level::Type(self.ty(TyKind::Slice(elem)));
                }
                self.error(
                    span,
                    SemaErrorKind::NeedsInterpreter { what: "an array value".to_string() },
                );
                Level::Error
            }
            ExprKind::ArrayRepeat { elem, len } => {
                let (elem, len) = (*elem, *len);
                match self.eval(elem) {
                    Level::Type(elem_ty) => {
                        let int = self.ty(TyKind::Int(IntTy::I64));
                        let length = self.eval_const(len, int);
                        if let Const::Int(poly) = &length
                            && poly.as_constant().is_some_and(|value| value < 0)
                        {
                            let len_span = ast[len].span;
                            self.error(len_span, SemaErrorKind::NegativeLength);
                        }
                        Level::Type(self.ty(TyKind::Array(elem_ty, length)))
                    }
                    Level::Error => Level::Error,
                    _ => {
                        self.error(
                            span,
                            SemaErrorKind::NeedsInterpreter { what: "an array value".to_string() },
                        );
                        Level::Error
                    }
                }
            }
            ExprKind::FnType { params, ret } => {
                let params: Vec<Ty> = params.iter().map(|&p| self.expect_type(p)).collect();
                let ret = match ret {
                    Some(ret) => self.expect_type(*ret),
                    None => self.ty(TyKind::Void),
                };
                Level::Type(self.ty(TyKind::Fn { params, ret }))
            }
            ExprKind::StructType { fields } => {
                let fields = self.anon_fields(fields, false);
                Level::Type(self.ty(TyKind::Struct(fields)))
            }
            ExprKind::UnionType { fields } => {
                let fields = self.anon_fields(fields, true);
                Level::Type(self.ty(TyKind::Union(fields)))
            }
            ExprKind::EnumType { backing, variants } => {
                let (backing, variants) = self.variants(None, *backing, variants);
                let variants = variants.into_iter().map(|(name, value, _)| (name, value)).collect();
                Level::Type(self.ty(TyKind::Enum { backing, variants }))
            }
            ExprKind::TypeType { bounds } => {
                let bounds = match bounds {
                    Some(bounds) => self.bounds(bounds),
                    None => Vec::new(),
                };
                Level::Type(self.ty(TyKind::Type(bounds)))
            }
            ExprKind::Call { callee, inferred, args } => self.call(*callee, inferred.is_some(), args, span),
            ExprKind::Builtin { name, .. } => {
                let what = format!("`@{}`", self.text(name.name));
                self.error(span, SemaErrorKind::NeedsInterpreter { what });
                Level::Error
            }
            ExprKind::Is { .. } => {
                self.error(span, SemaErrorKind::NotTypeLevel { what: "an `is` test".to_string() });
                Level::Error
            }
            _ => {
                self.error(
                    span,
                    SemaErrorKind::NeedsInterpreter { what: "this expression".to_string() },
                );
                Level::Error
            }
        }
    }

    fn enum_variant(&mut self, def: DefId, name: Ident) -> Level {
        let index = match &self.enum_ctx {
            Some((ctx_def, so_far)) if *ctx_def == def => so_far.iter().position(|(n, _)| *n == name.name),
            _ => self.db.adt(def).variants.iter().position(|v| v.name == name.name),
        };
        match index {
            Some(variant) => Level::Const(Const::Enum { def, variant: variant as u32 }, ConstTy::Enum(def)),
            None => {
                let text = self.text(name.name);
                let ty = self.db.def_name(def);
                self.error(name.span, SemaErrorKind::NoSuchVariant { name: text, ty });
                Level::Error
            }
        }
    }

    fn enum_value(&mut self, def: DefId, variant: u32) -> i128 {
        if let Some((ctx_def, so_far)) = &self.enum_ctx
            && *ctx_def == def
        {
            return so_far.get(variant as usize).map_or(0, |(_, value)| *value);
        }
        self.db.adt(def).variants.get(variant as usize).map_or(0, |v| v.value)
    }

    fn anon_fields(&mut self, fields: &[FieldDecl], is_union: bool) -> Vec<FieldTy> {
        let mut out: Vec<FieldTy> = Vec::new();
        for field in fields {
            if let Some(name) = field.name
                && out.iter().any(|f| f.name == Some(name.name))
            {
                let text = self.text(name.name);
                self.error(name.span, SemaErrorKind::DuplicateMember { name: text });
                continue;
            }
            let ty = match field.ty {
                Some(ty) => self.expect_type(ty),
                None if is_union => self.ty(TyKind::Void),
                None => self.db.error_ty(),
            };
            out.push(FieldTy { name: field.name.map(|n| n.name), ty });
        }
        out
    }

    /// Evaluates enum variants in order. `def` names the enum being declared,
    /// so its variants can refer to earlier ones.
    pub(crate) fn variants(
        &mut self,
        def: Option<DefId>,
        backing: Option<ExprId>,
        variants: &[Variant],
    ) -> (IntTy, Vec<(Symbol, i128, Span)>) {
        let backing_int = match backing {
            None => IntTy::I64,
            Some(expr) => {
                let ty = self.expect_type(expr);
                match self.db.ty(ty) {
                    TyKind::Int(int) => *int,
                    TyKind::Error => IntTy::I64,
                    _ => {
                        let span = self.file.ast[expr].span;
                        let ty = self.db.display_ty(ty);
                        self.error(span, SemaErrorKind::EnumBacking { ty });
                        IntTy::I64
                    }
                }
            }
        };
        let backing_ty = self.ty(TyKind::Int(backing_int));
        let mut out: Vec<(Symbol, i128, Span)> = Vec::new();
        let mut next: Option<i128> = Some(0);
        for variant in variants {
            if out.iter().any(|(n, _, _)| *n == variant.name.name) {
                let text = self.text(variant.name.name);
                self.error(variant.name.span, SemaErrorKind::DuplicateMember { name: text });
                continue;
            }
            let value = match variant.value {
                Some(expr) => {
                    if let Some(def) = def {
                        self.enum_ctx = Some((def, out.iter().map(|(n, v, _)| (*n, *v)).collect()));
                    }
                    let value = self.eval_const(expr, backing_ty);
                    self.enum_ctx = None;
                    match value {
                        Const::Int(poly) => match poly.as_constant() {
                            Some(value) => Some(value),
                            None => {
                                let span = self.file.ast[expr].span;
                                self.error(span, SemaErrorKind::SymbolicOperation { op: "an enum value" });
                                None
                            }
                        },
                        _ => None,
                    }
                }
                None => match next {
                    Some(value) if backing_int.contains(value) => Some(value),
                    Some(value) => {
                        let ty = backing_int.name().to_string();
                        self.error(
                            variant.name.span,
                            SemaErrorKind::ConstOverflow { value: value.to_string(), ty },
                        );
                        None
                    }
                    None => None,
                },
            };
            let value = value.unwrap_or(0);
            next = value.checked_add(1);
            out.push((variant.name.name, value, variant.span));
        }
        (backing_int, out)
    }

    fn call(&mut self, callee: ExprId, has_inferred: bool, args: &[ExprId], span: Span) -> Level {
        if has_inferred {
            self.error(
                span,
                SemaErrorKind::NotTypeLevel { what: "explicit inference `<...>`".to_string() },
            );
        }
        if self.res.names.get(&callee) == Some(&Res::Builtin(Builtin::Any)) {
            let bounds = self.bounds(args);
            return Level::Type(self.ty(TyKind::Dyn(bounds)));
        }
        match self.eval(callee) {
            Level::Ctor(def) => {
                let args = self.apply(def, args, span);
                Level::Type(self.ty(TyKind::Adt { def, args }))
            }
            Level::IntrinsicCtor(kind) => {
                let name = match kind {
                    Intrinsic::Vec => "Vec",
                    Intrinsic::Pool => "Pool",
                    Intrinsic::String => "String",
                };
                if args.len() != 1 {
                    let kind = SemaErrorKind::WrongArgCount {
                        name: name.to_string(),
                        expected: 1,
                        found: args.len(),
                    };
                    self.error(span, kind);
                    return Level::Error;
                }
                let elem = self.expect_type(args[0]);
                Level::Type(self.ty(TyKind::Intrinsic { kind, args: vec![elem] }))
            }
            Level::Trait(def) => {
                let args = self.apply(def, args, span);
                Level::TraitRef(TraitRef { def, args, bindings: Vec::new() })
            }
            Level::Fn(def) => {
                let what = format!("a call to `{}`", self.db.def_name(def));
                self.error(span, SemaErrorKind::NeedsInterpreter { what });
                Level::Error
            }
            Level::Type(ty) => {
                let name = self.db.display_ty(ty);
                self.error(
                    span,
                    SemaErrorKind::WrongArgCount { name, expected: 0, found: args.len() },
                );
                Level::Error
            }
            Level::Error => Level::Error,
            other => {
                let found = self.describe(&other);
                self.error(span, SemaErrorKind::ExpectedType { found });
                Level::Error
            }
        }
    }

    /// Lowers the arguments of a type constructor or trait applied in source.
    fn apply(&mut self, def: DefId, args: &[ExprId], span: Span) -> Vec<GenericArg> {
        let generics = self.db.generics(def);
        if generics.params.len() != args.len() {
            let name = self.db.def_name(def);
            let kind = SemaErrorKind::WrongArgCount {
                name,
                expected: generics.params.len(),
                found: args.len(),
            };
            self.error(span, kind);
        }
        let mut out = Vec::with_capacity(generics.params.len());
        for (index, param) in generics.params.iter().enumerate() {
            let Some(&arg) = args.get(index) else {
                out.push(match param.kind {
                    ParamKind::Type(_) => GenericArg::Type(self.db.error_ty()),
                    ParamKind::Const(_) => GenericArg::Const(Const::Error),
                });
                continue;
            };
            out.push(match &param.kind {
                ParamKind::Type(_) => GenericArg::Type(self.expect_type(arg)),
                ParamKind::Const(ty) => GenericArg::Const(self.eval_const(arg, *ty)),
            });
        }
        out
    }

    fn unary(&mut self, op: UnOp, operand: ExprId, span: Span) -> Level {
        let wrap: Option<fn(Ty) -> TyKind> = match op {
            UnOp::Deref => Some(TyKind::Owned),
            UnOp::RawPtr => Some(TyKind::Raw),
            UnOp::Optional => Some(TyKind::Optional),
            UnOp::Ref => Some(TyKind::Ref),
            UnOp::RefMut => Some(TyKind::RefMut),
            _ => None,
        };
        if let Some(wrap) = wrap {
            let inner = self.expect_type(operand);
            return Level::Type(self.ty(wrap(inner)));
        }
        let value = self.eval(operand);
        match (op, value) {
            (_, Level::Error) => Level::Error,
            (UnOp::Comptime, level) => level,
            (UnOp::Neg, Level::Const(Const::Int(poly), ty)) => match poly.neg() {
                Some(neg) => self.checked_int(Const::Int(neg), ty, span),
                None => self.overflow(span, "a constant", ty),
            },
            (UnOp::BitNot, Level::Const(Const::Int(poly), ty)) => match poly.as_constant() {
                Some(value) => {
                    let int = match ty {
                        ConstTy::Int(Some(int)) => int,
                        _ => IntTy::I64,
                    };
                    let result = if int.signed() { !value } else { int.max() - value };
                    Level::Const(Const::Int(Poly::constant(result)), ty)
                }
                None => {
                    self.error(span, SemaErrorKind::SymbolicOperation { op: "~" });
                    Level::Error
                }
            },
            (UnOp::Not, Level::Const(Const::Bool(value), _)) => Level::Const(Const::Bool(!value), ConstTy::Bool),
            (UnOp::Not, Level::Const(Const::Param(_), ConstTy::Bool)) => {
                self.error(span, SemaErrorKind::SymbolicOperation { op: "not" });
                Level::Error
            }
            (_, other) => {
                let found = self.describe(&other);
                self.error(
                    span,
                    SemaErrorKind::NotTypeLevel { what: format!("this operation on {found}") },
                );
                Level::Error
            }
        }
    }

    fn overflow(&mut self, span: Span, value: &str, ty: ConstTy) -> Level {
        let ty = match ty {
            ConstTy::Int(Some(int)) => int.name(),
            _ => "i128",
        };
        self.error(
            span,
            SemaErrorKind::ConstOverflow { value: value.to_string(), ty: ty.to_string() },
        );
        Level::Error
    }

    /// Checks that a concrete integer fits its type, if the type is known.
    fn checked_int(&mut self, value: Const, ty: ConstTy, span: Span) -> Level {
        if let (Const::Int(poly), ConstTy::Int(Some(int))) = (&value, ty)
            && let Some(concrete) = poly.as_constant()
            && !int.contains(concrete)
        {
            return self.overflow(span, &concrete.to_string(), ty);
        }
        Level::Const(value, ty)
    }

    fn unify_ints(&mut self, a: ConstTy, b: ConstTy, span: Span) -> Option<ConstTy> {
        match (a, b) {
            (ConstTy::Int(None), ConstTy::Int(other)) | (ConstTy::Int(other), ConstTy::Int(None)) => {
                Some(ConstTy::Int(other))
            }
            (ConstTy::Int(Some(x)), ConstTy::Int(Some(y))) if x == y => Some(a),
            _ => {
                let expected = self.const_ty_name(a);
                let found = self.const_ty_name(b);
                self.error(
                    span,
                    SemaErrorKind::ConstMismatch { expected, found: format!("`{found}`") },
                );
                None
            }
        }
    }

    fn const_ty_name(&self, ty: ConstTy) -> String {
        match ty {
            ConstTy::Int(Some(int)) => int.name().to_string(),
            ConstTy::Int(None) => "integer".to_string(),
            ConstTy::Bool => "bool".to_string(),
            ConstTy::Char => "char".to_string(),
            ConstTy::Enum(def) => self.db.def_name(def),
        }
    }

    fn binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, span: Span) -> Level {
        let left = self.eval(lhs);
        let right = self.eval(rhs);
        let (left, right) = match (left, right) {
            (Level::Error, _) | (_, Level::Error) => return Level::Error,
            (Level::Const(a, at), Level::Const(b, bt)) => ((a, at), (b, bt)),
            (Level::Const(..), other) | (other, _) => {
                let found = self.describe(&other);
                self.error(
                    span,
                    SemaErrorKind::NotTypeLevel { what: format!("this operation on {found}") },
                );
                return Level::Error;
            }
        };
        match (left, right) {
            ((Const::Int(a), at), (Const::Int(b), bt)) => {
                // A shift amount may be of any integer type; the result has
                // the type of the value shifted.
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let ty = if shift { Some(at) } else { self.unify_ints(at, bt, span) };
                let Some(ty) = ty else {
                    return Level::Error;
                };
                let symbolic = match op {
                    BinOp::Add => Some(a.add(&b)),
                    BinOp::Sub => Some(a.sub(&b)),
                    BinOp::Mul => Some(a.mul(&b)),
                    _ => None,
                };
                if let Some(result) = symbolic {
                    return match result {
                        Some(poly) => self.checked_int(Const::Int(poly), ty, span),
                        None => self.overflow(span, "a constant", ty),
                    };
                }
                let (Some(x), Some(y)) = (a.as_constant(), b.as_constant()) else {
                    let op = bin_op_text(op);
                    self.error(span, SemaErrorKind::SymbolicOperation { op });
                    return Level::Error;
                };
                let compare = |result: bool| Level::Const(Const::Bool(result), ConstTy::Bool);
                let value = match op {
                    BinOp::Div | BinOp::Rem if y == 0 => {
                        self.error(span, SemaErrorKind::ConstDivByZero);
                        return Level::Error;
                    }
                    BinOp::Div => x.checked_div(y),
                    BinOp::Rem => x.checked_rem(y),
                    BinOp::BitAnd => Some(x & y),
                    BinOp::BitOr => Some(x | y),
                    BinOp::BitXor => Some(x ^ y),
                    BinOp::Shl | BinOp::Shr => {
                        let bits = match ty {
                            ConstTy::Int(Some(int)) => int.bits(),
                            _ => IntTy::I64.bits(),
                        };
                        match u32::try_from(y).ok().filter(|&s| s < bits) {
                            Some(s) if op == BinOp::Shl => x.checked_mul(1i128 << s),
                            Some(s) => Some(x >> s),
                            None => {
                                self.error(span, SemaErrorKind::ConstShift { amount: y.to_string(), bits });
                                return Level::Error;
                            }
                        }
                    }
                    BinOp::Eq => return compare(x == y),
                    BinOp::Ne => return compare(x != y),
                    BinOp::Lt => return compare(x < y),
                    BinOp::Le => return compare(x <= y),
                    BinOp::Gt => return compare(x > y),
                    BinOp::Ge => return compare(x >= y),
                    _ => {
                        let op = bin_op_text(op);
                        self.error(
                            span,
                            SemaErrorKind::NotTypeLevel { what: format!("`{op}` on integers") },
                        );
                        return Level::Error;
                    }
                };
                match value {
                    Some(value) => self.checked_int(Const::Int(Poly::constant(value)), ty, span),
                    None => self.overflow(span, "a constant", ty),
                }
            }
            ((Const::Bool(a), _), (Const::Bool(b), _)) => {
                let value = match op {
                    BinOp::And => a && b,
                    BinOp::Or => a || b,
                    BinOp::Eq => a == b,
                    BinOp::Ne => a != b,
                    _ => {
                        let op = bin_op_text(op);
                        self.error(span, SemaErrorKind::NotTypeLevel { what: format!("`{op}` on `bool`") });
                        return Level::Error;
                    }
                };
                Level::Const(Const::Bool(value), ConstTy::Bool)
            }
            ((a, at), (b, bt))
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && at == bt
                    && !matches!(a, Const::Param(_))
                    && !matches!(b, Const::Param(_)) =>
            {
                let equal = a == b;
                Level::Const(Const::Bool(if op == BinOp::Eq { equal } else { !equal }), ConstTy::Bool)
            }
            _ => {
                let op = bin_op_text(op);
                self.error(span, SemaErrorKind::SymbolicOperation { op });
                Level::Error
            }
        }
    }

    fn cast(&mut self, inner: ExprId, ty: ExprId, span: Span) -> Level {
        let target = self.expect_type(ty);
        let TyKind::Int(int) = *self.db.ty(target) else {
            if *self.db.ty(target) == TyKind::Error {
                return Level::Error;
            }
            let what = format!("a cast to `{}`", self.db.display_ty(target));
            self.error(span, SemaErrorKind::NotTypeLevel { what });
            return Level::Error;
        };
        let value = match self.eval(inner) {
            Level::Const(Const::Int(poly), _) => Const::Int(poly),
            Level::Const(Const::Bool(b), _) => Const::Int(Poly::constant(i128::from(b))),
            Level::Const(Const::Char(c), _) => Const::Int(Poly::constant(i128::from(u32::from(c)))),
            Level::Const(Const::Enum { def, variant }, _) => Const::Int(Poly::constant(self.enum_value(def, variant))),
            Level::Error => return Level::Error,
            other => {
                let found = self.describe(&other);
                self.error(span, SemaErrorKind::NotTypeLevel { what: format!("a cast of {found}") });
                return Level::Error;
            }
        };
        self.checked_int(value, ConstTy::Int(Some(int)), span)
    }

    // ---------------------------------------------------------------------
    // Expectations

    pub(crate) fn expect_type(&mut self, expr: ExprId) -> Ty {
        match self.eval(expr) {
            Level::Type(ty) => ty,
            Level::Error => self.db.error_ty(),
            Level::Ctor(def) => {
                let span = self.file.ast[expr].span;
                let name = self.db.def_name(def);
                let expected = self.db.generics(def).params.len();
                self.error(span, SemaErrorKind::MissingArgs { name, expected });
                self.db.error_ty()
            }
            Level::IntrinsicCtor(_) => {
                let span = self.file.ast[expr].span;
                let name = span.text(&self.db.sources.get(self.file.file).text).to_string();
                self.error(span, SemaErrorKind::MissingArgs { name, expected: 1 });
                self.db.error_ty()
            }
            other => {
                let span = self.file.ast[expr].span;
                let found = self.describe(&other);
                self.error(span, SemaErrorKind::ExpectedType { found });
                self.db.error_ty()
            }
        }
    }

    /// Evaluates a constant of type `ty`, which must be a valid const
    /// parameter type.
    pub(crate) fn eval_const(&mut self, expr: ExprId, ty: Ty) -> Const {
        let span = self.file.ast[expr].span;
        let Some(expected) = const_param_ty(self.db, ty) else {
            return Const::Error;
        };
        if let (ExprKind::EnumLit(name), ConstTy::Enum(def)) = (&self.file.ast[expr].kind, expected) {
            let name = *name;
            return match self.enum_variant(def, name) {
                Level::Const(value, _) => value,
                _ => Const::Error,
            };
        }
        match self.eval(expr) {
            Level::Const(value, found) => {
                let compatible = match (expected, found) {
                    (ConstTy::Int(Some(_)), ConstTy::Int(None)) => true,
                    (a, b) => a == b,
                };
                if !compatible {
                    let expected = self.db.display_ty(ty);
                    let found = format!("a constant of type `{}`", self.const_ty_name(found));
                    self.error(span, SemaErrorKind::ConstMismatch { expected, found });
                    return Const::Error;
                }
                match self.checked_int(value, expected, span) {
                    Level::Const(value, _) => value,
                    _ => Const::Error,
                }
            }
            Level::Error => Const::Error,
            other => {
                let expected = self.db.display_ty(ty);
                let found = self.describe(&other);
                self.error(span, SemaErrorKind::ConstMismatch { expected, found });
                Const::Error
            }
        }
    }

    /// Lowers the bounds inside `type(...)` or `any(...)`. A bound that is a
    /// function type, `fn(A, B): R`, is `Call(struct { A, B })` with `Output = R`.
    pub(crate) fn bounds(&mut self, exprs: &[ExprId]) -> Vec<TraitRef> {
        let mut out = Vec::new();
        for &expr in exprs {
            let span = self.file.ast[expr].span;
            if let ExprKind::FnType { params, ret } = self.file.ast[expr].kind.clone() {
                let params: Vec<FieldTy> = params
                    .iter()
                    .map(|&p| FieldTy { name: None, ty: self.expect_type(p) })
                    .collect();
                let ret = match ret {
                    Some(ret) => self.expect_type(ret),
                    None => self.ty(TyKind::Void),
                };
                let Some(call) = self.db.core_item("Call") else {
                    continue;
                };
                let args_ty = self.ty(TyKind::Struct(params));
                let output = self.db.interner.intern("Output");
                out.push(TraitRef {
                    def: call,
                    args: vec![GenericArg::Type(args_ty)],
                    bindings: vec![(output, ret)],
                });
                continue;
            }
            match self.eval(expr) {
                Level::Trait(def) => {
                    let expected = self.db.generics(def).params.len();
                    if expected != 0 {
                        let name = self.db.def_name(def);
                        self.error(span, SemaErrorKind::MissingArgs { name, expected });
                        continue;
                    }
                    out.push(TraitRef { def, args: Vec::new(), bindings: Vec::new() });
                }
                Level::TraitRef(trait_ref) => out.push(trait_ref),
                Level::Type(ty) => match self.db.ty(ty).clone() {
                    TyKind::Type(bounds) => out.extend(bounds),
                    TyKind::Error => {}
                    _ => {
                        let found = format!("the type `{}`", self.db.display_ty(ty));
                        self.error(span, SemaErrorKind::ExpectedTrait { found });
                    }
                },
                Level::Error => {}
                other => {
                    let found = self.describe(&other);
                    self.error(span, SemaErrorKind::ExpectedTrait { found });
                }
            }
        }
        out
    }

    /// Lowers `X is type(...)`, from a `where` clause.
    pub(crate) fn pred(&mut self, expr: ExprId) -> Option<Pred> {
        let span = self.file.ast[expr].span;
        let ExprKind::Is { lhs, rhs } = self.file.ast[expr].kind else {
            self.error(span, SemaErrorKind::ExpectedPredicate);
            return None;
        };
        let ty = self.expect_type(lhs);
        let bounds = self.constraint(rhs)?;
        Some(Pred { ty, bounds })
    }

    /// The bounds of a constraint such as `type(Eq)` or an alias of one.
    pub(crate) fn constraint(&mut self, expr: ExprId) -> Option<Vec<TraitRef>> {
        let span = self.file.ast[expr].span;
        match self.eval(expr) {
            Level::Type(ty) => match self.db.ty(ty).clone() {
                TyKind::Type(bounds) => Some(bounds),
                TyKind::Error => None,
                _ => {
                    let found = format!("the type `{}`", self.db.display_ty(ty));
                    self.error(span, SemaErrorKind::ExpectedTrait { found });
                    None
                }
            },
            Level::Error => None,
            other => {
                let found = self.describe(&other);
                self.error(span, SemaErrorKind::ExpectedTrait { found });
                None
            }
        }
    }
}

fn bin_op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Concat => "++",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "and",
        BinOp::Or => "or",
    }
}
