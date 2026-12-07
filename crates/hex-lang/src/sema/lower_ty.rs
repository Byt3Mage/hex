//! Turns types written in the source into `TyId`s. Types are ordinary
//! expressions in the AST (`&mut [T]`, `Grid(f32, 8)`, `type(Ord)`), so this
//! module walks an expression and builds the matching `TyKind`, using name
//! resolution to know what each name means.
//!
//! One `Lower` lowers the types of one definition: the names in an
//! expression are looked up in that definition's resolution. Errors are
//! collected in `diagnostics`; a type that cannot be lowered becomes
//! `TyId::ERROR`, so one mistake gives one message.
//!
//! Besides types, this module lowers trait references (`Ord`,
//! `FromResidual(?never)`, `fn(int): bool` in a bound) and values used in
//! types (the `W * H` in `[T; W * H]`).

use std::{collections::HashMap, rc::Rc};

use super::{
    alias::Alias,
    display,
    errors::SemaErrorKind,
    items,
    poly::{Poly, PolyOp},
    predicates, sized,
    subst::Subst,
    traits,
    ty::{Arg, Field, GenericId, List, Prim, TraitRef, TraitRefId, TyId, TyKind},
};
use crate::{
    comptime::{InType, TypeValue},
    db::{Db, ParsedFile},
    diagnostics::Diagnostic,
    layout,
    mir::instance::{Instance, InstanceId, Item},
    resolve::{Builtin, DefId, DefKind, DefResolution, Res},
    source::FileId,
    syntax::{ast::*, span::Span, symbol::Symbol},
};

pub struct Lower<'db> {
    pub db: &'db mut Db,
    /// The definition whose resolution gives names their meaning.
    pub owner: DefId,
    file: FileId,
    parsed: Rc<ParsedFile>,
    res: Rc<DefResolution>,
    pub diagnostics: Vec<Diagnostic>,
    /// True while lowering the header of the impl `owner`, where `Self` is
    /// what is being defined and so cannot be used.
    pub in_impl_header: bool,
    /// The type of each `@typeof(e)` in the type being lowered, filled in
    /// by the body checker, which alone can type `e`. Outside a body it is
    /// empty, and `@typeof` is an error.
    pub typeofs: HashMap<ExprId, TyId>,
    /// While `items::generics` lowers the owner's generic parameters, the
    /// bounds of those lowered so far, so a bound can name an earlier
    /// parameter's associated type, as `F` names `I::Item` in
    /// `impl<I: type(Iterator), F: type(Call(struct { I::Item }))>`.
    pub earlier: Option<Vec<List<TraitRefId>>>,
}

impl<'db> Lower<'db> {
    pub fn new(db: &'db mut Db, owner: DefId) -> Lower<'db> {
        let file = db.def(owner).file;
        let parsed = db.file_ast(file);
        let res = db.resolve_def(owner);
        Lower {
            db,
            owner,
            file,
            parsed,
            res,
            diagnostics: Vec::new(),
            in_impl_header: false,
            typeofs: HashMap::new(),
            earlier: None,
        }
    }

    /// The AST of the definition's file. Returned as an `Rc` so it can be
    /// read while `self` is borrowed mutably.
    pub fn ast(&self) -> Rc<ParsedFile> {
        self.parsed.clone()
    }

    pub fn error(&mut self, span: Span, kind: SemaErrorKind) {
        self.diagnostics.push(Diagnostic::sema(self.file, span, kind));
    }

    /// Reports `kind` at `expr` and returns the error type.
    pub(super) fn fail(&mut self, expr: ExprId, kind: SemaErrorKind) -> TyId {
        let span = self.parsed.ast[expr].span;
        self.error(span, kind);
        TyId::ERROR
    }

    /// The source text of `expr`, for messages.
    pub(super) fn text(&self, expr: ExprId) -> String {
        let span = self.parsed.ast[expr].span;
        self.db.sources.get(self.file).text[span.range()].to_string()
    }

    pub(super) fn intern(&mut self, kind: TyKind) -> TyId {
        self.db.types.intern(kind)
    }

    // ---------------------------------------------------------------------
    // Types

    /// A type in a place that holds its value, such as a parameter, a
    /// field or an array's element: it must have a size (`sema::sized`).
    /// An unsized type there, a library's resource type among them, is
    /// reported and becomes the error type.
    pub fn value_ty(&mut self, expr: ExprId) -> TyId {
        let ty = self.ty(expr);
        if layout::is_unsized(self.db, ty) || items::is_resource(self.db, ty) {
            let ty = display::show(self.db, ty);
            return self.fail(expr, SemaErrorKind::Unsized { ty });
        }
        ty
    }

    pub fn ty(&mut self, expr: ExprId) -> TyId {
        let parsed = self.ast();
        match &parsed.ast[expr].kind {
            ExprKind::Paren(inner) => self.ty(*inner),
            ExprKind::Name(_) | ExprKind::SelfType => self.named(expr, &[]),
            ExprKind::Path { base, name } => self.path(expr, *base, *name),
            // Only a name can be applied to type arguments, as `List(int)`;
            // anything else in front of the parentheses names no type.
            ExprKind::Call { callee, inferred: None, args }
                if matches!(parsed.ast[*callee].kind, ExprKind::Name(_) | ExprKind::Path { .. }) =>
            {
                self.named(*callee, parsed.ast.list(*args))
            }
            ExprKind::Unary { op, operand } => {
                let make: fn(TyId) -> TyKind = match op {
                    UnOp::Ref => |to| TyKind::Ref { mutable: false, to },
                    UnOp::RefMut => |to| TyKind::Ref { mutable: true, to },
                    UnOp::RawPtr => TyKind::Raw,
                    UnOp::Optional => TyKind::Optional,
                    _ => return self.not_a_type(expr),
                };
                // A reference may point at an unsized type; an optional
                // holds its value.
                let inner = match op {
                    UnOp::Optional => self.value_ty(*operand),
                    _ => self.ty(*operand),
                };
                if inner == TyId::ERROR {
                    return inner;
                }
                self.intern(make(inner))
            }
            ExprKind::Array(elems) if elems.len() == 1 => {
                let elem = self.value_ty(parsed.ast.list(*elems)[0]);
                if elem == TyId::ERROR {
                    return elem;
                }
                self.intern(TyKind::Slice(elem))
            }
            ExprKind::ArrayRepeat { elem, len: written } => {
                let elem = self.value_ty(*elem);
                if elem == TyId::ERROR {
                    return elem;
                }
                let len = self.value(*written).unwrap_or_else(|| Poly::constant(0));
                if let Some(value) = len.as_constant()
                    && value < 0
                {
                    return self.fail(*written, SemaErrorKind::NegativeLength { value });
                }
                let len = self.db.types.intern_poly(len);
                self.intern(TyKind::Array(elem, len))
            }
            ExprKind::FnType { params, ret } => {
                let params: Vec<TyId> = parsed.ast.list(*params).iter().map(|&p| self.value_ty(p)).collect();
                let params = self.db.types.intern_list(&params);
                let ret = match ret {
                    Some(ret) => self.value_ty(*ret),
                    None => self.db.types.prim(Prim::Void),
                };
                self.intern(TyKind::Fn { params, ret })
            }
            ExprKind::StructType { fields } => self.record(parsed.ast.list(*fields), false),
            ExprKind::UnionType { fields } => self.record(parsed.ast.list(*fields), true),
            ExprKind::EnumType { backing, variants } => {
                let (backing, variants) = self.enum_parts(*backing, parsed.ast.list(*variants));
                let variants = self.db.types.intern_list(&variants);
                self.intern(TyKind::Enum { backing, variants })
            }
            ExprKind::TypeType { bounds } => {
                let bounds = self.bounds(parsed.ast.list_or_empty(*bounds));
                let bounds: Vec<_> = bounds.into_iter().map(|b| self.db.types.intern_trait_ref(b)).collect();
                let bounds = self.db.types.intern_list(&bounds);
                self.intern(TyKind::Type(bounds))
            }
            ExprKind::Builtin { name, .. } if self.db.name(name.name) == "typeof" => match self.typeofs.get(&expr) {
                Some(&ty) => ty,
                None => self.fail(expr, SemaErrorKind::TypeOfOutsideBody),
            },
            ExprKind::Error => TyId::ERROR,
            _ => self.not_a_type(expr),
        }
    }

    fn not_a_type(&mut self, expr: ExprId) -> TyId {
        let what = self.text(expr);
        self.fail(expr, SemaErrorKind::NotAType { what })
    }

    /// A name used as a type, possibly applied to arguments: `int`, `T`,
    /// `Self`, `List(int)`, `any(Draw)`.
    fn named(&mut self, name: ExprId, args: &[ExprId]) -> TyId {
        let Some(&res) = self.res.names.get(&name) else {
            // A path through a type, such as `String::new`, is left to the
            // type checker, so name resolution reported nothing; applied to
            // arguments in a type, it names no type. Other unresolved names
            // were already reported by name resolution.
            let parsed = self.ast();
            if let ExprKind::Path { base, .. } = parsed.ast[name].kind
                && self.res.names.contains_key(&base)
            {
                return self.not_a_type(name);
            }
            return TyId::ERROR;
        };
        if let Res::Builtin(Builtin::Any) = res {
            let traits = self.bounds(args);
            let traits = super::traits::object_traits(self.db, traits);
            return self.intern(TyKind::Any(traits));
        }
        if let Res::Def(def) = res
            && matches!(self.db.def(def).kind, DefKind::Struct | DefKind::Union | DefKind::Enum)
        {
            // A wrong number of arguments was reported; the type is an error,
            // so nothing that uses it is reported again.
            let Some(args) = self.args(name, def, args) else { return TyId::ERROR };
            let at = (self.file, self.parsed.ast[name].span);
            if let Some(failed) = predicates::check(self.db, def, args, Some(at)) {
                self.diagnostics.push(failed);
            }
            let ty = self.intern(TyKind::Named { def, args });
            return self.sized_args(name, ty, args);
        }
        if let Res::Def(def) = res
            && self.db.def(def).kind == DefKind::Fn
        {
            return self.type_call(name, def, args);
        }
        if let Res::Def(def) = res
            && self.db.def(def).kind == DefKind::Const
            && !self.db.generics(def).params.is_empty()
        {
            return self.const_call(name, def, args);
        }
        if !args.is_empty() {
            let name_text = self.text(name);
            return self.fail(
                name,
                SemaErrorKind::WrongArgCount { name: name_text, expected: 0, found: args.len() },
            );
        }
        match res {
            Res::Builtin(builtin) => match builtin_prim(builtin) {
                Some(prim) => self.db.types.prim(prim),
                None => self.not_a_type(name),
            },
            Res::Generic { owner, index } => {
                let param = GenericId { owner, index };
                if items::param_is_type(self.db, param) {
                    self.intern(TyKind::Param(param))
                } else {
                    self.not_a_type(name)
                }
            }
            Res::SelfType(owner) => self.self_ty(name, owner),
            Res::Def(def) if self.db.def(def).kind == DefKind::Const => self.type_const(name, def),
            Res::Def(_) | Res::Local(_) => self.not_a_type(name),
        }
    }

    /// `ty`, a named type applied to `args`, unless an unsized argument
    /// makes it hold an unsized value, as `List(str)` does; that is
    /// reported, and the type is an error.
    fn sized_args(&mut self, at: ExprId, ty: TyId, args: List<Arg>) -> TyId {
        let unsized_arg = (0..args.len()).any(|i| match self.db.types.at(args, i) {
            Arg::Ty(arg) => layout::is_unsized(self.db, arg) || sized::unsized_part(self.db, arg).is_some(),
            Arg::Value(_) => false,
        });
        if !unsized_arg {
            return ty;
        }
        match sized::unsized_part(self.db, ty) {
            Some(part) => {
                let (ty, part) = (display::show(self.db, ty), display::show(self.db, part));
                self.fail(at, SemaErrorKind::HoldsUnsized { ty, part })
            }
            None => ty,
        }
    }

    /// `F(args)` where `F` is a type function, a function that returns
    /// `type` and takes only comptime parameters: it is run at compile time
    /// with `args`, and its result is the type.
    fn type_call(&mut self, name: ExprId, def: DefId, args: &[ExprId]) -> TyId {
        let sig = self.db.fn_sig(def);
        let generics = self.db.generics(def);
        let returns_type = matches!(self.db.types.kind(sig.ret), TyKind::Type(_));
        let all_comptime = generics.params.iter().all(|param| param.position.is_some());
        if !returns_type || !sig.params.is_empty() || !all_comptime || items::generic_parent(self.db, def).is_some() {
            return self.not_a_type(name);
        }
        if generics.params.len() != args.len() {
            let name_text = self.text(name);
            let (expected, found) = (generics.params.len(), args.len());
            return self.fail(name, SemaErrorKind::WrongArgCount { name: name_text, expected, found });
        }
        let mut lowered = Vec::with_capacity(args.len());
        for (param, &arg) in generics.params.iter().zip(args) {
            let arg = match param.is_type(self.db) {
                true => Arg::Ty(self.ty(arg)),
                false => match self.value(arg) {
                    Some(value) => Arg::Value(self.db.types.intern_poly(value)),
                    None => return TyId::ERROR,
                },
            };
            lowered.push(arg);
        }
        let generic = lowered.iter().any(|&arg| match arg {
            Arg::Ty(ty) => self.db.types.mentions_params(ty),
            Arg::Value(value) => self.db.types.poly(value).mentions(&|_| true),
        });
        // Arguments that depend on generic parameters have no values yet:
        // the call is kept, and runs once a substitution gives them.
        if generic {
            let args = self.db.types.intern_list(&lowered);
            return self.intern(TyKind::Call { def, args });
        }
        let args = self.db.types.intern_list(&lowered);
        let instance = Instance { item: Item::Def(def), args };
        let id = self.db.instances.intern(instance);
        self.computed_type(name, id)
    }

    /// `C(args)`, a constant with parameters used as a type (spec 7.6). A
    /// transparent one is its value with `args` put in, in generic code
    /// too. A computed one runs at compile time once no argument depends on
    /// a generic parameter, and until then is a `TyKind::Call`, known by
    /// its declared bound.
    fn const_call(&mut self, name: ExprId, def: DefId, args: &[ExprId]) -> TyId {
        let is_type = self
            .db
            .const_type(def)
            .is_some_and(|ty| matches!(self.db.types.kind(ty), TyKind::Type(_)));
        if !is_type {
            return self.not_a_type(name);
        }
        // A wrong number of arguments was reported.
        let Some(args) = self.args(name, def, args) else { return TyId::ERROR };
        let erroneous = self.db.types.list(args).contains(&Arg::Ty(TyId::ERROR));
        if erroneous {
            return TyId::ERROR;
        }
        let generic = self.db.types.list(args).iter().any(|&arg| match arg {
            Arg::Ty(ty) => self.db.types.mentions_params(ty),
            Arg::Value(value) => self.db.types.poly(value).mentions(&|_| true),
        });
        if !generic {
            self.const_bounds(name, def, args);
        }
        match self.db.alias(def) {
            Some(Alias::Transparent(value)) => Subst::of_params(&self.db.types, def, args).ty(self.db, value),
            Some(Alias::Computed) if generic => self.intern(TyKind::Call { def, args }),
            Some(Alias::Computed) => {
                let id = self.db.instances.intern(Instance { item: Item::Def(def), args });
                self.computed_type(name, id)
            }
            // Asked while working out whether `def` is transparent, as when
            // its own type uses it.
            None => {
                let name_text = self.text(name);
                self.fail(name, SemaErrorKind::CyclicConstant { name: name_text })
            }
        }
    }

    /// Reports each bound on the parameters of the constant `def` that its
    /// concrete arguments `args` do not satisfy.
    fn const_bounds(&mut self, at: ExprId, def: DefId, args: List<Arg>) {
        let subst = Subst::of_params(&self.db.types, def, args);
        let generics = self.db.generics(def);
        for (index, param) in generics.params.iter().enumerate() {
            let Some(bounds) = param.bounds(self.db) else { continue };
            let param_ty = self.intern(TyKind::Param(GenericId { owner: def, index: index as u32 }));
            let ty = subst.ty(self.db, param_ty);
            for i in 0..bounds.len() {
                let bound = self.db.types.trait_ref(self.db.types.at(bounds, i));
                let bound = subst.trait_ref(self.db, bound);
                if traits::satisfies(self.db, bound, ty) == Some(false) {
                    let (ty, bound) = (display::show(self.db, ty), display::show_trait(self.db, bound));
                    self.fail(at, SemaErrorKind::Unsatisfied { ty, bound });
                }
            }
        }
    }

    /// A constant of type `type` used as a type.
    fn type_const(&mut self, name: ExprId, def: DefId) -> TyId {
        let is_type = self
            .db
            .const_type(def)
            .is_some_and(|ty| matches!(self.db.types.kind(ty), TyKind::Type(_)));
        if !is_type {
            return self.not_a_type(name);
        }
        if !items::identity_args(self.db, def).is_empty() {
            let what = "a generic constant used as a type";
            return self.fail(name, SemaErrorKind::NeedsComptime { what });
        }
        let id = self
            .db
            .instances
            .intern(Instance { item: Item::Def(def), args: List::EMPTY });
        self.computed_type(name, id)
    }

    /// The type the instance `id` computes, for the type written at `at`.
    fn computed_type(&mut self, at: ExprId, id: InstanceId) -> TyId {
        match self.db.type_value(id) {
            TypeValue::Type(ty) => ty,
            TypeValue::Failed(Some(diagnostic)) => {
                if !self.diagnostics.contains(&diagnostic) {
                    self.diagnostics.push(diagnostic);
                }
                TyId::ERROR
            }
            TypeValue::Failed(None) => TyId::ERROR,
            TypeValue::Cycle => {
                let span = self.ast().ast[at].span;
                let kind = crate::comptime::errors::ComptimeErrorKind::ConstCycle;
                self.diagnostics.push(Diagnostic::comptime(self.file, span, kind));
                TyId::ERROR
            }
        }
    }

    /// The arguments of the named type or trait `def`, checked against its
    /// generic parameters. `None` after reporting a wrong number of them.
    fn args(&mut self, at: ExprId, def: DefId, args: &[ExprId]) -> Option<List<Arg>> {
        let generics = self.db.generics(def);
        if generics.params.len() != args.len() {
            let name = self.text(at);
            let (expected, found) = (generics.params.len(), args.len());
            self.fail(at, SemaErrorKind::WrongArgCount { name, expected, found });
            return None;
        }
        let mark = self.db.types.begin();
        for (param, &arg) in generics.params.iter().zip(args) {
            let arg = match param.is_type(self.db) {
                true => Arg::Ty(self.ty(arg)),
                false => {
                    let value = self.value(arg).unwrap_or_else(|| Poly::constant(0));
                    Arg::Value(self.db.types.intern_poly(value))
                }
            };
            self.db.types.push(arg);
        }
        Some(self.db.types.finish(mark))
    }

    /// `Self` inside the struct, union, enum, trait or impl `owner`.
    fn self_ty(&mut self, at: ExprId, owner: DefId) -> TyId {
        match self.db.def(owner).kind {
            DefKind::Trait => self.intern(TyKind::Param(GenericId { owner, index: GenericId::SELF })),
            DefKind::Impl if self.in_impl_header && owner == self.owner => {
                self.fail(at, SemaErrorKind::SelfInImplHeader)
            }
            DefKind::Impl => self.db.impl_header(owner).self_ty,
            _ => {
                let args = items::own_args(self.db, owner);
                let args = self.db.types.intern_list(&args);
                self.intern(TyKind::Named { def: owner, args })
            }
        }
    }

    /// `base::name` used as a type: a type reached through modules, or an
    /// associated type.
    fn path(&mut self, expr: ExprId, base: ExprId, name: Ident) -> TyId {
        if self.res.names.contains_key(&expr) {
            return self.named(expr, &[]);
        }
        // `Self::Output` inside a trait impl is that impl's own definition.
        if let Some(&Res::SelfType(owner)) = self.res.names.get(&base)
            && self.db.def(owner).kind == DefKind::Impl
            && let Some(item) = items::child_named(self.db, owner, name.name, DefKind::Const)
        {
            return items::assoc_value(self.db, item);
        }
        self.assoc_path(expr, base, name)
    }

    /// An anonymous `struct { ... }` or `union { ... }`. A union field with
    /// no type has type `void`.
    fn record(&mut self, decls: &[FieldDecl], union: bool) -> TyId {
        let fields = self.fields(decls);
        let fields = self.db.types.intern_list(&fields);
        self.intern(TyKind::Record { union, fields })
    }

    /// The fields of a struct or union, named or positional, with duplicate
    /// names reported.
    pub fn fields(&mut self, decls: &[FieldDecl]) -> Vec<(Field, TyId)> {
        let mut fields: Vec<(Field, TyId)> = Vec::with_capacity(decls.len());
        for (index, decl) in decls.iter().enumerate() {
            let field = match decl.name {
                Some(name) => Field::Named(name.name),
                None => Field::Index(index as u32),
            };
            if fields.iter().any(|(f, _)| *f == field) {
                let name = self
                    .db
                    .name(decl.name.expect("positional fields are distinct").name)
                    .to_string();
                self.error(decl.span, SemaErrorKind::DuplicateField { name });
            }
            let ty = match decl.ty {
                Some(ty) => self.value_ty(ty),
                None => self.db.types.prim(Prim::Void),
            };
            fields.push((field, ty));
        }
        fields
    }

    /// The backing type and variant values of an enum. The backing type
    /// defaults to `int`; a variant without `= value` takes the previous
    /// value plus one, starting at zero.
    pub fn enum_parts(&mut self, backing: Option<ExprId>, variants: &[Variant]) -> (TyId, Vec<(Symbol, i64)>) {
        let backing_ty = match backing {
            Some(expr) => {
                let ty = self.ty(expr);
                let is_int = matches!(self.db.types.kind(ty), TyKind::Prim(p) if p.is_int());
                if !is_int && ty != TyId::ERROR {
                    self.fail(expr, SemaErrorKind::BadEnumBacking);
                }
                ty
            }
            None => self.db.types.prim(Prim::I64),
        };
        let mut out: Vec<(Symbol, i64)> = Vec::with_capacity(variants.len());
        let mut next: i64 = 0;
        for variant in variants {
            let value = match variant.value {
                None => next,
                Some(expr) => match self.value(expr).map(|v| v.as_constant()) {
                    Some(Some(value)) => value,
                    Some(None) => {
                        let what = "a variant value that depends on a generic parameter";
                        self.fail(expr, SemaErrorKind::NeedsComptime { what });
                        next
                    }
                    // Already reported; the stand-in value is not checked
                    // for duplicates, so one mistake gives one message.
                    None => {
                        out.push((variant.name.name, next));
                        next = next.wrapping_add(1);
                        continue;
                    }
                },
            };
            if out.iter().any(|(_, v)| *v == value) {
                self.error(variant.span, SemaErrorKind::DuplicateVariantValue { value });
            }
            out.push((variant.name.name, value));
            next = value.wrapping_add(1);
        }
        (backing_ty, out)
    }

    // ---------------------------------------------------------------------
    // Values in types

    /// A value used in a type: an array length or a value argument. These
    /// are integer arithmetic over literals, constants, value parameters
    /// and plain enum variants. Constants are computed at compile time;
    /// sums and products are polynomials, and the other operations opaque
    /// terms. Anything else needs compile-time evaluation of an
    /// expression. `None` means the error is already reported.
    /// The value of the constant `def`, named by `expr` inside a type.
    /// It is computed at compile time; see `comptime::const_in_type`.
    fn constant(&mut self, expr: ExprId, def: DefId) -> Option<Poly> {
        match self.db.const_in_type(def) {
            InType::Value(value) => Some(Poly::constant(value)),
            // Reported with the constant.
            InType::Failed => None,
            InType::NotScalar => {
                let what = self.text(expr);
                self.fail(expr, SemaErrorKind::NotAValue { what });
                None
            }
            InType::Generic => {
                self.fail(
                    expr,
                    SemaErrorKind::NeedsComptime { what: "a generic constant used in a type" },
                );
                None
            }
        }
    }

    pub fn value(&mut self, expr: ExprId) -> Option<Poly> {
        let parsed = self.ast();
        let kind = &parsed.ast[expr].kind;
        let value = match kind {
            ExprKind::Paren(inner) => return self.value(*inner),
            ExprKind::Lit(Lit::Int(value)) => i64::try_from(*value).ok().map(Poly::constant),
            ExprKind::Lit(Lit::Bool(value)) => Some(Poly::constant(i64::from(*value))),
            ExprKind::Lit(Lit::Char(value)) => Some(Poly::constant(i64::from(u32::from(*value)))),
            ExprKind::Unary { op: UnOp::Neg, operand } => Poly::constant(0).sub(&self.value(*operand)?),
            ExprKind::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul),
                lhs,
                rhs,
            } => {
                let (lhs, rhs) = (self.value(*lhs)?, self.value(*rhs)?);
                match op {
                    BinOp::Add => lhs.add(&rhs),
                    BinOp::Sub => lhs.sub(&rhs),
                    _ => lhs.mul(&rhs),
                }
            }
            // The other integer operations: computed on constants, kept as
            // opaque terms over parameters (see `poly`).
            ExprKind::Binary { op, lhs, rhs } if poly_op(*op).is_some() => {
                let op = poly_op(*op).expect("checked by the guard");
                let (lhs, rhs) = (self.value(*lhs)?, self.value(*rhs)?);
                Poly::op_at(op, &lhs, &rhs, Some((self.file, parsed.ast[expr].span)))
            }
            ExprKind::Name(_) => match self.res.names.get(&expr) {
                Some(&Res::Generic { owner, index }) if !items::param_is_type(self.db, GenericId { owner, index }) => {
                    Some(Poly::param(GenericId { owner, index }))
                }
                // Unresolved names were already reported by name resolution.
                None => return None,
                Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Const => {
                    return self.constant(expr, def);
                }
                Some(_) => {
                    let what = self.text(expr);
                    self.fail(expr, SemaErrorKind::NotAValue { what });
                    return None;
                }
            },
            ExprKind::Path { .. } if matches!(self.res.names.get(&expr), Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Const) =>
            {
                let Some(&Res::Def(def)) = self.res.names.get(&expr) else { unreachable!("checked by the guard") };
                return self.constant(expr, def);
            }
            ExprKind::Path { base, name } => match self.res.names.get(base) {
                Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Enum => {
                    match items::variant_value(self.db, def, name.name) {
                        Some(value) => Some(Poly::constant(value)),
                        None => {
                            let what = self.text(expr);
                            self.fail(expr, SemaErrorKind::NotAValue { what });
                            return None;
                        }
                    }
                }
                _ => {
                    self.fail(expr, SemaErrorKind::NeedsComptime { what: "this value" });
                    return None;
                }
            },
            ExprKind::Error => return None,
            _ => {
                self.fail(expr, SemaErrorKind::NeedsComptime { what: "this value" });
                return None;
            }
        };
        if value.is_none() {
            self.fail(expr, SemaErrorKind::ValueOverflow);
        }
        value
    }

    // ---------------------------------------------------------------------
    // Traits

    /// The traits listed in `type(...)` or `any(...)`.
    pub fn bounds(&mut self, exprs: &[ExprId]) -> Vec<TraitRef> {
        exprs.iter().filter_map(|&e| self.trait_ref(e)).collect()
    }

    /// A trait, possibly applied to arguments, or the function-type sugar
    /// `fn(A, B): R` for `Call(struct { A, B })` with `Output = R`.
    pub fn trait_ref(&mut self, expr: ExprId) -> Option<TraitRef> {
        let parsed = self.ast();
        let (name, args): (ExprId, &[ExprId]) = match &parsed.ast[expr].kind {
            ExprKind::Paren(inner) => return self.trait_ref(*inner),
            ExprKind::FnType { params, ret } => return self.call_sugar(parsed.ast.list(*params), *ret),
            ExprKind::Call { callee, inferred: None, args } => (*callee, parsed.ast.list(*args)),
            ExprKind::Name(_) | ExprKind::Path { .. } => (expr, &[]),
            ExprKind::Error => return None,
            _ => {
                let what = self.text(expr);
                self.fail(expr, SemaErrorKind::NotATrait { what });
                return None;
            }
        };
        match self.res.names.get(&name) {
            Some(&Res::Def(def)) if self.db.def(def).kind == DefKind::Trait => {
                let args = self.args(name, def, args)?;
                Some(TraitRef { def, args, assoc: List::EMPTY })
            }
            None => None,
            Some(_) => {
                let what = self.text(name);
                self.fail(name, SemaErrorKind::NotATrait { what });
                None
            }
        }
    }

    fn call_sugar(&mut self, params: &[ExprId], ret: Option<ExprId>) -> Option<TraitRef> {
        let call = self.db.core_item("Call").expect("core declares Call");
        let output_name = self.db.interner.intern("Output");
        let output = items::child_named(self.db, call, output_name, DefKind::Const).expect("Call declares Output");
        let fields: Vec<(Field, TyId)> = params
            .iter()
            .enumerate()
            .map(|(i, &p)| (Field::Index(i as u32), self.ty(p)))
            .collect();
        let fields = self.db.types.intern_list(&fields);
        let args = self.intern(TyKind::Record { union: false, fields });
        let ret = match ret {
            Some(ret) => self.ty(ret),
            None => self.db.types.prim(Prim::Void),
        };
        Some(TraitRef {
            def: call,
            args: self.db.types.intern_list(&[Arg::Ty(args)]),
            assoc: self.db.types.intern_list(&[(output, ret)]),
        })
    }
}

/// The primitive a built-in type name stands for. `any` is not a primitive
/// and is handled where it is applied to its traits.
fn builtin_prim(builtin: Builtin) -> Option<Prim> {
    Some(match builtin {
        Builtin::Bool => Prim::Bool,
        Builtin::Char => Prim::Char,
        Builtin::Void => Prim::Void,
        Builtin::Never => Prim::Never,
        Builtin::I8 => Prim::I8,
        Builtin::I16 => Prim::I16,
        Builtin::I32 => Prim::I32,
        Builtin::I64 | Builtin::Int => Prim::I64,
        Builtin::U8 => Prim::U8,
        Builtin::U16 => Prim::U16,
        Builtin::U32 => Prim::U32,
        Builtin::U64 | Builtin::Uint => Prim::U64,
        Builtin::F32 => Prim::F32,
        Builtin::F64 | Builtin::Float => Prim::F64,
        Builtin::Str => Prim::Str,
        Builtin::Any => return None,
    })
}

/// The opaque-term operation of a binary operator, for the operators a
/// value in a type may use beyond `+`, `-` and `*`.
fn poly_op(op: BinOp) -> Option<PolyOp> {
    Some(match op {
        BinOp::Div => PolyOp::Div,
        BinOp::Rem => PolyOp::Rem,
        BinOp::Shl => PolyOp::Shl,
        BinOp::Shr => PolyOp::Shr,
        BinOp::BitAnd => PolyOp::BitAnd,
        BinOp::BitOr => PolyOp::BitOr,
        BinOp::BitXor => PolyOp::BitXor,
        _ => return None,
    })
}
