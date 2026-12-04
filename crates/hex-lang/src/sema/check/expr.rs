//! Expressions: the dispatch over every kind of expression, and the simple
//! kinds that need no file of their own: literals, names, blocks and `let`,
//! field access, indexing, and unwrapping.

use super::{Checker, LiteralUse};
use crate::{
    resolve::{DefKind, LocalId, Res},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        subst::Subst,
        tables::intrinsics::Intrinsic,
        thir::{FieldAccess, Value},
        ty::{Arg, Field, GenericId, Prim, TyId, TyKind, VarKind},
    },
    syntax::ast::*,
};

impl Checker<'_> {
    /// The type of `expr`. `hint` is the type the context expects, if any:
    /// literals such as `null` and `.{ ... }` take it, and blocks and
    /// branches convert their value to it. The caller converts the result
    /// to what it needs.
    pub(super) fn expr(&mut self, expr: ExprId, hint: Option<TyId>) -> TyId {
        if self.comptime
            && hint.is_some_and(|hint| {
                let hint = self.resolved(hint);
                self.is_type(hint)
            })
            && self.reads_as_type(expr)
        {
            let ty = self.type_as_value(expr);
            return self.record(expr, ty);
        }
        let ast = self.ast();
        let ty = match &ast.ast[expr].kind {
            ExprKind::Lit(lit) => self.literal(expr, *lit, hint),
            ExprKind::Name(_) => self.name_value(expr, &[]),
            ExprKind::Path { base, name } => self.path_value(expr, *base, *name, &[]),
            ExprKind::Field { base, name } => self.field(expr, *base, *name),
            ExprKind::OptField { base, name } => self.opt_field(expr, *base, *name),
            ExprKind::Call { callee, inferred, args } => self.call(expr, *callee, inferred.as_deref(), args, hint),
            ExprKind::Builtin { name, args } => self.builtin(expr, *name, args, hint),
            ExprKind::Index { base, index } => self.index(expr, *base, *index),
            ExprKind::Unwrap(base) => self.unwrap(expr, *base),
            ExprKind::StructLit { ty, fields } => self.struct_lit(expr, *ty, fields, hint),
            ExprKind::EnumLit(name) => self.enum_lit(expr, *name, hint),
            ExprKind::Array(elems) => self.array(elems, hint),
            ExprKind::ArrayRepeat { elem, len } => self.array_repeat(*elem, *len, hint),
            ExprKind::Range { start, end, inclusive } => self.range(*start, *end, *inclusive),
            ExprKind::Unary { op, operand } => self.unary(expr, *op, *operand, hint),
            ExprKind::Binary { op, lhs, rhs } => self.binary(expr, *op, *lhs, *rhs),
            ExprKind::Cast { expr: value, ty } => self.cast(expr, *value, *ty),
            ExprKind::Assign { lhs, rhs } => self.assign(*lhs, *rhs),
            ExprKind::CompoundAssign { op, lhs, rhs } => self.compound_assign(expr, *op, *lhs, *rhs),
            ExprKind::Catch { lhs, binding, handler } => self.catch(*lhs, *binding, *handler),
            ExprKind::Paren(inner) => self.expr(*inner, hint),
            ExprKind::Block(block) => self.block(block, hint),
            ExprKind::Unsafe(block) => {
                self.unsafe_depth += 1;
                let ty = self.block(block, hint);
                self.unsafe_depth -= 1;
                ty
            }
            ExprKind::If { cond, then, otherwise } => self.if_expr(*cond, then, *otherwise, hint),
            ExprKind::Match { scrutinee, arms } => self.match_expr(expr, *scrutinee, arms, hint),
            ExprKind::While { cond, body, .. } => self.while_loop(expr, *cond, body),
            ExprKind::For { pat, iter, body, .. } => self.for_loop(expr, *pat, *iter, body),
            ExprKind::Loop { body, .. } => self.loop_expr(expr, body, hint),
            ExprKind::Break { value, .. } => self.break_expr(expr, *value),
            ExprKind::Continue { .. } => self.prim(Prim::Never),
            ExprKind::Return(value) => self.return_expr(expr, *value),
            ExprKind::Closure { params, ret, body } => self.closure(expr, params, *ret, *body, hint),
            ExprKind::Is { lhs, rhs } => self.is_test(expr, *lhs, *rhs),
            ExprKind::SelfType
            | ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::EnumType { .. }
            | ExprKind::TypeType { .. } => self.type_as_value(expr),
            ExprKind::Error => TyId::ERROR,
        };
        self.record(expr, ty)
    }

    /// A type written where a value is needed: a value of type `type` in
    /// code that runs at compile time, an error anywhere else.
    pub(super) fn type_as_value(&mut self, expr: ExprId) -> TyId {
        if !self.comptime {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAsValue { what });
        }
        let ty = self.lower_ty(expr);
        self.t().values.insert(expr, Value::Type(ty));
        self.intern(TyKind::Type(Box::new([])))
    }

    /// Whether `expr` is written as a type, though it could also read as a
    /// value: `[T; 4]` is an array type or an array, `&T` a reference type
    /// or a borrow, `Vec(int)` a type or a call. Where a `type` is
    /// expected it is read as the type.
    fn reads_as_type(&self, expr: ExprId) -> bool {
        let ast = &self.parsed.ast;
        let names_type = |name: ExprId| match self.res.names.get(&name) {
            Some(Res::Def(def)) => matches!(self.db.def(*def).kind, DefKind::Struct | DefKind::Union | DefKind::Enum),
            Some(Res::Builtin(builtin)) => *builtin == crate::resolve::Builtin::Any,
            _ => false,
        };
        match &ast[expr].kind {
            ExprKind::ArrayRepeat { .. } => true,
            ExprKind::Array(elems) => elems.len() == 1,
            ExprKind::Unary { op, .. } => matches!(op, UnOp::Ref | UnOp::RefMut | UnOp::RawPtr | UnOp::Optional),
            ExprKind::Call { callee, .. } => names_type(*callee),
            ExprKind::Paren(inner) => self.reads_as_type(*inner),
            _ => false,
        }
    }

    // ---------------------------------------------------------------------
    // Literals

    fn literal(&mut self, expr: ExprId, lit: Lit, hint: Option<TyId>) -> TyId {
        match lit {
            Lit::Int(value) => {
                // Its range is checked once its type is known; a `-` in
                // front marks it negative first.
                self.literals
                    .push(LiteralUse { frame: self.frame, expr, value, negative: false });
                self.infer.fresh(&mut self.db.types, VarKind::Int)
            }
            Lit::Float(_) => self.infer.fresh(&mut self.db.types, VarKind::Float),
            Lit::Str(_) => {
                let str_ty = self.prim(Prim::Str);
                self.intern(TyKind::Ref { mutable: false, to: str_ty })
            }
            Lit::Char(_) => self.prim(Prim::Char),
            Lit::Bool(_) => self.prim(Prim::Bool),
            Lit::Null => match hint.map(|h| self.kind(h)) {
                Some(TyKind::Optional(_)) => self.shallow(hint.expect("matched above")),
                _ => {
                    let inner = self.fresh();
                    self.intern(TyKind::Optional(inner))
                }
            },
        }
    }

    /// Marks the integer literal `expr` as negated by a `-` in front.
    pub(super) fn negate_literal(&mut self, expr: ExprId) {
        if let Some(literal) = self.literals.iter_mut().find(|l| l.expr == expr) {
            literal.negative = !literal.negative;
        }
    }

    // ---------------------------------------------------------------------
    // Names

    /// A name used as a value. `explicit` are the arguments of explicit
    /// inference, as in `f<int>(x)`.
    pub(super) fn name_value(&mut self, expr: ExprId, explicit: &[ExprId]) -> TyId {
        let Some(&res) = self.res.names.get(&expr) else {
            // An unresolved name was reported by name resolution.
            return TyId::ERROR;
        };
        if !explicit.is_empty() && !matches!(res, Res::Def(def) if self.db.def(def).kind == DefKind::Fn) {
            let name = self.text(expr);
            return self.fail(
                expr,
                SemaErrorKind::WrongGenericCount { name, expected: 0, found: explicit.len() },
            );
        }
        match res {
            Res::Local(local) => self.local_value(expr, local),
            Res::Def(def) => self.def_value(expr, def, explicit),
            Res::Generic { owner, index } => {
                let generics = self.db.generics(owner);
                match generics.params.get(index as usize) {
                    Some(param) if !param.is_type(self.db) => {
                        let ty = param.ty;
                        self.t()
                            .values
                            .insert(expr, Value::ConstParam(GenericId { owner, index }));
                        self.sub(ty)
                    }
                    _ => self.type_as_value(expr),
                }
            }
            Res::SelfType(_) | Res::Builtin(_) => self.type_as_value(expr),
        }
    }

    /// A local used as a value. The item of an unrolled `comptime for` is
    /// its value, read as static data. In an expression computed at
    /// compile time on its own, the body's locals declared outside it have
    /// no value, so they may be named only inside `@typeof`, which
    /// evaluates nothing.
    fn local_value(&mut self, expr: ExprId, local: LocalId) -> TyId {
        if let Some(item) = self.item_of(local) {
            self.t().values.insert(expr, Value::Static(item));
            return self.db.statics.get(item).ty;
        }
        let declared = self.parsed.ast[self.res.locals[local.index()].pat].span;
        let inside = self
            .region
            .is_some_and(|region| (region.start <= declared.start) && (declared.end <= region.end));
        if self.standalone && (self.unevaluated == 0) && !inside {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::RunTimeInComptime { what });
        }
        self.t().values.insert(expr, Value::Local(local));
        self.local_ty(local)
    }

    /// An item used as a value: a function or a constant.
    pub(super) fn def_value(&mut self, expr: ExprId, def: crate::resolve::DefId, explicit: &[ExprId]) -> TyId {
        match self.db.def(def).kind {
            DefKind::Fn => self.item_value(expr, def, None, explicit),
            DefKind::Const => match self.db.const_type(def) {
                Some(ty) if !self.comptime && self.is_type(ty) => {
                    let what = self.text(expr);
                    self.fail(expr, SemaErrorKind::TypeAtRunTime { what })
                }
                Some(ty) => {
                    self.t().values.insert(expr, Value::Const(def));
                    ty
                }
                None => {
                    let name = self.text(expr);
                    self.fail(expr, SemaErrorKind::CyclicConstant { name })
                }
            },
            _ => self.type_as_value(expr),
        }
    }

    // ---------------------------------------------------------------------
    // Blocks and `let`

    /// The type of a block: its last expression's, or `void` without one,
    /// or `never` when a statement never finishes. With a hint, the last
    /// expression is converted to it and the block has the hinted type.
    pub(super) fn block(&mut self, block: &Block, hint: Option<TyId>) -> TyId {
        let ast = self.ast();
        let mut diverges = false;
        for &stmt in &block.stmts {
            match ast.ast[stmt].kind {
                StmtKind::Let { mutable, pat, ty, value } => self.let_stmt(mutable, pat, ty, value),
                StmtKind::Expr { expr, semi } => {
                    let ty = if semi {
                        self.expr(expr, None)
                    } else {
                        // A block-like statement without `;` gives nothing.
                        let void = self.prim(Prim::Void);
                        let ty = self.expr(expr, Some(void));
                        self.coerce_to(expr, ty, void);
                        ty
                    };
                    diverges |= self.kind(ty) == TyKind::Prim(Prim::Never);
                }
                StmtKind::Item(_) => {}
            }
        }
        match (block.tail, hint) {
            (Some(tail), Some(expected)) => {
                self.check_expr(tail, expected);
                expected
            }
            (Some(tail), None) => self.expr(tail, None),
            (None, _) if diverges => self.prim(Prim::Never),
            (None, Some(expected)) => {
                let void = self.prim(Prim::Void);
                let end = crate::syntax::span::Span {
                    start: block.span.end.saturating_sub(1),
                    end: block.span.end,
                };
                self.unify(end, expected, void);
                expected
            }
            (None, None) => self.prim(Prim::Void),
        }
    }

    fn let_stmt(&mut self, mutable: bool, pat: PatId, ty: Option<ExprId>, value: Option<ExprId>) {
        let declared = ty.map(|ty| self.lower_ty(ty));
        let ty = match (declared, value) {
            (Some(declared), Some(value)) => {
                self.check_expr(value, declared);
                declared
            }
            (None, Some(value)) => self.expr(value, None),
            (Some(declared), None) => declared,
            (None, None) => self.fresh(),
        };
        if mutable {
            self.mark_mutable(pat);
        }
        self.pattern(pat, ty);
        self.irrefutable
            .push(super::IrrefutableUse { frame: self.frame, pat, ty });
    }

    // ---------------------------------------------------------------------
    // Fields, indexing and unwrapping

    /// `ty` with any references in front of it looked through, and how many.
    pub(super) fn strip_refs(&mut self, ty: TyId) -> (TyId, u32) {
        let mut ty = self.shallow(ty);
        let mut derefs = 0;
        while let TyKind::Ref { to, .. } = self.kind(ty) {
            ty = self.shallow(to);
            derefs += 1;
        }
        (ty, derefs)
    }

    /// `base.name`. A struct field reads as its own type. A union field
    /// reads as an optional: the payload when that field is the union's
    /// active one, and `null` otherwise.
    fn field(&mut self, expr: ExprId, base: ExprId, name: FieldName) -> TyId {
        let base_ty = self.expr(base, None);
        let (ty, derefs) = self.strip_refs(base_ty);
        match self.field_of(expr, ty, name) {
            Some((index, field_ty, union)) => {
                self.t().fields.insert(expr, FieldAccess { index, derefs, union });
                match union {
                    true => {
                        self.check_payload_read(expr, field_ty, derefs);
                        self.intern(TyKind::Optional(field_ty))
                    }
                    false => field_ty,
                }
            }
            None => TyId::ERROR,
        }
    }

    /// `base?.name`: the field of the optional's value, as an optional. A
    /// union field is already read as an optional, so it is not wrapped a
    /// second time: `null` means either that `base` is `null` or that the
    /// field is not the active one.
    fn opt_field(&mut self, expr: ExprId, base: ExprId, name: FieldName) -> TyId {
        let base_ty = self.expr(base, None);
        let Some(inner) = self.optional_inner(base, base_ty) else { return TyId::ERROR };
        let (ty, derefs) = self.strip_refs(inner);
        match self.field_of(expr, ty, name) {
            Some((index, field_ty, union)) => {
                self.t().fields.insert(expr, FieldAccess { index, derefs, union });
                if union {
                    self.check_payload_read(expr, field_ty, derefs);
                }
                self.intern(TyKind::Optional(field_ty))
            }
            None => TyId::ERROR,
        }
    }

    /// Reading a union field is a by-value match on that variant: it
    /// copies a `Copy` payload, and moves the union when the payload is
    /// `Move`. Nothing can be moved out through a reference, so a `Move`
    /// payload reached through one is an error, as it is when a pattern
    /// binds one. Whether a by-value move is allowed where it happens is
    /// checked later, with every other move.
    pub(super) fn check_payload_read(&mut self, expr: ExprId, payload: TyId, derefs: u32) {
        if derefs == 0 {
            return;
        }
        let resolved = self.resolved(payload);
        if crate::sema::traits::copy(self.db, resolved) == Some(false) {
            self.fail(expr, SemaErrorKind::MovePayloadThroughRef);
        }
    }

    /// The `T` of an optional `?T` that `expr` has, reporting anything
    /// else.
    pub(super) fn optional_inner(&mut self, expr: ExprId, ty: TyId) -> Option<TyId> {
        match self.kind(ty) {
            TyKind::Optional(inner) => Some(inner),
            TyKind::Error => None,
            TyKind::Var(_, VarKind::Any) => {
                let span = self.span(expr);
                self.error(span, SemaErrorKind::TypeAnnotationsNeeded);
                None
            }
            _ => {
                let inner = self.fresh();
                let optional = self.intern(TyKind::Optional(inner));
                self.mismatch(self.span(expr), optional, ty);
                None
            }
        }
    }

    /// The position and type of the field `name` of `ty`, which has no
    /// references in front, and whether `ty` is a union. Reports a missing
    /// or private field.
    pub(super) fn field_of(&mut self, expr: ExprId, ty: TyId, name: FieldName) -> Option<(u32, TyId, bool)> {
        let (fields, owner, union) = match self.kind(ty) {
            TyKind::Named { def, args } => {
                let (fields, union) = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) => (fields, false),
                    AdtKind::Union(fields) => (fields, true),
                    AdtKind::Enum { .. } => (Vec::new(), false),
                };
                let mut subst = Subst::new();
                for (index, arg) in args.iter().enumerate() {
                    subst.insert(GenericId { owner: def, index: index as u32 }, arg.clone());
                }
                let fields: Vec<(Field, TyId)> = fields.iter().map(|&(f, t)| (f, subst.ty(self.db, t))).collect();
                (fields, Some(def), union)
            }
            TyKind::Record { union, fields } => (fields.to_vec(), None, union),
            TyKind::Error => return None,
            TyKind::Var(_, VarKind::Any) => {
                self.fail(expr, SemaErrorKind::TypeAnnotationsNeeded);
                return None;
            }
            _ => (Vec::new(), None, false),
        };
        let found = fields.iter().position(|(field, _)| match (field, name) {
            (Field::Named(symbol), FieldName::Named(ident)) => *symbol == ident.name,
            (Field::Index(i), FieldName::Index { index, .. }) => *i == index,
            _ => false,
        });
        let Some(index) = found else {
            let name = match name {
                FieldName::Named(ident) => self.db.name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            let ty = self.show(ty);
            self.fail(expr, SemaErrorKind::NoField { name, ty });
            return None;
        };
        if let Some(def) = owner
            && !self.field_visible(def, index)
        {
            let name = match name {
                FieldName::Named(ident) => self.db.name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            self.fail(expr, SemaErrorKind::Private { name });
        }
        Some((index as u32, fields[index].1, union))
    }

    /// Whether field `index` of the struct or union `def` is visible here.
    pub(super) fn field_visible(&mut self, def: crate::resolve::DefId, index: usize) -> bool {
        let here = self.db.def(self.owner).module;
        crate::sema::items::field_visible(self.db, def, index, here)
    }

    fn index(&mut self, expr: ExprId, base: ExprId, index: ExprId) -> TyId {
        // Read before the base is checked, which may borrow other things.
        let borrowed = self.borrowed == Some(expr);
        let base_ty = self.expr(base, None);
        let (ty, _) = self.strip_refs(base_ty);
        let elem = match self.kind(ty) {
            TyKind::Array(elem, _) | TyKind::Slice(elem) => elem,
            TyKind::Named { def, args } if self.db.adt(def).attrs.intrinsic == Some(Intrinsic::Vec) => {
                match &args[..] {
                    [Arg::Ty(elem)] => *elem,
                    _ => return TyId::ERROR,
                }
            }
            TyKind::Error => {
                self.expr(index, None);
                return TyId::ERROR;
            }
            TyKind::Var(_, VarKind::Any) => {
                self.expr(index, None);
                return self.fail(base, SemaErrorKind::TypeAnnotationsNeeded);
            }
            _ => {
                let index_ty = self.expr(index, None);
                let ty = self.show(ty);
                let index = self.show(index_ty);
                return self.fail(expr, SemaErrorKind::NotIndexable { ty, index });
            }
        };
        // Lengths and indices are `int`; a range of them takes a slice.
        let int = self.prim(Prim::I64);
        let ast = self.ast();
        if let ExprKind::Range { start, end, .. } = ast.ast[index].kind {
            for bound in [start, end].into_iter().flatten() {
                self.check_expr(bound, int);
            }
            if !borrowed {
                return self.fail(expr, SemaErrorKind::SliceNotBorrowed);
            }
            let range = self.range_type(start.is_some(), end.is_some(), false, Some(int));
            self.record(index, range);
            return self.intern(TyKind::Slice(elem));
        }
        self.check_expr(index, int);
        elem
    }

    fn unwrap(&mut self, expr: ExprId, base: ExprId) -> TyId {
        let base_ty = self.expr(base, None);
        match self.kind(base_ty) {
            TyKind::Optional(inner) => inner,
            TyKind::Error => TyId::ERROR,
            TyKind::Var(_, VarKind::Any) => self.fail(expr, SemaErrorKind::TypeAnnotationsNeeded),
            _ => {
                let ty = self.show(base_ty);
                self.fail(expr, SemaErrorKind::NoUnaryOperator { op: "!".to_string(), ty })
            }
        }
    }

    /// Whether `def` is a plain enum.
    pub(super) fn is_enum(&self, def: crate::resolve::DefId) -> bool {
        self.db.def(def).kind == DefKind::Enum
    }

    /// The variants of the enum type `ty`, named or anonymous.
    pub(super) fn enum_variants(&mut self, ty: TyId) -> Option<Vec<crate::syntax::symbol::Symbol>> {
        match self.kind(ty) {
            TyKind::Named { def, .. } if self.is_enum(def) => match &self.db.adt(def).kind {
                AdtKind::Enum { variants, .. } => Some(variants.iter().map(|(n, _)| *n).collect()),
                _ => None,
            },
            TyKind::Enum { variants, .. } => Some(variants.iter().map(|(n, _)| *n).collect()),
            _ => None,
        }
    }
}
