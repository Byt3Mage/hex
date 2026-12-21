//! The builtins the checker types itself (see `tables::builtins`):
//! `@field`, `@typeof`, `@tag`, `@tagname`, `@offsetof`, `@construct` and
//! `@error`; `@decls` and `@decl` are in `decls`.

use super::Checker;
use crate::{
    comptime::statics::StaticId,
    diagnostics::Reported,
    layout::LayoutKind,
    reflect::FieldValue,
    resolve::{DefId, DefKind, Res},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        tables::builtins::Special,
        thir::{FieldInit as TFieldInit, TExprId, TExprKind, TStmt},
        ty::{Field, TyId, TyKind},
    },
    syntax::{
        ast::*,
        visit::{Child, for_each_child},
    },
};

impl Checker<'_> {
    /// `@name(args)` for the special builtin `which`, declared in `core`
    /// as `def`, where a value of type `hint` is expected.
    pub(super) fn special(
        &mut self,
        expr: ExprId,
        def: DefId,
        which: Special,
        args: &[ExprId],
        hint: Option<TyId>,
    ) -> TExprId {
        match which {
            Special::Field => self.field_builtin(expr, args, hint),
            Special::TypeOf => self.typeof_value(expr, args),
            Special::Tag | Special::TagName => self.tag(expr, def, which, args),
            Special::OffsetOf => self.offsetof(expr, def, args),
            Special::Construct => self.construct(expr, args),
            Special::Error => self.error_builtin(expr, def, args),
            Special::Decls => self.decls_builtin(expr, def, args),
            Special::Decl => self.decl_builtin(expr, args, hint),
        }
    }

    /// `@offsetof(T, f)`: the byte offset of the field `f` of the struct or
    /// union `T` names, where `f` is a `Field` computed at compile time
    /// (`described_field`). A union's variants all start at its payload.
    /// One that depends on generic parameters is checked again for each
    /// instance, once `T` and `f` are known.
    fn offsetof(&mut self, expr: ExprId, def: DefId, args: &[ExprId]) -> TExprId {
        let ret = self.db.fn_sig(def).ret;
        let &[ty_arg, field] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs { name: "offsetof", expected: "a type and a `Field`" },
            );
        };
        let span = self.span(expr);
        let ty = self.lower_ty(ty_arg);
        let field_ty = crate::reflect::field_ty(self.db);
        let key = match self.comptime_key(field, Some(field_ty)) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if let Err(reported) = self.comptime_typed(key) {
            return self.error_node(span, reported);
        }
        if self.depends(key) || (self.inst.is_none() && self.db.types.mentions_params(ty)) {
            return self.deferred(expr, ret);
        }
        if let TyKind::Error(reported) = self.kind(ty) {
            return self.error_node(span, reported);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let (index, _, _) = match self.described_field(expr, field, ty, value) {
            Ok(found) => found,
            Err(reported) => return self.error_node(span, reported),
        };
        let layout = self.db.layout(ty);
        let offset = match &layout.kind {
            LayoutKind::Fields(offsets) => offsets.get(index as usize).copied(),
            LayoutKind::Union(union) => Some(union.payload),
            LayoutKind::Zero => Some(0),
            _ => None,
        };
        let Some(offset) = offset else {
            let reported = self.internal(span, "a field of a struct or union is not in its layout");
            return self.error_node(span, reported);
        };
        self.int_node(offset, ret, span)
    }

    /// `@field(x, f)`: the field of `x` that the `Field` `f`, computed at
    /// compile time, names (`described_field`), read as `x.name` reads it:
    /// through references, as a place, and as an optional for a union
    /// field. One whose `Field` depends on generic parameters, or that
    /// uses a `Field` from a description on a value whose type does, is
    /// checked again for each instance, once both are known. Meanwhile it
    /// has the field's type when the `Field` is known, and otherwise the
    /// type expected here, which inference may still decide.
    fn field_builtin(&mut self, expr: ExprId, args: &[ExprId], hint: Option<TyId>) -> TExprId {
        let &[base, field] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs { name: "field", expected: "a value and a `Field`" },
            );
        };
        let base = self.expr(base, None);
        let base_ty = self.ty_of(base);
        let span = self.span(expr);
        let field_ty = crate::reflect::field_ty(self.db);
        let key = match self.comptime_key(field, Some(field_ty)) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if let Err(reported) = self.comptime_typed(key) {
            return self.error_node(span, reported);
        }
        if self.depends(key) {
            let ty = hint.unwrap_or_else(|| self.fresh());
            return self.deferred(expr, ty);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let (ty, derefs) = self.strip_refs(base_ty);
        let resolved = self.resolved(ty);
        if self.inst.is_none() && self.db.types.mentions_params(resolved) {
            let listed = self.db.statics.get(value).clone();
            let owned = crate::reflect::field_value(self.db, &listed)
                .and_then(|field| Some((field.owner?, usize::try_from(field.index).ok()?)));
            if let Some((owner, index)) = owned {
                let found = match self.layout(span, owner) {
                    Ok(layout) => layout.fields.get(index).map(|&(_, field_ty)| match layout.union {
                        true => self.intern(TyKind::Optional(field_ty)),
                        false => field_ty,
                    }),
                    Err(reported) => return self.error_node(span, reported),
                };
                if let Some(found) = found {
                    return self.deferred(expr, found);
                }
            }
        }
        let (index, field_ty, union) = match self.described_field(expr, field, ty, value) {
            Ok(found) => found,
            Err(reported) => return self.error_node(span, reported),
        };
        let base = self.derefs(base, derefs);
        self.field_node(expr, base, index, field_ty, union, derefs)
    }

    /// `@construct(T, fields, values)`: a value of the struct or union `T`
    /// built field by field. `fields`, a `&[Field]` computed at compile
    /// time, names each field of a struct exactly once, in any order, or
    /// one variant of a union (`described_field`); `values`, a tuple, gives
    /// the value of the field at the same position, converted to its type.
    /// Written as a tuple literal, its elements are checked against those
    /// types and run in order, as a struct literal's fields do; any other
    /// tuple is computed once into a local, and its elements read from
    /// there. One that depends on generic parameters is checked again for
    /// each instance.
    fn construct(&mut self, expr: ExprId, args: &[ExprId]) -> TExprId {
        let &[ty_arg, fields, values] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs {
                    name: "construct",
                    expected: "a type, a `&[Field]` and a tuple of values",
                },
            );
        };
        let span = self.span(expr);
        let ty = self.lower_ty(ty_arg);
        let field_ty = crate::reflect::field_ty(self.db);
        let slice = self.intern(TyKind::Slice(field_ty));
        let fields_ty = self.intern(TyKind::Ref { mutable: false, to: slice });
        let key = match self.comptime_key(fields, Some(fields_ty)) {
            Ok(value) => value,
            Err(reported) => {
                self.check_args_loosely(&[values]);
                return self.error_node(span, reported);
            }
        };
        if let Err(reported) = self.comptime_typed(key) {
            self.check_args_loosely(&[values]);
            return self.error_node(span, reported);
        }
        if self.depends(key) || (self.inst.is_none() && self.db.types.mentions_params(ty)) {
            return self.deferred(expr, ty);
        }
        let resolved = self.resolved(ty);
        if let TyKind::Error(reported) = self.kind(resolved) {
            self.check_args_loosely(&[values]);
            return self.error_node(span, reported);
        }
        // Only a library's Rust code makes a resource (spec 12.3).
        if crate::sema::items::is_resource(self.db, resolved) {
            self.check_args_loosely(&[values]);
            let name = self.show(resolved);
            return self.fail(expr, SemaErrorKind::ResourceLiteral { name });
        }
        let layout = match self.layout(span, resolved) {
            Ok(layout) => layout,
            Err(reported) => {
                self.check_args_loosely(&[values]);
                return self.error_node(span, reported);
            }
        };
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => {
                self.check_args_loosely(&[values]);
                return self.error_node(span, reported);
            }
        };
        let listed = self.db.statics.get(value).clone();
        let Some(listed) = crate::reflect::field_values(self.db, &listed) else {
            self.check_args_loosely(&[values]);
            let reported = self.internal(span, "a `&[Field]` computed at compile time holds no fields");
            return self.error_node(span, reported);
        };
        // Each listed field, found in `T`, in the order listed.
        let mut targets: Vec<(u32, TyId)> = Vec::with_capacity(listed.len());
        let mut failed = None;
        for field in listed {
            match self.listed_field(expr, fields, resolved, field) {
                Ok((index, field_ty, _)) => {
                    if targets.iter().any(|&(seen, _)| seen == index) {
                        let name = self.show_field(&layout, index);
                        failed = Some(self.reject(fields, SemaErrorKind::Duplicate { name }));
                    }
                    targets.push((index, field_ty));
                }
                Err(reported) => failed = Some(reported),
            }
        }
        let expected = match layout.union {
            true => 1,
            false => layout.fields.len(),
        };
        if failed.is_none() && targets.len() != expected {
            let kind = match layout.union {
                true => SemaErrorKind::UnionNeedsOneField,
                false => {
                    let missing: Vec<String> = (0..layout.fields.len() as u32)
                        .filter(|index| !targets.iter().any(|&(seen, _)| seen == *index))
                        .map(|index| self.show_field(&layout, index))
                        .collect();
                    SemaErrorKind::ConstructMissing { missing: missing.join("`, `") }
                }
            };
            failed = Some(self.reject(fields, kind));
        }
        if let Some(reported) = failed {
            self.check_args_loosely(&[values]);
            return self.error_node(span, reported);
        }
        let (stmts, inits) = match self.construct_values(values, &targets) {
            Ok(found) => found,
            Err(reported) => return self.error_node(span, reported),
        };
        let kind = match layout.union {
            true => TExprKind::UnionVariant {
                index: inits[0].index,
                payload: Some(inits[0].value),
            },
            false => TExprKind::Struct { fields: self.list(&inits) },
        };
        let built = self.node_at(expr, kind, resolved);
        match stmts.is_empty() {
            true => built,
            false => self.block_node(&stmts, built),
        }
    }

    /// The values of `@construct`, one for each of `targets` (a field's
    /// position and type), with the statements that run first: none for a
    /// tuple literal, whose elements are checked in place, and the `let`
    /// of a local holding any other tuple.
    fn construct_values(
        &mut self,
        values: ExprId,
        targets: &[(u32, TyId)],
    ) -> Result<(Vec<TStmt>, Vec<TFieldInit>), Reported> {
        let ast = self.ast();
        if let ExprKind::StructLit { ty: None, fields } = &ast.ast[values].kind {
            let inits = ast.ast.list(*fields);
            if inits.iter().all(|init| matches!(init, FieldInit::Positional(_))) {
                if inits.len() != targets.len() {
                    self.check_args_loosely(&[values]);
                    let kind = SemaErrorKind::ConstructValues { fields: targets.len(), values: inits.len() };
                    return Err(self.reject(values, kind));
                }
                let mut out = Vec::with_capacity(inits.len());
                for (init, &(index, field_ty)) in inits.iter().zip(targets) {
                    let FieldInit::Positional(value) = *init else { continue };
                    let value = self.check_expr(value, field_ty);
                    out.push(TFieldInit { index, value });
                }
                return Ok((Vec::new(), out));
            }
        }
        let node = self.expr(values, None);
        let node_ty = self.ty_of(node);
        let elems: Option<Vec<TyId>> = match self.known_kind(node_ty) {
            TyKind::Record { union: false, fields } => {
                let fields = self.db.types.list(fields).to_vec();
                fields
                    .iter()
                    .enumerate()
                    .all(|(index, (field, _))| *field == Field::Index(index as u32))
                    .then(|| fields.iter().map(|&(_, ty)| ty).collect())
            }
            TyKind::Error(reported) => return Err(reported),
            _ => None,
        };
        let Some(elems) = elems else {
            let found = self.show(node_ty);
            return Err(self.reject(values, SemaErrorKind::ConstructNotTuple { found }));
        };
        if elems.len() != targets.len() {
            let kind = SemaErrorKind::ConstructValues { fields: targets.len(), values: elems.len() };
            return Err(self.reject(values, kind));
        }
        let span = self.span(values);
        let (stmt, local) = self.bind_temp(node);
        let mut out = Vec::with_capacity(elems.len());
        for (position, (&elem, &(index, field_ty))) in elems.iter().zip(targets).enumerate() {
            let read = self.local_node(local, span);
            let part = self.node(TExprKind::Field { base: read, index: position as u32 }, elem, span);
            let value = self.coerce_to(part, field_ty);
            out.push(TFieldInit { index, value });
        }
        Ok((vec![stmt], out))
    }

    /// The name field `index` of a struct or union literal's `layout` is
    /// shown by.
    fn show_field(&mut self, layout: &super::construct::Layout, index: u32) -> String {
        match layout.fields.get(index as usize) {
            Some((Field::Named(name), _)) => self.db.name(*name).to_string(),
            _ => index.to_string(),
        }
    }

    /// The field of `ty`, which has no references in front, that the
    /// `Field` computed as `value` for the argument `at` names: its
    /// position and type, and whether `ty` is a union (spec 7.8.7).
    fn described_field(
        &mut self,
        expr: ExprId,
        at: ExprId,
        ty: TyId,
        value: StaticId,
    ) -> Result<(u32, TyId, bool), Reported> {
        let span = self.span(at);
        let value = self.db.statics.get(value).clone();
        match crate::reflect::field_value(self.db, &value) {
            Some(field) => self.listed_field(expr, at, ty, field),
            None => Err(self.internal(span, "a `Field` computed at compile time holds no field")),
        }
    }

    /// `described_field` for a `Field` already read. One taken from a
    /// description reaches the field it was taken from, whatever its
    /// visibility, but only on the type it belongs to, and only while its
    /// name and type are still that field's. One made by `Field::def`
    /// names a field as `x.name` does, visibility included, and must give
    /// that field's type.
    fn listed_field(
        &mut self,
        expr: ExprId,
        at: ExprId,
        ty: TyId,
        field: FieldValue,
    ) -> Result<(u32, TyId, bool), Reported> {
        let span = self.span(at);
        let ty = self.resolved(ty);
        if let TyKind::Error(reported) = self.kind(ty) {
            return Err(reported);
        }
        let Some(owner) = field.owner else {
            let name = match field.name.parse::<u32>() {
                Ok(index) => FieldName::Index { index, span },
                Err(_) => FieldName::Named(Ident { name: self.db.interner.intern(&field.name), span }),
            };
            let (index, found, union) = self.field_of(expr, ty, name)?;
            let found = self.resolved(found);
            if found != field.ty {
                let kind = SemaErrorKind::FieldTypeMismatch {
                    name: field.name,
                    given: self.show(field.ty),
                    found: self.show(found),
                };
                return Err(self.reject(at, kind));
            }
            return Ok((index, found, union));
        };
        if owner != ty {
            let kind = SemaErrorKind::FieldOfOtherType {
                name: field.name,
                owner: self.show(owner),
                ty: self.show(ty),
            };
            return Err(self.reject(at, kind));
        }
        let layout = self.layout(span, ty)?;
        let declared = usize::try_from(field.index).ok().and_then(|index| {
            layout
                .fields
                .get(index)
                .map(|&(name, field_ty)| (index, name, field_ty))
        });
        let unchanged = declared.filter(|&(_, name, field_ty)| {
            let name = match name {
                Field::Named(name) => self.db.name(name).to_string(),
                Field::Index(index) => index.to_string(),
            };
            (name == field.name) && (field_ty == field.ty)
        });
        match unchanged {
            Some((index, _, field_ty)) => Ok((index as u32, field_ty, layout.union)),
            None => {
                let kind = SemaErrorKind::ChangedField { name: field.name, ty: self.show(ty) };
                Err(self.reject(at, kind))
            }
        }
    }

    /// `@error(msg)`: a compile error with the message `msg`, a `&str`
    /// computed at compile time, reported here when this code is checked.
    /// One whose message depends on generic parameters is checked, and so
    /// reported, for each instance; an instance's errors get a note at the
    /// use that made it (`mir::mono`). It never gives a value.
    fn error_builtin(&mut self, expr: ExprId, def: DefId, args: &[ExprId]) -> TExprId {
        let &[msg] = args else {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs { name: "error", expected: "a message" },
            );
        };
        let span = self.span(expr);
        let str_ty = self.prim(crate::sema::ty::Prim::Str);
        let str_ref = self.intern(TyKind::Ref { mutable: false, to: str_ty });
        let key = match self.comptime_key(msg, Some(str_ref)) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        if let Err(reported) = self.comptime_typed(key) {
            return self.error_node(span, reported);
        }
        if self.depends(key) {
            let never = self.db.fn_sig(def).ret;
            return self.deferred(expr, never);
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return self.error_node(span, reported),
        };
        let Some(message) = self.db.statics.get(value).clone().text(self.db) else {
            let reported = self.internal(span, "a `&str` computed at compile time holds no text");
            return self.error_node(span, reported);
        };
        let reported = self.error(span, SemaErrorKind::UserError { message });
        self.error_node(span, reported)
    }

    /// `@typeof(e)` used as a value: a type, which only code that runs at
    /// compile time can hold.
    fn typeof_value(&mut self, expr: ExprId, args: &[ExprId]) -> TExprId {
        if args.len() != 1 {
            self.check_args_loosely(args);
            return self.fail(
                expr,
                SemaErrorKind::SpecialArgs { name: "typeof", expected: "one expression" },
            );
        }
        if !self.comptime {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAtRunTime { what });
        }
        self.type_as_value(expr)
    }

    /// `@tag(x)`: the active variant of a union, or `@tagname(x)`: that of
    /// a union or a plain enum, through any number of references. The
    /// result has the type `core` declares for it.
    fn tag(&mut self, expr: ExprId, def: DefId, which: Special, args: &[ExprId]) -> TExprId {
        let (name, expected) = match which {
            Special::Tag => ("tag", "a union"),
            _ => ("tagname", "a union or a plain enum"),
        };
        let &[value] = args else {
            self.check_args_loosely(args);
            return self.fail(expr, SemaErrorKind::SpecialArgs { name, expected: "one value" });
        };
        let node = self.expr(value, None);
        let value_ty = self.ty_of(node);
        let (ty, derefs) = self.strip_refs(value_ty);
        let (union, enumeration) = match self.kind(ty) {
            TyKind::Named { def, .. } => (
                matches!(self.db.adt(def).kind, AdtKind::Union(_)),
                self.db.def(def).kind == DefKind::Enum,
            ),
            TyKind::Record { union, .. } => (union, false),
            TyKind::Enum { .. } => (false, true),
            TyKind::Error(reported) => {
                let span = self.span(expr);
                return self.error_node(span, reported);
            }
            _ => (false, false),
        };
        let allowed = match which {
            Special::Tag => union,
            _ => union || enumeration,
        };
        if !allowed {
            let ty = self.show(ty);
            return self.fail(value, SemaErrorKind::NoTag { name, expected, ty });
        }
        let node = self.derefs(node, derefs);
        let kind = match which {
            Special::Tag => TExprKind::Tag(node),
            _ => TExprKind::TagName(node),
        };
        let ret = self.db.fn_sig(def).ret;
        self.node_at(expr, kind, ret)
    }

    /// Gives every `@typeof(e)` inside the type written as `ty` the type
    /// of `e`, for `lower_ty`. `e` is checked but never evaluated, so the
    /// body's locals may be named in it even in code computed on its own.
    pub(super) fn type_operands(&mut self, ty: ExprId) {
        crate::stack::deep(|| self.type_operands_at(ty))
    }

    /// `type_operands`, one level of the type at a time.
    fn type_operands_at(&mut self, ty: ExprId) {
        if let Some(args) = self.typeof_args(ty) {
            let ast = self.ast();
            let args = &args;
            let found = match ast.ast.list(*args)[..] {
                [operand] => {
                    self.unevaluated += 1;
                    let found = self.expr(operand, None);
                    self.unevaluated -= 1;
                    let found = self.ty_of(found);
                    self.resolved(found)
                }
                _ => {
                    self.check_args_loosely(ast.ast.list(*args));
                    let kind = SemaErrorKind::SpecialArgs { name: "typeof", expected: "one expression" };
                    let reported = self.reject(ty, kind);
                    self.error_ty(reported)
                }
            };
            self.typeofs.insert(ty, found);
            return;
        }
        if self.computes_type(ty) {
            if let Some(found) = self.type_value(ty) {
                self.type_values.insert(ty, found);
            }
            return;
        }
        let ast = self.ast();
        let mut children = Vec::new();
        for_each_child(&ast.ast, ty, |child| {
            if let Child::Expr(child) = child {
                children.push(child);
            }
        });
        for child in children {
            self.type_operands(child);
        }
    }

    /// Whether the part `expr` of a written type reads a compile-time
    /// value instead of spelling a type, and so is computed at compile
    /// time: a name bound to a `comptime for` or `comptime match` item, a
    /// field, element or unwrapped optional (`f.ty`, `types[0]`), a call
    /// of a method or of a computed function, a builtin other than
    /// `@typeof`, a dereference, `comptime e`, or a block, `if` or `match`.
    /// A name or path applied to arguments is a type constructor or type
    /// function, which `Lower` reads.
    fn computes_type(&self, expr: ExprId) -> bool {
        let ast = &self.parsed.ast;
        match &ast[expr].kind {
            ExprKind::Name(_) => match self.res.names.get(&expr) {
                Some(Res::Local(local)) => self.item_of(*local).is_some(),
                _ => false,
            },
            ExprKind::Call { callee, inferred: None, .. } => matches!(
                ast[*callee].kind,
                ExprKind::Field { .. }
                    | ExprKind::Index { .. }
                    | ExprKind::Unwrap(_)
                    | ExprKind::Paren(_)
                    | ExprKind::Call { .. }
                    | ExprKind::Builtin { .. }
            ),
            ExprKind::Unary { op, .. } => matches!(op, UnOp::Deref | UnOp::Comptime),
            ExprKind::Builtin { .. } => !self.is_typeof(expr),
            ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. } => true,
            _ => false,
        }
    }

    /// The type that `expr`, a part of a written type, computes at compile
    /// time; `None` when it computes a value of another type, which is a
    /// value in the type, such as an array length, and is left to `Lower`.
    /// One that depends on generic parameters outside a region checked per
    /// instance is an error, since nothing knows it until an instance does.
    fn type_value(&mut self, expr: ExprId) -> Option<TyId> {
        let span = self.span(expr);
        let key = match self.comptime_key(expr, None) {
            Ok(key) => key,
            Err(reported) => return Some(self.error_ty(reported)),
        };
        let typed = match self.comptime_typed(key) {
            Ok(typed) => typed,
            Err(reported) => return Some(self.error_ty(reported)),
        };
        let computed = self.computed_ty(&typed, span);
        if !self.is_type(computed) {
            return None;
        }
        if self.depends(key) {
            let what = self.text(expr);
            let reported = self.reject(expr, SemaErrorKind::GenericComputedType { what });
            return Some(self.error_ty(reported));
        }
        let value = match self.compute(key) {
            Ok(value) => value,
            Err(reported) => return Some(self.error_ty(reported)),
        };
        // A `type` value holds the index of the type it names (see
        // `comptime::type_value`).
        let bits = self.db.statics.get(value).bits();
        match u32::try_from(bits).ok().and_then(|index| self.db.types.ty_at(index)) {
            Some(ty) => Some(ty),
            None => {
                let reported = self.internal(span, "a computed `type` value names no type");
                Some(self.error_ty(reported))
            }
        }
    }
}
