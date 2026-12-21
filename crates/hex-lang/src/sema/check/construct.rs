//! Literals that build a value from parts: structs and unions
//! (`P { x: 1 }`, `.{ x }`), enum variants (`.Red`), arrays (`[a, b]`,
//! `[0; 4]`), and ranges (`a..b`), which are structs of `core`.

use super::{Checker, spread::Item};
use crate::{
    diagnostics::Reported,
    lang::OpTrait,
    resolve::{DefId, DefKind, Res},
    sema::{
        alias::Alias,
        errors::SemaErrorKind,
        items::{self, AdtKind},
        subst::Subst,
        thir::{FieldInit as TFieldInit, TExprId, TExprKind},
        ty::{Arg, Field, List, Prim, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span, symbol::Symbol},
};

/// The fields a struct or union literal or pattern fills in.
pub(super) struct Layout {
    pub fields: Vec<(Field, TyId)>,
    pub union: bool,
    /// The declared type the fields belong to, for privacy; `None` for an
    /// anonymous struct or union.
    pub owner: Option<DefId>,
}

impl Checker<'_> {
    /// The type a struct literal, pattern or path names, as in `P { ... }`
    /// or `List::new`. A generic type named without arguments, as in
    /// `Pair { a: 1, b: 2 }`, gets fresh variables for them.
    pub(super) fn named_type(&mut self, expr: ExprId) -> TyId {
        let ast = self.ast();
        let bare = matches!(ast.ast[expr].kind, ExprKind::Name(_) | ExprKind::Path { .. });
        match self.res.names.get(&expr) {
            Some(&Res::Def(def))
                if bare && matches!(self.db.def(def).kind, DefKind::Struct | DefKind::Union | DefKind::Enum) =>
            {
                let args = self.fresh_args(def);
                let args = self.db.types.intern_list(&args);
                self.intern(TyKind::Named { def, args })
            }
            // A transparent constant without arguments, as in `Map::new()`,
            // takes variables for its parameters, as a generic type does.
            Some(&Res::Def(def))
                if bare && (self.db.def(def).kind == DefKind::Const) && !self.db.generics(def).params.is_empty() =>
            {
                match self.db.alias(def) {
                    Some(Alias::Transparent(value)) => {
                        let args = self.fresh_args(def);
                        let args = self.db.types.intern_list(&args);
                        Subst::of_params(&self.db.types, def, args).ty(self.db, value)
                    }
                    _ => {
                        let name = self.text(expr);
                        let expected = self.db.generics(def).params.len();
                        let span = self.span(expr);
                        let reported = self.error(span, SemaErrorKind::ParamConstWithoutArgs { name, expected });
                        self.error_ty(reported)
                    }
                }
            }
            _ => self.lower_ty(expr),
        }
    }

    /// Fresh variables for every generic parameter of `def`.
    pub(super) fn fresh_args(&mut self, def: DefId) -> Vec<Arg> {
        let generics = self.db.generics(def);
        let mut args = Vec::with_capacity(generics.params.len());
        for param in &generics.params {
            args.push(match param.is_type(self.db) {
                true => Arg::Ty(self.fresh()),
                false => Arg::Value(self.infer.fresh_value(&mut self.db.types)),
            });
        }
        args
    }

    /// The fields of a struct or union type, with its arguments filled in;
    /// the proof that why `ty` has no fields to fill is reported otherwise.
    pub(super) fn layout(&mut self, at: crate::syntax::span::Span, ty: TyId) -> Result<Layout, Reported> {
        match self.known_kind(ty) {
            TyKind::Named { def, args } => {
                let (fields, union) = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) => (fields, false),
                    AdtKind::Union(fields) => (fields, true),
                    AdtKind::Enum { .. } => return Err(self.mismatch_text(at, ty, "a struct or union")),
                };
                let subst = Subst::of_params(&self.db.types, def, args);
                let fields = fields.iter().map(|&(f, t)| (f, subst.ty(self.db, t))).collect();
                Ok(Layout { fields, union, owner: Some(def) })
            }
            TyKind::Record { union, fields } => Ok(Layout {
                fields: self.db.types.list(fields).to_vec(),
                union,
                owner: None,
            }),
            TyKind::Error(reported) => Err(reported),
            TyKind::Var(_, VarKind::Any) => Err(self.error(at, SemaErrorKind::TypeAnnotationsNeeded)),
            _ => Err(self.mismatch_text(at, ty, "a struct or union")),
        }
    }

    /// Reports that `found` was not the kind of type a literal or pattern
    /// needs, described in words.
    /// The proof, from `found` when it holds the error type already.
    pub(super) fn mismatch_text(
        &mut self,
        at: crate::syntax::span::Span,
        found: TyId,
        expected: &'static str,
    ) -> Reported {
        if let Some(reported) = self.erroneous(found) {
            return reported;
        }
        let found = self.show(found);
        self.error(at, SemaErrorKind::MismatchKind { expected, found })
    }

    // ---------------------------------------------------------------------
    // Structs and unions

    pub(super) fn struct_lit(
        &mut self,
        expr: ExprId,
        ty: Option<ExprId>,
        inits: &[FieldInit],
        hint: Option<TyId>,
    ) -> TExprId {
        // With no type given or expected, a literal of positional values
        // is a tuple of their types, and any other waits for the code after
        // it to decide its type (see `later`).
        // An optional is filled by its value, as in `let p: ?Point = .{ ... }`,
        // which the coercion to the optional then wraps.
        let hint = hint.map(|hint| match self.known_kind(hint) {
            TyKind::Optional(inner) => inner,
            _ => hint,
        });
        let expected = hint.filter(|&hint| !matches!(self.known_kind(hint), TyKind::Var(_, VarKind::Any)));
        let target = match (ty, expected) {
            (Some(ty), _) => self.named_type(ty),
            (None, Some(hint)) => self.shallow(hint),
            (None, None) if Self::is_tuple(inits) => return self.tuple_lit(expr, inits),
            (None, None) => return self.defer_literal(expr),
        };
        let span = self.span(expr);
        // Only a library's Rust code makes a resource (spec 12.3).
        let resolved = self.resolved(target);
        if items::is_resource(self.db, resolved) {
            self.check_loosely(inits);
            let name = self.show(resolved);
            return self.fail(expr, SemaErrorKind::ResourceLiteral { name });
        }
        let layout = match self.layout(span, target) {
            Ok(value) => value,
            Err(reported) => {
                self.check_loosely(inits);
                return self.error_node(span, reported);
            }
        };
        let positional = layout.fields.iter().any(|(f, _)| matches!(f, Field::Index(_)));
        if self.has_spread(inits) {
            return self.spread_lit(expr, target, &layout, positional, inits);
        }
        let mut filled = vec![false; layout.fields.len()];
        let mut values: Vec<TFieldInit> = Vec::with_capacity(inits.len());
        let mut void_variant = None;
        let mut next = 0;
        let ast = self.ast();
        for init in inits {
            let (index, value) = match *init {
                FieldInit::Named { name, value } if !positional => (self.field_index(&layout, name.name, value), value),
                FieldInit::Positional(value) if positional => {
                    next += 1;
                    ((next <= layout.fields.len()).then_some(next - 1), value)
                }
                FieldInit::Positional(value) => match ast.ast[value].kind {
                    // `.{ x }` is `.{ x: x }`, or a void union variant: a
                    // union's `void` field written alone builds its variant
                    // whatever `x` means here (spec 9.9.2), as `.{ idle }`
                    // does beside a local `idle` and `.{ bool }` beside the
                    // type; any other field is one when no `x` is in scope.
                    ExprKind::Name(ident) => {
                        let index = self.field_index(&layout, ident.name, value);
                        let in_scope = self.res.names.contains_key(&value);
                        if let Some(index) = index {
                            let field_ty = layout.fields[index].1;
                            let known_void = matches!(self.kind(field_ty), TyKind::Prim(Prim::Void));
                            if (layout.union && known_void) || !in_scope {
                                let void = self.prim(Prim::Void);
                                let span = self.span(value);
                                // Only a `void` field may be written alone; one
                                // whose type is still unknown becomes `void`.
                                match self.kind(field_ty) {
                                    TyKind::Prim(Prim::Void) | TyKind::Var(..) | TyKind::Error(_) => {
                                        self.unify(span, field_ty, void);
                                    }
                                    _ => {
                                        let name = self.db.name(ident.name).to_string();
                                        let _ = self.error(span, SemaErrorKind::ShorthandWithoutVariable { name });
                                    }
                                }
                                self.fill(&mut filled, index, ident.name, value);
                                void_variant = Some(index as u32);
                                continue;
                            }
                        }
                        (index, value)
                    }
                    _ => {
                        self.fail(value, SemaErrorKind::MixedFields);
                        (None, value)
                    }
                },
                FieldInit::Named { value, .. } => {
                    self.fail(value, SemaErrorKind::MixedFields);
                    (None, value)
                }
            };
            let Some(index) = index else {
                self.expr(value, None);
                continue;
            };
            let name = match layout.fields[index].0 {
                Field::Named(name) => name,
                Field::Index(_) => self.db.interner.intern(&index.to_string()),
            };
            self.fill(&mut filled, index, name, value);
            if let Some(owner) = layout.owner
                && !self.field_visible(owner, index)
            {
                let name = self.db.name(name).to_string();
                self.fail(value, SemaErrorKind::Private { name });
            }
            let value = self.check_expr(value, layout.fields[index].1);
            values.push(TFieldInit { index: index as u32, value });
        }
        if let Err(reported) = self.check_filled(expr, &layout, &filled, positional, next) {
            return self.error_node(span, reported);
        }
        let kind = match (layout.union, void_variant) {
            (true, Some(index)) => TExprKind::UnionVariant { index, payload: None },
            (true, None) => TExprKind::UnionVariant {
                index: values[0].index,
                payload: Some(values[0].value),
            },
            (false, _) => TExprKind::Struct { fields: self.list(&values) },
        };
        self.node(kind, target, span)
    }

    /// Whether a value of `inits` is a spread.
    fn has_spread(&self, inits: &[FieldInit]) -> bool {
        let ast = self.ast();
        inits.iter().any(
            |init| matches!(init, FieldInit::Positional(value) if matches!(ast.ast[*value].kind, ExprKind::Spread(_))),
        )
    }

    /// A literal of type `target`, with fields `layout`, whose positional
    /// values include spreads (spec 9.9.4): each spread fills as many
    /// fields as its tuple has elements. Only a struct with positional
    /// fields takes them.
    fn spread_lit(
        &mut self,
        expr: ExprId,
        target: TyId,
        layout: &Layout,
        positional: bool,
        inits: &[FieldInit],
    ) -> TExprId {
        let span = self.span(expr);
        let mut values = Vec::with_capacity(inits.len());
        let mut mixed = None;
        for init in inits {
            match *init {
                FieldInit::Positional(value) => values.push(value),
                FieldInit::Named { value, .. } => {
                    self.expr(value, None);
                    mixed = Some(self.reject(value, SemaErrorKind::MixedFields));
                }
            }
        }
        if !positional || layout.union {
            self.check_args_loosely(&values);
            let ast = self.ast();
            let mut found = mixed;
            for &value in &values {
                if matches!(ast.ast[value].kind, ExprKind::Spread(_)) {
                    found = Some(self.reject(value, SemaErrorKind::SpreadHere));
                }
            }
            let reported = found.unwrap_or_else(|| self.internal(span, "a literal with a spread has none"));
            return self.error_node(span, reported);
        }
        let items = match self.expand(&values) {
            Ok(Some(items)) => items,
            Ok(None) => return self.deferred(expr, target),
            Err(reported) => {
                self.check_args_loosely(&values);
                return self.error_node(span, reported);
            }
        };
        if let Some(reported) = mixed {
            self.items_loosely(&items);
            return self.error_node(span, reported);
        }
        if items.items.len() != layout.fields.len() {
            let (expected, found) = (layout.fields.len(), items.items.len());
            self.items_loosely(&items);
            return self.fail(expr, SemaErrorKind::WrongFieldCount { expected, found });
        }
        if let Some(owner) = layout.owner {
            for (index, item) in items.items.iter().enumerate() {
                if self.field_visible(owner, index) {
                    continue;
                }
                let at = match *item {
                    Item::Written(value) => value,
                    Item::Element { spread, .. } => items.spreads[spread].expr,
                };
                let name = index.to_string();
                self.fail(at, SemaErrorKind::Private { name });
            }
        }
        let params: Vec<TyId> = layout.fields.iter().map(|&(_, ty)| ty).collect();
        let (nodes, prelude) = self.check_items(&params, &items);
        let values: Vec<TFieldInit> = nodes
            .into_iter()
            .enumerate()
            .map(|(index, value)| TFieldInit { index: index as u32, value })
            .collect();
        let values = self.list(&values);
        let node = self.node(TExprKind::Struct { fields: values }, target, span);
        self.with_prelude(prelude, node)
    }

    /// Whether a literal with no type to fill can be a tuple: it gives at
    /// least one value, and every value by position.
    fn is_tuple(inits: &[FieldInit]) -> bool {
        !inits.is_empty() && inits.iter().all(|init| matches!(init, FieldInit::Positional(_)))
    }

    /// `.{ a, b }` with no type to fill: a tuple whose fields have the
    /// types of `a` and `b`.
    fn tuple_lit(&mut self, expr: ExprId, inits: &[FieldInit]) -> TExprId {
        if self.has_spread(inits) {
            return self.spread_tuple(expr, inits);
        }
        let mut values = Vec::with_capacity(inits.len());
        let mut fields = Vec::with_capacity(inits.len());
        for (index, init) in inits.iter().enumerate() {
            // `is_tuple` let only positional fields through.
            let FieldInit::Positional(value) = *init else {
                let span = self.span(expr);
                let reported = self.internal(span, "a tuple literal has a named field");
                return self.error_node(span, reported);
            };
            // Name resolution leaves a bare name here unreported, as it
            // could have been a void union variant.
            if matches!(self.ast().ast[value].kind, ExprKind::Name(_)) && !self.res.names.contains_key(&value) {
                let name = self.text(value);
                self.fail(value, SemaErrorKind::UnknownName { name });
            }
            let value = self.expr(value, None);
            fields.push((Field::Index(index as u32), self.ty_of(value)));
            values.push(TFieldInit { index: index as u32, value });
        }
        let fields = self.db.types.intern_list(&fields);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let values = self.list(&values);
        self.node_at(expr, TExprKind::Struct { fields: values }, ty)
    }

    /// `tuple_lit` with spreads among the values: a tuple of each written
    /// value's type and each spread element's.
    fn spread_tuple(&mut self, expr: ExprId, inits: &[FieldInit]) -> TExprId {
        let span = self.span(expr);
        let values: Vec<ExprId> = inits
            .iter()
            .filter_map(|init| match *init {
                FieldInit::Positional(value) => Some(value),
                FieldInit::Named { .. } => None,
            })
            .collect();
        let ast = self.ast();
        for &value in &values {
            if matches!(ast.ast[value].kind, ExprKind::Name(_)) && !self.res.names.contains_key(&value) {
                let name = self.text(value);
                self.fail(value, SemaErrorKind::UnknownName { name });
            }
        }
        let items = match self.expand(&values) {
            Ok(Some(items)) => items,
            Ok(None) => {
                let ty = self.fresh();
                return self.deferred(expr, ty);
            }
            Err(reported) => {
                self.check_args_loosely(&values);
                return self.error_node(span, reported);
            }
        };
        let params: Vec<TyId> = items.items.iter().map(|_| self.fresh()).collect();
        let (nodes, prelude) = self.check_items(&params, &items);
        let mut fields = Vec::with_capacity(nodes.len());
        let mut inits = Vec::with_capacity(nodes.len());
        for (index, value) in nodes.into_iter().enumerate() {
            fields.push((Field::Index(index as u32), self.ty_of(value)));
            inits.push(TFieldInit { index: index as u32, value });
        }
        let fields = self.db.types.intern_list(&fields);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let inits = self.list(&inits);
        let node = self.node_at(expr, TExprKind::Struct { fields: inits }, ty);
        self.with_prelude(prelude, node)
    }

    /// The position of the field `name`, reporting it at `at` when there is
    /// none.
    pub(super) fn field_index(&mut self, layout: &Layout, name: Symbol, at: ExprId) -> Option<usize> {
        let found = layout.fields.iter().position(|(f, _)| *f == Field::Named(name));
        if found.is_none() {
            let name = self.db.name(name).to_string();
            let ty = match layout.owner {
                Some(def) => crate::sema::display::def_name(self.db, def),
                None => "this struct".to_string(),
            };
            self.fail(at, SemaErrorKind::NoField { name, ty });
        }
        found
    }

    /// Marks field `index` as given, reporting a field given twice.
    fn fill(&mut self, filled: &mut [bool], index: usize, name: Symbol, at: ExprId) {
        if filled[index] {
            let name = self.db.name(name).to_string();
            self.fail(at, SemaErrorKind::Duplicate { name });
        }
        filled[index] = true;
    }

    /// Reports fields a struct literal leaves out, or a union literal that
    /// does not give exactly one. A struct with fields missing still has
    /// its type, so what uses it is checked, but a union without exactly
    /// one variant has nothing to build: the error is the proof of that.
    fn check_filled(
        &mut self,
        expr: ExprId,
        layout: &Layout,
        filled: &[bool],
        positional: bool,
        given: usize,
    ) -> Result<(), Reported> {
        let count = filled.iter().filter(|f| **f).count();
        if layout.union {
            if count != 1 {
                return Err(self.reject(expr, SemaErrorKind::UnionNeedsOneField));
            }
            return Ok(());
        }
        if positional {
            if given != layout.fields.len() {
                let (expected, found) = (layout.fields.len(), given);
                let _ = self.reject(expr, SemaErrorKind::WrongFieldCount { expected, found });
            }
            return Ok(());
        }
        let missing: Vec<String> = layout
            .fields
            .iter()
            .zip(filled)
            .filter(|(_, filled)| !**filled)
            .filter_map(|((field, _), _)| match field {
                Field::Named(name) => Some(format!("`{}`", self.db.name(*name))),
                Field::Index(_) => None,
            })
            .collect();
        if !missing.is_empty() {
            let names = missing.join(", ");
            let _ = self.reject(expr, SemaErrorKind::MissingFields { names });
        }
        Ok(())
    }

    /// Checks the values of a literal whose type is unknown, so their own
    /// errors are still found.
    pub(super) fn check_loosely(&mut self, inits: &[FieldInit]) {
        for init in inits {
            let (FieldInit::Named { value, .. } | FieldInit::Positional(value)) = *init;
            self.check_args_loosely(&[value]);
        }
    }

    // ---------------------------------------------------------------------
    // Enums

    /// `.Name`: a variant of the enum the context expects.
    pub(super) fn enum_lit(&mut self, expr: ExprId, name: Ident, hint: Option<TyId>) -> TExprId {
        let Some(hint) = hint else {
            return self.fail(expr, SemaErrorKind::TypeAnnotationsNeeded);
        };
        let ty = self.shallow(hint);
        self.variant_value(expr, ty, name)
    }

    /// The variant `name` of the enum type `ty` as a value.
    pub(super) fn variant_value(&mut self, expr: ExprId, ty: TyId, name: Ident) -> TExprId {
        let Some(variants) = self.enum_variants(ty) else {
            return match self.known_kind(ty) {
                TyKind::Error(reported) => {
                    let span = self.span(expr);
                    self.error_node(span, reported)
                }
                TyKind::Var(_, VarKind::Any) => self.fail(expr, SemaErrorKind::TypeAnnotationsNeeded),
                _ => {
                    let span = self.span(expr);
                    let reported = self.mismatch_text(span, ty, "an enum");
                    self.error_node(span, reported)
                }
            };
        };
        match variants.iter().position(|v| *v == name.name) {
            Some(index) => self.node_at(expr, TExprKind::EnumVariant(index as u32), ty),
            None => {
                let name = self.db.name(name.name).to_string();
                let ty = self.show(ty);
                self.fail(expr, SemaErrorKind::NoVariant { name, ty })
            }
        }
    }

    // ---------------------------------------------------------------------
    // Arrays and ranges

    /// The element type an array literal is expected to have, if known.
    fn hinted_elem(&mut self, hint: Option<TyId>) -> Option<TyId> {
        match hint.map(|h| self.kind(h)) {
            Some(TyKind::Array(elem, _) | TyKind::Slice(elem)) => Some(elem),
            _ => None,
        }
    }

    pub(super) fn array(&mut self, expr: ExprId, elems: &[ExprId], hint: Option<TyId>) -> TExprId {
        let mut values = Vec::with_capacity(elems.len());
        let elem = match (self.hinted_elem(hint), elems.first()) {
            (Some(elem), _) => elem,
            (None, Some(&first)) => {
                let first = self.expr(first, None);
                values.push(first);
                self.ty_of(first)
            }
            (None, None) => self.fresh(),
        };
        for &value in &elems[values.len()..] {
            values.push(self.check_expr(value, elem));
        }
        let len = self.db.types.constant(i128::try_from(elems.len()).unwrap_or(i128::MAX));
        let ty = self.intern(TyKind::Array(elem, len));
        let values = self.list(&values);
        self.node_at(expr, TExprKind::Array(values), ty)
    }

    pub(super) fn array_repeat(&mut self, expr: ExprId, value: ExprId, len: ExprId, hint: Option<TyId>) -> TExprId {
        let value = match self.hinted_elem(hint) {
            Some(elem) => self.check_expr(value, elem),
            None => self.expr(value, None),
        };
        let elem = self.ty_of(value);
        // The length is part of the type, so it must be known now.
        match self.lower_value(len) {
            Ok(len) => {
                let len = self.db.types.intern_poly(len);
                let ty = self.intern(TyKind::Array(elem, len));
                self.node_at(expr, TExprKind::Repeat(value), ty)
            }
            Err(reported) => {
                let span = self.span(expr);
                self.error_node(span, reported)
            }
        }
    }

    /// A range expression `expr`, with either bound missing, or counted
    /// (`is_count`), when `end` is a count added to `start`.
    pub(super) fn range(
        &mut self,
        expr: ExprId,
        start: Option<ExprId>,
        end: Option<ExprId>,
        is_count: bool,
        inclusive: bool,
    ) -> TExprId {
        if let (true, Some(start), Some(count)) = (is_count, start, end) {
            return self.counted_range(expr, start, count, inclusive);
        }
        let start = start.map(|start| self.expr(start, None));
        let end = match (start, end) {
            (Some(start), Some(end)) => {
                let elem = self.ty_of(start);
                Some(self.check_expr(end, elem))
            }
            (None, end) => end.map(|end| self.expr(end, None)),
            (Some(_), None) => None,
        };
        let elem = start.or(end).map(|bound| self.ty_of(bound));
        let ty = self.range_type(start.is_some(), end.is_some(), inclusive, elem);
        let span = self.span(expr);
        self.range_node(ty, start, end, span)
    }

    /// `start..+count` or `start..+=count`: the range from `start` to
    /// `start + count`, with `start` read once:
    /// `{ let s = start; Range { start: s, end: s + count } }`. The
    /// addition is typed as `start + count` would be. The end has
    /// `start`'s type, and `start`, used twice, must be `Copy`.
    fn counted_range(&mut self, expr: ExprId, start: ExprId, count: ExprId, inclusive: bool) -> TExprId {
        let span = self.span(expr);
        let first = self.expr(start, None);
        let elem = self.ty_of(first);
        let (declare, local) = self.bind_temp(first);
        let lhs = self.local_node(local, span);
        let end = self.overloaded_binary(expr, BinOp::Add, OpTrait::Add, lhs, count);
        let end_ty = self.ty_of(end);
        self.unify(span, elem, end_ty);
        let resolved = self.resolved(elem);
        if crate::sema::traits::copy(self.db, resolved) == Some(false) {
            self.fail(start, SemaErrorKind::CountedRangeNotCopy);
        }
        let ty = self.range_type(true, true, inclusive, Some(elem));
        let begin = self.local_node(local, span);
        let range = self.range_node(ty, Some(begin), Some(end), span);
        self.block_node(&[declare], range)
    }

    /// A value of the core range struct `ty`, from its bounds.
    fn range_node(&mut self, ty: TyId, start: Option<TExprId>, end: Option<TExprId>, span: Span) -> TExprId {
        let fields = match self.kind(ty) {
            TyKind::Named { def, .. } => match self.db.adt(def).kind.clone() {
                AdtKind::Struct(fields) => fields,
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let mut values = Vec::with_capacity(2);
        for (name, bound) in [("start", start), ("end", end)] {
            let Some(value) = bound else { continue };
            let name = self.db.interner.intern(name);
            // Each range struct of `core` has a field for each of its
            // bounds (`range_type`).
            let Some(index) = fields.iter().position(|(field, _)| *field == Field::Named(name)) else {
                let reported = self.internal(span, "a range struct lacks a field for one of its bounds");
                return self.error_node(span, reported);
            };
            values.push(TFieldInit { index: index as u32, value });
        }
        let fields = self.list(&values);
        self.node(TExprKind::Struct { fields }, ty, span)
    }

    /// The core range struct for a range with or without each bound.
    pub(super) fn range_type(&mut self, start: bool, end: bool, inclusive: bool, elem: Option<TyId>) -> TyId {
        let ranges = self.db.lang.ranges;
        let def = match (start, end, inclusive) {
            (true, true, false) => ranges.range,
            (true, true, true) => ranges.inclusive,
            (true, false, _) => ranges.from,
            (false, true, false) => ranges.to,
            (false, true, true) => ranges.to_inclusive,
            (false, false, _) => ranges.full,
        };
        let args = match elem {
            Some(elem) => self.db.types.intern_list(&[Arg::Ty(elem)]),
            None => List::EMPTY,
        };
        self.intern(TyKind::Named { def, args })
    }
}
