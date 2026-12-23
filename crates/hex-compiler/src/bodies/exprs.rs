//! Expressions and statements (spec 9), but for calls (`calls`) and operators
//! (`ops`).

use hex_syntax::{
    ast::{self, Block, ExprId, ExprKind, FieldInit, FieldName, Ident, Lit, NumberType, StmtId, StmtKind, UnOp},
    list::List,
    span::Span,
    stack,
};

use super::{
    Around, BodyErrorKind, Checker, Deferred, DeferredKind, Loop, Number, Want, bare_name,
    coerce::Join,
    goals::GoalKind,
    lookup::{Item, Part, Shape},
    tree::{Arm, ClosureBody, Cond, Kind, Node, Stmt},
};
use crate::types::{
    closures::{CallKind, Closure},
    ty::{Arg, ClosureId, Field, TraitRef, TyId, TyKind, ValueId, VarClass},
    value::Value,
};

impl Checker<'_> {
    /// Checks `expr`. With `Want::To`, the value is converted to that type.
    pub fn expr(&mut self, expr: ExprId, want: Want) -> Node {
        let span = self.span(expr);
        let at = std::mem::replace(&mut self.at, span);
        let node = stack::deep(|| self.expr_kind(expr, want));
        let node = match want {
            Want::To(ty) => self.coerce(node, ty),
            _ => node,
        };
        self.at = at;
        node
    }

    fn expr_kind(&mut self, expr: ExprId, want: Want) -> Node {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let span = ast[expr].span;
        match ast[expr].kind {
            ExprKind::Paren(inner) => self.expr(inner, want),
            ExprKind::Lit(lit) => self.literal(lit, None, false, span),
            ExprKind::Suffixed { lit, ty } => self.literal(lit, Some(ty), false, span),
            ExprKind::Unary { op: UnOp::Neg, operand } if self.written_number(expr) => match ast[operand].kind {
                ExprKind::Lit(lit) => self.literal(lit, None, true, span),
                ExprKind::Suffixed { lit, ty } => self.literal(lit, Some(ty), true, span),
                _ => self.failed_earlier(expr),
            },
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType => match self.path(expr) {
                Item::Value(node) => node,
                Item::Fn(callee) => self.fn_value(callee, None, span),
            },
            ExprKind::Instantiate { base, inferred } => match self.path(base) {
                Item::Fn(callee) => self.fn_value(callee, Some(ast.list(inferred)), span),
                Item::Value(node) if self.is_error(self.body[node].ty) => node,
                Item::Value(_) => self.not_a_value(expr),
            },
            ExprKind::Field { base, name } => {
                let base = self.expr(base, Want::Nothing);
                let (name, at) = match name {
                    FieldName::Named(name) => (Field::Named(name.name), name.span),
                    FieldName::Index { index, span } => (Field::Index(index), span),
                };
                self.field(base, name, at, span)
            }
            ExprKind::OptField { base, name } => self.chain(base, name, None, want, span),
            ExprKind::Call { callee, inferred, args } => match ast[callee].kind {
                ExprKind::OptField { base, name } => self.chain(base, name, Some((callee, inferred, args)), want, span),
                _ => self.call(callee, inferred, args, want, span),
            },
            ExprKind::Builtin { args, .. } => self.builtin(expr, args, want, span),
            ExprKind::Index { base, index } => self.index(base, index, span),
            ExprKind::Unwrap(base) => {
                let hint = match want.ty() {
                    Some(ty) => Want::Hint(self.intern(TyKind::Optional(ty))),
                    None => Want::Nothing,
                };
                let at = ast[base].span;
                let base = self.expr(base, hint);
                let ty = self.known(self.body[base].ty, at);
                match self.kind(ty) {
                    TyKind::Optional(inner) => self.node(Kind::Unwrap(base), inner, span),
                    TyKind::Error(_) => self.node(Kind::Error, ty, span),
                    _ => {
                        let ty = self.show(ty);
                        self.fail(at, BodyErrorKind::NotOptional { ty })
                    }
                }
            }
            ExprKind::StructLit { ty, fields } => self.struct_literal(expr, ty, ast.list(fields), want, span),
            ExprKind::Variant(name) => self.variant_named(name, want, span),
            ExprKind::Array(elems) => self.array(ast.list(elems), want, span),
            ExprKind::ArrayRepeat { elem, len } => self.repeat(elem, len, want, span),
            ExprKind::Unary { op, operand } => match op {
                UnOp::Neg | UnOp::BitNot | UnOp::Not => self.unary(op, operand, want, span),
                UnOp::Try => self.try_value(operand, span),
                UnOp::Comptime => self.comptime(expr, operand, want, span),
                UnOp::Deref => {
                    let at = ast[operand].span;
                    let operand = self.expr(operand, Want::Nothing);
                    let ty = self.known(self.body[operand].ty, at);
                    match self.kind(ty) {
                        TyKind::Ref { .. } => {}
                        TyKind::Raw { .. } => {
                            if !self.in_unsafe {
                                let what = "a dereference of a raw pointer";
                                self.error(span, BodyErrorKind::NeedsUnsafe { what });
                            }
                        }
                        TyKind::Error(_) => return self.node(Kind::Error, ty, span),
                        _ => {
                            let ty = self.show(ty);
                            return self.fail(at, BodyErrorKind::NotAPointer { ty });
                        }
                    }
                    let place = self.deref_of(operand);
                    self.body[place].span = span;
                    place
                }
                UnOp::RawMut | UnOp::Optional => self.not_a_value(expr),
            },
            ExprKind::Ref { mutable, operand, .. } => {
                // `&` of a value is a value, however many there are.
                if self.is_value != Some(expr) && self.lower(|lower| lower.is_type_expr(operand)) {
                    return self.not_a_value(expr);
                }
                self.is_value = Some(operand);
                let hint = match want.ty().map(|ty| self.kind(self.behind_optional(ty))) {
                    Some(TyKind::Ref { to, .. }) => Want::Hint(to),
                    _ => Want::Nothing,
                };
                let place = self.expr(operand, hint);
                if self.is_error(self.body[place].ty) {
                    return self.node(Kind::Error, self.body[place].ty, span);
                }
                self.borrow_written(place, mutable, span)
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(expr, op, lhs, rhs, want, span),
            ExprKind::Is { .. } => {
                let kind = match self.in_comptime {
                    true => BodyErrorKind::NotYet { what: self.source(span) },
                    false => BodyErrorKind::TypeAtRunTime,
                };
                self.fail(span, kind)
            }
            ExprKind::Cast { expr: value, ty } => {
                let (ty, _) = self.written_ty(ty);
                let is_suffixed = |expr: ExprId| matches!(ast[expr].kind, ExprKind::Suffixed { .. });
                let has_type = match ast[value].kind {
                    ExprKind::Unary { op: UnOp::Neg, operand } => is_suffixed(operand),
                    _ => is_suffixed(value),
                };
                let is_number = self.written_number(value) && !has_type;
                let hint = if is_number { Want::Nothing } else { Want::Hint(ty) };
                let value = self.expr(value, hint);
                if self.is_error(ty) || self.is_error(self.body[value].ty) {
                    return self.node(Kind::Error, ty, span);
                }
                // A number written right before `as` takes its type when it can
                // (spec 7.2.4).
                let is_known = !matches!(self.kind_of(value), TyKind::Var { class: VarClass::Any, .. });
                if is_number || !is_known {
                    self.unify(self.body[value].ty, ty);
                }
                let node = self.node(Kind::Cast(value), ty, span);
                self.after.casts.push(node);
                node
            }
            ExprKind::Catch { lhs, binding, handler } => self.catch(lhs, binding, handler, span),
            ExprKind::Assign { lhs, rhs } => self.assign(lhs, rhs, span),
            ExprKind::CompoundAssign { op, lhs, rhs } => self.compound(op, lhs, rhs, span),
            ExprKind::Range { start, end, is_count, inclusive } => {
                self.range(start, end, is_count, inclusive, want, span)
            }
            ExprKind::Block(block) => self.block(&block, false, want),
            ExprKind::Unsafe(block) => self.block(&block, true, want),
            ExprKind::If { cond, then, otherwise } => self.if_expr(ast.list(cond), &then, otherwise, want, span),
            ExprKind::Match { scrutinee, arms } => {
                let value = self.expr(scrutinee, Want::Nothing);
                let mut join = Join::new(self, to(want));
                let mut out = Vec::with_capacity(arms.len());
                let mut is_open = false;
                for arm in ast.list(arms) {
                    let pat = self.matched(arm.pat, value);
                    if is_comptime(ast, arm.pat) {
                        // What it stands for is written out by the interpreter,
                        // so that it is not supported is reported already.
                        let body = self.failed_here(ast[arm.body].span);
                        out.push(Arm { pat, guard: None, body });
                        is_open = true;
                        continue;
                    }
                    let bool_ty = self.bool();
                    let guard = arm.guard.map(|guard| self.expr(guard, Want::To(bool_ty)));
                    let body = self.branch(&mut join, arm.body, want);
                    out.push(Arm { pat, guard, body });
                }
                let ty = join.finish(self);
                if is_open && (self.kind(ty) == TyKind::Never) {
                    // The arms left out may give another type.
                    return self.failed_here(span);
                }
                let node = self.node(Kind::Match { scrutinee: value, arms: out }, ty, span);
                self.after.matches.push(node);
                node
            }
            ExprKind::While { cond, body, .. } => {
                let cond = self.cond(ast.list(cond));
                self.loops.insert(expr, Loop { values: None });
                let void = self.void();
                let body = self.block(&body, false, Want::To(void));
                self.loops.remove(&expr);
                self.node(Kind::While { id: expr, cond, body }, void, span)
            }
            ExprKind::Loop { body, .. } => {
                let join = Join::new(self, to(want));
                self.loops.insert(expr, Loop { values: Some(join) });
                let void = self.void();
                let body = self.block(&body, false, Want::To(void));
                let join = self.loops.remove(&expr).and_then(|around| around.values);
                let ty = match join {
                    Some(join) => join.finish(self),
                    None => void,
                };
                self.node(Kind::Loop { id: expr, body }, ty, span)
            }
            ExprKind::For { pat, iter, body, .. } => self.for_loop(expr, pat, iter, &body, span),
            ExprKind::Break { value, .. } => self.break_loop(expr, value, span),
            ExprKind::Continue { .. } => match self.res.jumps.get(&expr) {
                Some(&target) => {
                    let never = self.never();
                    self.node(Kind::Continue { target }, never, span)
                }
                None => self.failed_earlier(expr),
            },
            ExprKind::Return(value) => {
                let ret = match self.around.last() {
                    Some(Around { ret: Some(ret) }) => *ret,
                    around => {
                        let kind = match around {
                            Some(_) => BodyErrorKind::LeavesDefer { what: "return" },
                            None => BodyErrorKind::ReturnOutside,
                        };
                        if let Some(value) = value {
                            self.expr(value, Want::Nothing);
                        }
                        return self.fail(span, kind);
                    }
                };
                let value = match value {
                    Some(value) => Some(self.expr(value, Want::To(ret))),
                    None => {
                        let void = self.void();
                        let node = self.node(Kind::Void, void, span);
                        Some(self.coerce(node, ret))
                    }
                };
                let never = self.never();
                self.node(Kind::Return(value), never, span)
            }
            ExprKind::Closure { moves, params, ret, .. } => {
                self.closure(expr, moves, ast.list(params), ret, want, span)
            }
            ExprKind::Error => self.failed_earlier(expr),
            ExprKind::ArrayType { elem, len } if !self.lower(|lower| lower.is_type_expr(elem)) => {
                let (elem, len) = (self.source(self.span(elem)), self.source(self.span(len)));
                self.fail(span, BodyErrorKind::ArrayTypeValue { elem, len })
            }
            ExprKind::View { .. }
            | ExprKind::Spread(_)
            | ExprKind::Origin(_)
            | ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::ArrayType { .. }
            | ExprKind::TypeType { .. } => self.not_a_value(expr),
        }
    }

    // ---------------------------------------------------------------------
    // Literals

    /// `lit`, of the type `suffix` when it is written with one, or `-lit` when
    /// it is a `negative` number.
    fn literal(&mut self, lit: Lit, suffix: Option<NumberType>, negative: bool, span: Span) -> Node {
        let suffix = suffix.map(|suffix| self.lower(|lower| lower.number_ty(suffix)));
        let (kind, ty) = match lit {
            Lit::Int(value) => {
                let value = i128::from(value) * (if negative { -1 } else { 1 });
                let ty = suffix.unwrap_or_else(|| self.fresh_of(VarClass::Int));
                let node = self.node(Kind::Int(value), ty, span);
                self.after.numbers.push((node, Number::Int(value)));
                return node;
            }
            Lit::Float(bits) => {
                let value = f64::from_bits(bits) * (if negative { -1.0 } else { 1.0 });
                let ty = suffix.unwrap_or_else(|| self.fresh_of(VarClass::Float));
                let node = self.node(Kind::Float(value.to_bits()), ty, span);
                self.after.numbers.push((node, Number::Float(value)));
                return node;
            }
            Lit::Str(text) => {
                let ty = self.intern(TyKind::Str);
                (Kind::Str(text), self.reference(false, ty))
            }
            Lit::Char(value) => (Kind::Char(value), self.intern(TyKind::Char)),
            Lit::Bool(value) => (Kind::Bool(value), self.bool()),
            Lit::Null => {
                let inner = self.fresh();
                (Kind::Null, self.intern(TyKind::Optional(inner)))
            }
        };
        self.node(kind, ty, span)
    }

    /// The type inside every optional of `ty`, which a literal builds before it
    /// is wrapped (spec 9.9.3).
    pub fn behind_optional(&self, ty: TyId) -> TyId {
        let mut ty = self.shallow(ty);
        while let TyKind::Optional(inner) = self.db.types.kind(ty) {
            ty = self.shallow(inner);
        }
        ty
    }

    /// `.name`, a `void` variant of the union that is expected.
    fn variant_named(&mut self, name: Ident, want: Want, span: Span) -> Node {
        let text = self.db.text(name.name).to_string();
        let Some(ty) = want.ty() else {
            return self.fail(span, BodyErrorKind::VariantNeedsType { name: text });
        };
        let mut ty = self.behind_optional(ty);
        if matches!(self.kind(ty), TyKind::Var { .. }) {
            self.select();
            ty = self.behind_optional(ty);
        }
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        if let Some(variant) = self.variant(ty, name.name) {
            return self.variant_value(ty, variant, name, span);
        }
        let kind = match self.is_union(ty) {
            true => BodyErrorKind::NoVariant { ty: self.show(ty), name: text },
            false => BodyErrorKind::VariantNeedsType { name: text },
        };
        self.fail(span, kind)
    }

    fn array(&mut self, elems: &[ExprId], want: Want, span: Span) -> Node {
        let expected = want.ty().map(|ty| self.kind(self.behind_optional(ty)));
        let elem = match expected {
            Some(TyKind::Array(elem, _) | TyKind::Slice(elem)) => Some(elem),
            _ => None,
        };
        // An element type that is not known yet only helps.
        let to = elem.filter(|&elem| !matches!(self.kind(elem), TyKind::Var { .. }));
        let want = match (to, elem) {
            (Some(to), _) => Want::To(to),
            (None, Some(hint)) => Want::Hint(hint),
            _ => Want::Nothing,
        };
        let mut join = Join::new(self, to);
        let mut nodes = Vec::with_capacity(elems.len());
        for &elem in elems {
            nodes.push(self.branch(&mut join, elem, want));
        }
        let ty = match (elems.is_empty(), elem) {
            (true, Some(elem)) => elem,
            (true, None) => self.fresh(),
            _ => join.finish(self),
        };
        let len = self.db.types.intern_value(Value::constant(nodes.len() as i128));
        let ty = self.intern(TyKind::Array(ty, len));
        self.node(Kind::Array(nodes), ty, span)
    }

    fn repeat(&mut self, elem: ExprId, len: ExprId, want: Want, span: Span) -> Node {
        let expected = want.ty().map(|ty| self.kind(self.behind_optional(ty)));
        let want = match expected {
            Some(TyKind::Array(elem, _) | TyKind::Slice(elem)) => match self.kind(elem) {
                TyKind::Var { .. } => Want::Hint(elem),
                _ => Want::To(elem),
            },
            _ => Want::Nothing,
        };
        let elem = self.expr(elem, want);
        let elem_ty = self.body[elem].ty;
        let usize_ty = self.usize();
        let len: ValueId = match self.lower(|lower| lower.value_of(len, usize_ty)) {
            Ok(len) => len,
            Err(reported) => {
                let ty = self.db.types.error(reported);
                return self.node(Kind::Error, ty, span);
            }
        };
        if let Some(def) = self.db.core_def("Copy") {
            let trait_ref = TraitRef {
                def,
                args: List::EMPTY,
                fixed: List::EMPTY,
                notrap: false,
            };
            self.implements(elem_ty, trait_ref, self.body[elem].span);
        }
        let ty = self.intern(TyKind::Array(elem_ty, len));
        self.node(Kind::Repeat { elem, len }, ty, span)
    }

    fn struct_literal(
        &mut self,
        expr: ExprId,
        ty: Option<ExprId>,
        fields: &[FieldInit],
        want: Want,
        span: Span,
    ) -> Node {
        if let (None, &[FieldInit::Default(at)]) = (ty, fields) {
            // `.{ ... }` is the default of whatever is expected, an optional
            // too (spec 9.9.6).
            let known = want.ty().filter(|&ty| !matches!(self.kind(ty), TyKind::Var { .. }));
            let ty = match (known, want.ty()) {
                (Some(ty), _) => return self.default_of(ty, at, span),
                (None, Some(ty)) => ty,
                (None, None) => self.fresh(),
            };
            let node = self.node(Kind::Error, ty, span);
            self.defer(DeferredKind::Literal { expr, node });
            return node;
        }
        if let Some(ty) = ty {
            let ty = self.open_ty(ty);
            if let Some(want) = want.ty() {
                let want = self.behind_optional(want);
                if !matches!(self.kind(want), TyKind::Var { .. }) {
                    self.unify(ty, want);
                }
            }
            let node = self.node(Kind::Error, ty, span);
            self.fill(node, ty, fields);
            return node;
        }
        let ty = want.ty().map(|ty| self.behind_optional(ty));
        if let Some(mut ty) = ty.filter(|&ty| !matches!(self.kind(ty), TyKind::Var { .. })) {
            if let TyKind::Slice(elem) = self.kind(ty) {
                // Behind `&`, it is the array that the slice is of.
                let len = self.fresh_value();
                ty = self.intern(TyKind::Array(elem, len));
            }
            let node = self.node(Kind::Error, ty, span);
            self.fill(node, ty, fields);
            return node;
        }
        let is_named = |field: &FieldInit| !matches!(field, FieldInit::Positional(_));
        if fields.is_empty() || fields.iter().any(is_named) {
            // Its type comes from how it is used (spec 7.2.3).
            let ty = match ty {
                Some(ty) => ty,
                None => self.fresh(),
            };
            let node = self.node(Kind::Error, ty, span);
            self.defer(DeferredKind::Literal { expr, node });
            return node;
        }
        let Some(nodes) = self.positional(fields, &[]) else {
            return self.failed_earlier(expr);
        };
        let tys: Vec<(Field, TyId)> = nodes
            .iter()
            .enumerate()
            .map(|(index, &node)| (Field::Index(index as u32), self.body[node].ty))
            .collect();
        let fields = self.db.types.list_of(&tys);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let nodes = nodes.into_iter().enumerate();
        let kind = Kind::Struct(nodes.map(|(index, node)| (index as u32, node)).collect());
        self.node(kind, ty, span)
    }

    /// `T::default()` for `ty`, as `...` at `at` in the literal at `span` asks.
    fn default_of(&mut self, ty: TyId, at: Span, span: Span) -> Node {
        if self.is_error(ty) {
            return self.node(Kind::Error, ty, span);
        }
        let callee = self
            .core_trait("Default")
            .and_then(|def| Ok((def, self.trait_method(def, "default", ty, List::EMPTY)?)));
        let Ok((def, callee)) = callee else { return self.failed_here(span) };
        let trait_ref = TraitRef {
            def,
            args: List::EMPTY,
            fixed: List::EMPTY,
            notrap: false,
        };
        self.implements(ty, trait_ref, at);
        self.node(Kind::Call { callee, args: Vec::new() }, ty, span)
    }

    /// Whether each of `fields`, of a literal of the type `ty`, is positional,
    /// as they must be. The first that is not is reported.
    fn all_positional(&mut self, ty: TyId, fields: &[FieldInit]) -> bool {
        for field in fields {
            match *field {
                FieldInit::Positional(_) => {}
                FieldInit::Named { name, .. } => {
                    self.no_field(ty, Field::Named(name.name), name.span);
                    return false;
                }
                FieldInit::Default(at) => {
                    let ty = self.show(ty);
                    self.error(at, BodyErrorKind::RestNeedsStruct { ty });
                    return false;
                }
            }
        }
        true
    }

    /// The values of a literal with positional fields, each for the type in
    /// `tys` at its place. `None` when a spread is not a tuple, which is
    /// reported.
    fn positional(&mut self, fields: &[FieldInit], tys: &[TyId]) -> Option<Vec<Node>> {
        let parsed = self.parsed.clone();
        let mut nodes: Vec<Node> = Vec::with_capacity(fields.len());
        for field in fields {
            let FieldInit::Positional(value) = *field else { continue };
            if let ExprKind::Spread(tuple) = parsed.ast[value].kind {
                for node in self.tuple_elements(tuple)? {
                    let node = match tys.get(nodes.len()) {
                        Some(&ty) => self.coerce(node, ty),
                        None => node,
                    };
                    nodes.push(node);
                }
                continue;
            }
            let want = tys.get(nodes.len()).map_or(Want::Nothing, |&ty| Want::To(ty));
            nodes.push(self.expr(value, want));
        }
        Some(nodes)
    }

    /// The values of a literal of an array or a vector of `elem`.
    fn elements(&mut self, fields: &[FieldInit], elem: TyId) -> Option<Vec<Node>> {
        let nodes = self.positional(fields, &vec![elem; fields.len()])?;
        // A spread may give more elements than there are fields.
        Some(nodes.into_iter().map(|node| self.coerce(node, elem)).collect())
    }

    fn defer(&mut self, kind: DeferredKind) {
        let deferred = Deferred {
            kind,
            scopes: self.scopes.clone(),
            in_unsafe: self.in_unsafe,
        };
        self.deferred.push(deferred);
    }

    /// Checks the literal `node`, now that its type is known.
    pub fn fill_literal(&mut self, expr: ExprId, node: Node) {
        let parsed = self.parsed.clone();
        let ExprKind::StructLit { fields, .. } = parsed.ast[expr].kind else { return };
        let ty = self.shallow(self.body[node].ty);
        let fields = parsed.ast.list(fields);
        match *fields {
            [FieldInit::Default(at)] => {
                let default = self.default_of(ty, at, self.body[node].span);
                self.body[node].kind = self.body[default].kind.clone();
            }
            _ => self.fill(node, ty, fields),
        }
    }

    /// Makes `node` the literal of the type `ty` with these fields.
    fn fill(&mut self, node: Node, ty: TyId, fields: &[FieldInit]) {
        let span = self.body[node].span;
        let ty = self.shallow(ty);
        let kind = self.db.types.kind(ty);
        if let TyKind::Array(elem, len) = kind {
            if !self.all_positional(ty, fields) {
                return;
            }
            let Some(nodes) = self.elements(fields, elem) else { return };
            let count = self.db.types.intern_value(Value::constant(nodes.len() as i128));
            if !self.equate_values(len, count) {
                let kind = BodyErrorKind::ArrayLength {
                    ty: self.show(ty),
                    expected: self.db.show_value(len),
                    found: nodes.len(),
                };
                self.error(span, kind);
            }
            self.body[node].kind = Kind::Array(nodes);
            return;
        }
        if let TyKind::Simd(elem, lanes) = kind {
            if !self.all_positional(ty, fields) {
                return;
            }
            let Some(nodes) = self.elements(fields, elem) else { return };
            let count = self.db.types.intern_value(Value::constant(nodes.len() as i128));
            if !self.equate_values(lanes, count) {
                let expected = self.db.show_value(lanes);
                self.error(span, BodyErrorKind::LaneCount { expected, found: nodes.len() });
            }
            self.body[node].kind = Kind::Array(nodes);
            return;
        }
        let parts = match kind {
            TyKind::Error(_) => None,
            TyKind::View { .. } => None,
            _ => self.parts(ty),
        };
        let Some(parts) = parts else {
            for field in fields {
                let (FieldInit::Positional(value) | FieldInit::Named { value, .. }) = *field else { continue };
                if !matches!(self.parsed.ast[value].kind, ExprKind::Name(_) | ExprKind::Spread(_)) {
                    self.expr(value, Want::Nothing);
                }
            }
            if !matches!(kind, TyKind::Error(_)) {
                let ty = self.show(ty);
                self.error(span, BodyErrorKind::NotAStruct { ty });
            }
            return;
        };
        let is_tuple = !parts.fields.is_empty() && parts.fields.iter().all(|part| matches!(part.name, Field::Index(_)));
        self.body[node].kind = match parts.shape {
            Shape::Union | Shape::Raw => match self.variant_literal(ty, &parts.fields, fields, span) {
                Some((variant, payload)) => Kind::Union { variant, payload },
                None => return,
            },
            _ if is_tuple => {
                let tys: Vec<TyId> = parts.fields.iter().map(|part| part.ty).collect();
                if !self.all_positional(ty, fields) {
                    return;
                }
                let Some(nodes) = self.positional(fields, &tys) else { return };
                if nodes.len() != tys.len() {
                    let kind = BodyErrorKind::TupleLength {
                        ty: self.show(ty),
                        expected: tys.len(),
                        found: nodes.len(),
                    };
                    self.error(span, kind);
                }
                let nodes = nodes.into_iter().enumerate();
                Kind::Struct(nodes.map(|(index, node)| (index as u32, node)).collect())
            }
            _ => match self.named_fields(ty, &parts.fields, fields, span) {
                (fields, Some(rest)) => Kind::Update { fields, rest },
                (fields, None) => Kind::Struct(fields),
            },
        };
    }

    fn no_field(&mut self, ty: TyId, name: Field, span: Span) {
        let kind = BodyErrorKind::NoField { ty: self.show(ty), name: self.db.show_field(name) };
        self.error(span, kind);
    }

    /// The fields of a literal of a struct with named fields, and the struct
    /// that the others come from when it ends in `...` (spec 9.9.6).
    fn named_fields(
        &mut self,
        ty: TyId,
        parts: &[Part],
        fields: &[FieldInit],
        span: Span,
    ) -> (Vec<(u32, Node)>, Option<Node>) {
        let parsed = self.parsed.clone();
        let mut out: Vec<(u32, Node)> = Vec::with_capacity(fields.len());
        let mut rest = None;
        for (place, field) in fields.iter().enumerate() {
            let (name, value) = match *field {
                FieldInit::Named { name, value } => (Some(name), value),
                FieldInit::Default(at) => {
                    rest = Some(self.default_of(ty, at, at));
                    continue;
                }
                FieldInit::Positional(value) => match parsed.ast[value].kind {
                    ExprKind::Spread(from) => {
                        if (place + 1) != fields.len() {
                            self.error(self.span(value), BodyErrorKind::RestNotLast);
                        }
                        rest = Some(self.expr(from, Want::To(ty)));
                        continue;
                    }
                    _ => (bare_name(&parsed.ast, value), value),
                },
            };
            let at = name.map_or_else(|| self.span(value), |name| name.span);
            let found = name.and_then(|name| parts.iter().position(|part| part.name == Field::Named(name.name)));
            let Some(index) = found else {
                let name = self.source(at);
                let kind = BodyErrorKind::NoField { ty: self.show(ty), name };
                self.error(at, kind);
                if !matches!(parsed.ast[value].kind, ExprKind::Name(_)) {
                    self.expr(value, Want::Nothing);
                }
                continue;
            };
            let part = parts[index];
            let index = index as u32;
            if out.iter().any(|&(other, _)| other == index) {
                self.error(at, BodyErrorKind::FieldTwice { name: self.db.show_field(part.name) });
            } else if !part.visible {
                let kind = BodyErrorKind::PrivateField {
                    ty: self.show(ty),
                    name: self.db.show_field(part.name),
                };
                self.error(at, kind);
            }
            let value = self.expr(value, Want::To(part.ty));
            out.push((index, value));
        }
        if rest.is_some() {
            return (out, rest);
        }
        let missing: Vec<String> = parts
            .iter()
            .enumerate()
            .filter(|&(index, _)| !out.iter().any(|&(other, _)| other as usize == index))
            .map(|(_, part)| self.db.show_field(part.name))
            .collect();
        if !missing.is_empty() && (out.len() == fields.len()) {
            let hidden = parts.iter().find(|part| !part.visible);
            let kind = match hidden {
                Some(part) => BodyErrorKind::PrivateField {
                    ty: self.show(ty),
                    name: self.db.show_field(part.name),
                },
                None => BodyErrorKind::MissingFields { ty: self.show(ty), names: missing.join("`, `") },
            };
            self.error(span, kind);
        }
        (out, None)
    }

    /// The one variant that a literal of a union names, with its value (spec
    /// 9.9.2). `None` for a mistake, which is reported.
    fn variant_literal(
        &mut self,
        ty: TyId,
        parts: &[Part],
        fields: &[FieldInit],
        span: Span,
    ) -> Option<(u32, Option<Node>)> {
        let parsed = self.parsed.clone();
        let &[field] = fields else {
            self.error(span, BodyErrorKind::OneVariant);
            return None;
        };
        let (name, value) = match field {
            FieldInit::Named { name, value } => (Some(name), value),
            FieldInit::Positional(value) => (bare_name(&parsed.ast, value), value),
            FieldInit::Default(_) => {
                self.error(span, BodyErrorKind::OneVariant);
                return None;
            }
        };
        let Some(name) = name else {
            self.error(self.span(value), BodyErrorKind::OneVariant);
            return None;
        };
        let Some(index) = parts.iter().position(|part| part.name == Field::Named(name.name)) else {
            let kind = BodyErrorKind::NoVariant {
                ty: self.show(ty),
                name: self.db.text(name.name).to_string(),
            };
            self.error(name.span, kind);
            return None;
        };
        let part = parts[index];
        // The mistake is reported, and the value is checked all the same.
        let _ = self.see_variant(ty, part, name);
        let value = self.expr(value, Want::To(part.ty));
        Some((index as u32, Some(value)))
    }

    fn range(
        &mut self,
        start: Option<ExprId>,
        end: Option<ExprId>,
        is_count: bool,
        inclusive: bool,
        want: Want,
        span: Span,
    ) -> Node {
        if is_count && start.is_none() {
            return self.fail(span, BodyErrorKind::CountWithoutStart);
        }
        let name = match (start, end, inclusive) {
            (Some(_), Some(_), false) => "Range",
            (Some(_), Some(_), true) => "RangeInclusive",
            (Some(_), None, _) => "RangeFrom",
            (None, Some(_), false) => "RangeTo",
            (None, Some(_), true) => "RangeToInclusive",
            (None, None, _) => "RangeFull",
        };
        let def = self.db.core_def(name);
        let hint = match want.ty().map(|ty| self.kind(self.behind_optional(ty))) {
            Some(TyKind::Named { def: own, args }) if (Some(own) == def) && (args.len() == 1) => {
                match self.db.types.at(args, 0) {
                    Arg::Ty(ty) => Want::Hint(ty),
                    _ => Want::Nothing,
                }
            }
            _ => Want::Nothing,
        };
        let start = start.map(|start| self.expr(start, hint));
        let next = start.map_or(hint, |start| Want::Hint(self.body[start].ty));
        let end = end.map(|end| self.expr(end, next));
        if let (Some(start), Some(end)) = (start, end) {
            self.same(end, self.body[start].ty);
        }
        if let (true, Some(start), Some(copy)) = (is_count, start, self.db.core_def("Copy")) {
            let trait_ref = TraitRef {
                def: copy,
                args: List::EMPTY,
                fixed: List::EMPTY,
                notrap: false,
            };
            self.implements(self.body[start].ty, trait_ref, self.body[start].span);
        }
        let Some(def) = def else {
            return self.fail(span, BodyErrorKind::MissingCore { name: name.to_string() });
        };
        let of = start.or(end).map(|node| Arg::Ty(self.body[node].ty));
        let args = self.db.types.list_of(of.as_slice());
        let ty = self.intern(TyKind::Named { def, args });
        self.node(Kind::Range { start, end, is_count, inclusive }, ty, span)
    }

    // ---------------------------------------------------------------------
    // Statements

    /// A block; `is_unsafe` for the one after `unsafe`.
    pub fn block(&mut self, block: &Block, is_unsafe: bool, want: Want) -> Node {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let was_unsafe = self.in_unsafe;
        self.in_unsafe |= is_unsafe;
        let first_item = ast.list(block.stmts).iter().find_map(|&stmt| match ast[stmt].kind {
            StmtKind::Item(item) => Some(item),
            _ => None,
        });
        let scope = first_item.and_then(|first| {
            let package = self.db.def(self.def).package;
            let items = self.db.package_items(package);
            items.block_scopes.get(&(self.file, first)).copied()
        });
        self.scopes.extend(scope);
        let mut stmts = Vec::with_capacity(block.stmts.len());
        let mut finishes = true;
        for &stmt in ast.list(block.stmts) {
            if let Some((stmt, leaves)) = self.stmt(stmt) {
                stmts.push(stmt);
                finishes &= !leaves;
            }
        }
        let tail = block.tail.map(|tail| self.expr(tail, want));
        if scope.is_some() {
            self.scopes.pop();
        }
        self.in_unsafe = was_unsafe;
        let ty = match tail {
            Some(tail) => self.body[tail].ty,
            None if finishes => self.void(),
            None => self.never(),
        };
        self.node(Kind::Block { stmts, tail }, ty, block.span)
    }

    /// A statement, and whether nothing after it runs. `None` for an item.
    fn stmt(&mut self, stmt: StmtId) -> Option<(Stmt, bool)> {
        let parsed = self.parsed.clone();
        let ast = &parsed.ast;
        let span = ast[stmt].span;
        match ast[stmt].kind {
            StmtKind::Decl { pat, ty, value, otherwise, .. } => {
                let written = ty.map(|ty| self.written_ty(ty));
                let want = written.map_or(Want::Nothing, |(ty, _)| Want::To(ty));
                let value = value.map(|value| self.expr(value, want));
                let leaves = value.is_some_and(|value| self.kind_of(value) == TyKind::Never);
                let ty = match (written, value) {
                    (Some((ty, _)), _) => ty,
                    (None, Some(value)) => self.body[value].ty,
                    (None, None) => self.fresh(),
                };
                let otherwise = otherwise.map(|block| {
                    let node = self.expr(block, Want::Nothing);
                    if !matches!(self.kind_of(node), TyKind::Never | TyKind::Error(_)) {
                        self.error(ast[block].span, BodyErrorKind::ElseFinishes);
                    }
                    node
                });
                let before = self.bound.len();
                let pat = match value {
                    Some(value) => self.matched_as(pat, value, ty),
                    None => self.pattern(pat, ty),
                };
                for local in self.bound.split_off(before) {
                    let local = &mut self.body.locals[local.index()];
                    local.late = value.is_none();
                    if let (super::tree::PatKind::Bind { .. }, Some((_, declared))) =
                        (&self.body.pats[pat.0 as usize].kind, written)
                    {
                        local.declared = Some(declared);
                    }
                }
                if otherwise.is_none() {
                    self.after.irrefutable.push(pat);
                }
                Some((Stmt::Let { pat, value, otherwise }, leaves))
            }
            StmtKind::Expr { expr, semi } => {
                let void = self.void();
                let want = if semi { Want::Nothing } else { Want::To(void) };
                let node = self.expr(expr, want);
                let leaves = match self.body[node].kind {
                    Kind::Coerce { value, .. } if !semi => self.kind_of(value) == TyKind::Never,
                    _ => self.kind_of(node) == TyKind::Never,
                };
                Some((Stmt::Expr(node), leaves))
            }
            StmtKind::Item(_) => None,
            StmtKind::Defer { on_error, binding, body } => {
                let ret = self.around.last().and_then(|around| around.ret);
                let mut bound = None;
                if on_error {
                    bound = self.errdefer(ret, binding, span);
                }
                self.around.push(Around { ret: None });
                let void = self.void();
                let want = match ast[body].kind {
                    ExprKind::Block(_) => Want::To(void),
                    _ => Want::Nothing,
                };
                let body = self.expr(body, want);
                self.around.pop();
                Some((Stmt::Defer { on_error, binding: bound, body }, false))
            }
            StmtKind::Asm(_) => {
                let node = self.fail(span, BodyErrorKind::NotYet { what: "asm".to_string() });
                // What the block gives is not known, so it is not checked.
                Some((Stmt::Expr(node), true))
            }
        }
    }

    /// What an `errdefer` in a function that gives `ret` needs, and what it
    /// binds (spec 10.7.11, 10.7.13).
    fn errdefer(&mut self, ret: Option<TyId>, binding: Option<ast::PatId>, span: Span) -> Option<super::tree::PatNode> {
        let ty = match ret {
            Some(ret) => ret,
            None => self.error_ty(span, BodyErrorKind::ErrdeferNeedsTry { ty: "void".to_string() }),
        };
        if let Ok(def) = self.core_trait("Try") {
            let trait_ref = TraitRef {
                def,
                args: List::EMPTY,
                fixed: List::EMPTY,
                notrap: false,
            };
            let mut goal = super::goals::Goal::new(GoalKind::Trait { ty, trait_ref }, span);
            goal.cause = Some(BodyErrorKind::ErrdeferNeedsTry { ty: self.show(ty) });
            self.goals.push(goal);
        }
        let binding = binding?;
        let ty = self.reference(false, ty);
        let pat = self.pattern(binding, ty);
        self.after.irrefutable.push(pat);
        Some(pat)
    }

    fn assign(&mut self, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let place = self.expr(lhs, Want::Nothing);
        let ty = self.body[place].ty;
        // Writing a field of a raw union reads nothing (spec 10.17.10).
        let mut part = place;
        while let Kind::Field { base, .. } = self.body[part].kind {
            self.after.raw_reads.retain(|&read| read != part);
            part = base;
        }
        if self.is_error(ty) {
            self.expr(rhs, Want::Nothing);
            return self.node(Kind::Error, ty, span);
        }
        if !self.body.is_place(place) {
            self.expr(rhs, Want::Hint(ty));
            let kind = self.not_assigned(place, at);
            return self.fail(at, kind);
        }
        self.make_mutable(place, at);
        self.after.changed.push((place, true));
        let value = self.expr(rhs, Want::To(ty));
        let void = self.void();
        self.node(Kind::Assign { place, value }, void, span)
    }

    // ---------------------------------------------------------------------
    // Control flow

    /// A branch that gives its value to `join`.
    fn branch(&mut self, join: &mut Join, expr: ExprId, want: Want) -> Node {
        let node = self.expr(expr, want);
        join.add(self, node)
    }

    /// The parts of a condition (spec 9.11.10).
    fn cond(&mut self, parts: &[ast::Cond]) -> Vec<Cond> {
        let mut out = Vec::with_capacity(parts.len());
        for &part in parts {
            out.push(match part {
                ast::Cond::Expr(expr) => {
                    let ty = self.bool();
                    Cond::Expr(self.expr(expr, Want::To(ty)))
                }
                ast::Cond::Bind { pat, value, .. } => {
                    let value = self.expr(value, Want::Nothing);
                    let pat = self.matched(pat, value);
                    if parts.len() == 1 {
                        self.after.conditions.push((pat, value));
                    }
                    Cond::Bind { pat, value }
                }
            });
        }
        out
    }

    fn if_expr(&mut self, cond: &[ast::Cond], then: &Block, otherwise: Option<ExprId>, want: Want, span: Span) -> Node {
        let cond = self.cond(cond);
        let Some(otherwise) = otherwise else {
            let void = self.void();
            let then = self.block(then, false, Want::To(void));
            let then = self.coerce(then, void);
            return self.node(Kind::If { cond, then, otherwise: None }, void, span);
        };
        let mut join = Join::new(self, to(want));
        let then = self.block(then, false, want);
        let then = join.add(self, then);
        let otherwise = self.branch(&mut join, otherwise, want);
        let ty = join.finish(self);
        self.node(Kind::If { cond, then, otherwise: Some(otherwise) }, ty, span)
    }

    fn for_loop(&mut self, expr: ExprId, pat: ast::PatId, iter: ExprId, body: &Block, span: Span) -> Node {
        let at = self.span(iter);
        let value = self.expr(iter, Want::Nothing);
        let void = self.void();
        let ty = self.body[value].ty;
        let iter = self.iterator(value, at);
        let iterator = self.db.core_def("Iterator");
        let item = match (iter, iterator) {
            (Some(iter), Some(def)) => {
                // A `&mut` to an iterator is advanced in place.
                let own = self.known(self.body[iter].ty, at);
                let own = match self.kind(own) {
                    TyKind::Ref { mutable: true, to, .. } if iter == value => to,
                    _ => own,
                };
                let trait_ref = TraitRef {
                    def,
                    args: List::EMPTY,
                    fixed: List::EMPTY,
                    notrap: false,
                };
                self.implements(own, trait_ref, at);
                let item = self.assoc(own, def, List::EMPTY, "Item");
                self.select();
                let next = self.trait_method(def, "next", own, List::EMPTY).ok();
                next.map(|next| (iter, item, next))
            }
            _ => None,
        };
        let item_ty = match item {
            Some((_, item, _)) => item,
            None if self.is_error(ty) => ty,
            None => {
                let ty = self.show(ty);
                self.error_ty(at, BodyErrorKind::NotIterable { ty })
            }
        };
        let pat = self.pattern(pat, item_ty);
        self.after.irrefutable.push(pat);
        self.loops.insert(expr, Loop { values: None });
        let body = self.block(body, false, Want::To(void));
        self.loops.remove(&expr);
        match item {
            Some((iter, _, next)) => self.node(Kind::For { id: expr, iter, next, pat, body }, void, span),
            None => self.node(Kind::Error, void, span),
        }
    }

    fn break_loop(&mut self, expr: ExprId, value: Option<ExprId>, span: Span) -> Node {
        let Some(&target) = self.res.jumps.get(&expr) else {
            if let Some(value) = value {
                self.expr(value, Want::Nothing);
            }
            return self.failed_earlier(expr);
        };
        let never = self.never();
        // The loop is taken out while its value is worked out, since `break`
        // may be in the value.
        let join = self.loops.get_mut(&target).and_then(|around| around.values.take());
        let Some(mut join) = join else {
            let value = value.map(|value| self.expr(value, Want::Nothing));
            let is_loop = matches!(self.parsed.ast[target].kind, ExprKind::Loop { .. });
            if value.is_some() && !is_loop {
                self.error(span, BodyErrorKind::BreakValue);
            }
            return self.node(Kind::Break { target, value }, never, span);
        };
        let want = join.want();
        let value = match value {
            Some(value) => self.expr(value, want),
            None => {
                let void = self.void();
                self.node(Kind::Void, void, span)
            }
        };
        let value = join.add(self, value);
        if let Some(around) = self.loops.get_mut(&target) {
            around.values = Some(join);
        }
        self.node(Kind::Break { target, value: Some(value) }, never, span)
    }

    fn comptime(&mut self, expr: ExprId, operand: ExprId, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        if matches!(
            parsed.ast[operand].kind,
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::For { .. }
        ) {
            let what = match parsed.ast[operand].kind {
                ExprKind::If { .. } => "comptime if",
                ExprKind::Match { .. } => "comptime match",
                _ => "comptime for",
            };
            return self.fail(span, BodyErrorKind::NotYet { what: what.to_string() });
        }
        if self.lower(|lower| lower.is_type_expr(operand)) {
            return self.fail(span, BodyErrorKind::NotYet { what: self.source(self.span(expr)) });
        }
        // It is computed on its own, so nothing in it leaves the function.
        let around = std::mem::take(&mut self.around);
        let in_comptime = std::mem::replace(&mut self.in_comptime, true);
        let node = self.expr(operand, want);
        self.in_comptime = in_comptime;
        self.around = around;
        let ty = self.body[node].ty;
        self.node(Kind::Comptime(node), ty, span)
    }

    // ---------------------------------------------------------------------
    // Closures

    fn closure(
        &mut self,
        expr: ExprId,
        moves: bool,
        params: &[ast::Param],
        ret: Option<ExprId>,
        want: Want,
        span: Span,
    ) -> Node {
        let expected = want.ty().and_then(|ty| self.expected_call(ty));
        let given = expected.as_ref().map_or(&[][..], |(params, _)| &params[..]);
        let fits = given.len() == params.len();
        let mut tys = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            tys.push(match param.ty {
                Some(ty) => self.written_ty(ty).0,
                None if fits => given[index],
                None => self.fresh(),
            });
        }
        let ret_ty = match (ret, &expected) {
            (Some(ret), _) => self.written_ty(ret).0,
            (None, Some((_, Some(ret)))) if fits => *ret,
            _ => self.fresh(),
        };
        let id = ClosureId(self.db.closures.len() as u32);
        let params = self.db.types.list_of(&tys);
        self.db.closures.push(Closure {
            def: self.def,
            expr,
            params,
            ret: ret_ty,
            kind: None,
            captures: None,
        });
        let args = self.db.member_args(self.def);
        let args = {
            let args: Vec<Arg> = self.db.types.list(args).to_vec();
            let args: Vec<Arg> = args.into_iter().map(|arg| self.db.types.erase_arg(arg)).collect();
            self.db.types.list_of(&args)
        };
        let ty = self.intern(TyKind::Closure { id, args });
        let index = self.body.closures.len() as u32;
        self.body.closures.push(ClosureBody {
            id,
            expr,
            moves,
            params: Vec::new(),
            body: None,
            captures: Vec::new(),
        });
        self.closure_around.insert(expr, self.in_closure);
        let node = self.node(Kind::Closure(index), ty, span);
        let is_known = |this: &Self, ty| !matches!(this.kind(ty), TyKind::Var { class: VarClass::Any, .. });
        if tys.iter().all(|&ty| is_known(self, ty)) {
            self.close(index);
        } else {
            self.defer(DeferredKind::Closure { index });
        }
        node
    }

    /// The parameters and the result of the function that is expected where the
    /// type `ty` is: a function type, or what a bound says of an unknown one.
    fn expected_call(&mut self, ty: TyId) -> Option<(Vec<TyId>, Option<TyId>)> {
        let ty = self.behind_optional(ty);
        match self.db.types.kind(ty) {
            TyKind::Fn { params, ret, .. } => Some((self.db.types.list(params).to_vec(), Some(ret))),
            TyKind::Any { traits, .. } => {
                let refs = self.db.types.list(traits).to_vec();
                refs.into_iter().find_map(|id| {
                    let trait_ref = self.db.types.trait_ref(id);
                    let params = self.call_params(trait_ref)?;
                    let ret = self
                        .db
                        .types
                        .list(trait_ref.fixed)
                        .iter()
                        .find_map(|&(_, arg)| match arg {
                            Arg::Ty(ty) => Some(ty),
                            _ => None,
                        });
                    Some((params, ret))
                })
            }
            TyKind::Var { id, .. } => {
                let parked = self.parked.get(&id).into_iter().flatten();
                let kinds: Vec<GoalKind> = self.goals.iter().chain(parked).map(|goal| goal.kind).collect();
                let (params, def) = kinds.iter().find_map(|&kind| match kind {
                    GoalKind::Trait { ty: of, trait_ref } if self.shallow(of) == ty => {
                        Some((self.call_params(trait_ref)?, trait_ref.def))
                    }
                    _ => None,
                })?;
                let ret = kinds.iter().find_map(|&kind| match kind {
                    GoalKind::Project { of, item, to, .. } => {
                        let is_output = (self.shallow(of) == ty) && (self.db.def(item).parent == Some(def));
                        is_output.then_some(to)
                    }
                    _ => None,
                });
                Some((params, ret))
            }
            _ => None,
        }
    }

    /// The types of the parameters that a bound on a call trait says.
    fn call_params(&mut self, trait_ref: TraitRef) -> Option<Vec<TyId>> {
        let name = self.db.core_name(trait_ref.def)?;
        let kinds = [CallKind::Call, CallKind::CallMut, CallKind::CallOnce];
        if !kinds.iter().any(|kind| kind.trait_name() == name) {
            return None;
        }
        let &[Arg::Ty(args)] = self.db.types.list(trait_ref.args) else { return None };
        match self.kind(args) {
            TyKind::Record { union: false, fields } => {
                Some(self.db.types.list(fields).iter().map(|&(_, ty)| ty).collect())
            }
            _ => None,
        }
    }

    /// Checks the body of the closure `index`.
    pub fn close(&mut self, index: u32) {
        let expr = self.body.closures[index as usize].expr;
        let id = self.body.closures[index as usize].id;
        let parsed = self.parsed.clone();
        let ExprKind::Closure { params, body, .. } = parsed.ast[expr].kind else { return };
        let Closure { params: tys, ret, .. } = self.db.closures[id.0 as usize];
        let tys = self.db.types.list(tys).to_vec();
        let mut pats = Vec::with_capacity(tys.len());
        for (param, ty) in parsed.ast.list(params).iter().zip(tys) {
            let pat = self.pattern(param.pat, ty);
            self.after.irrefutable.push(pat);
            pats.push(pat);
        }
        let around = std::mem::replace(&mut self.around, vec![Around { ret: Some(ret) }]);
        let in_comptime = std::mem::replace(&mut self.in_comptime, false);
        let in_closure = self.in_closure.replace(expr);
        let want = match self.kind(ret) {
            TyKind::Var { .. } => Want::Hint(ret),
            _ => Want::To(ret),
        };
        let node = self.expr(body, want);
        let node = match self.kind_of(node) {
            // The result is what its `return`s say, or `never`.
            TyKind::Never => node,
            _ => self.coerce(node, ret),
        };
        self.in_closure = in_closure;
        self.in_comptime = in_comptime;
        self.around = around;
        self.body.closures[index as usize].params = pats;
        self.body.closures[index as usize].body = Some(node);
    }
}

/// Whether `pat` is a `comptime` pattern, which stands for several arms.
fn is_comptime(ast: &ast::Ast, pat: ast::PatId) -> bool {
    match ast[pat].kind {
        ast::PatKind::Comptime(_) => true,
        ast::PatKind::Struct { fields, .. } => {
            let mut fields = ast.list(fields).iter();
            fields.any(|field| matches!(field, ast::FieldPat::Comptime { .. }))
        }
        _ => false,
    }
}

/// The type that `want` converts to.
fn to(want: Want) -> Option<TyId> {
    match want {
        Want::To(ty) => Some(ty),
        _ => None,
    }
}
