//! Expressions and statements (spec 9), but for calls (`calls`) and operators
//! (`ops`).

use hex_syntax::{
    ast::{
        self, AsmBlock, AsmValue, Block, ExprId, ExprKind, FieldInit, FieldName, Ident, Lit, NumberType, StmtId,
        StmtKind, UnOp,
    },
    list::List,
    span::Span,
    stack,
    symbol::Symbol,
};

use super::{
    Around, BodyErrorKind, Checker, Deferred, Loop, Number, Unsafe, Want, bare_name,
    coerce::Join,
    comptime::within,
    copies::copied_arm,
    goals::{Cause, Goal, GoalKind},
    is_untyped_literal,
    lookup::Item,
    places::{DEREFS, Part, Shape},
    tree::{Arm, ClosureBody, Cond, Deciding, Kind, Node, Stmt},
};
use crate::{
    resolve::DefId,
    types::{
        closures::Closure,
        ty::{Arg, ClosureId, Field, TyId, TyKind, ValueId, VarClass},
        value::Value,
    },
};

impl Checker<'_> {
    /// Checks `expr`. With `Want::To`, the value is converted to that type.
    pub fn expr(&mut self, expr: ExprId, want: Want) -> Node {
        let span = self.span(expr);
        let at = std::mem::replace(&mut self.at, span);
        let before = self.body.varying.len();
        let node = stack::deep(|| self.expr_kind(expr, want));
        if let Kind::Varying(index) = &mut self.body[node].kind {
            // It is checked whole in each instance, so what was left in it before that was
            // seen is not needed.
            let own = std::mem::replace(index, before as u32) as usize;
            self.body.varying.drain(before..own);
        }
        let node = match want {
            Want::To(ty) => self.coerce(node, ty),
            _ => node,
        };
        self.at = at;
        node
    }

    /// The call `expr`, as `call` checks it. One with an argument that is computed at
    /// compile time, and depends on parameters, is left to be checked in each instance.
    fn once_known(&mut self, expr: ExprId, want: Want, call: impl FnOnce(&mut Self) -> Node) -> Node {
        let around = std::mem::take(&mut self.depends);
        let node = call(self);
        let mut on = std::mem::replace(&mut self.depends, around);
        if on.is_empty() {
            return node;
        }
        on.sort_unstable();
        on.dedup();
        let given = self.body[node].ty;
        let ty = want.ty().or((given != self.void()).then_some(given));
        self.vary(expr, Deciding::Again, on, ty, self.span(expr))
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
            ExprKind::Name(_) | ExprKind::Path { .. } | ExprKind::SelfType => {
                let item = self.path(expr);
                self.item_value(item, span)
            }
            ExprKind::Instantiate { base, inferred } => self.once_known(expr, want, |this| match this.item(base) {
                Item::Fn(callee) => this.fn_value(callee, Some(ast.list(inferred)), span),
                Item::Value(node) if this.is_error(this.body[node].ty) || !this.depends.is_empty() => node,
                Item::Value(_) | Item::Open(_) => this.not_a_value(expr),
            }),
            ExprKind::Field { base, name } => {
                let base = self.expr(base, Want::Nothing);
                let (name, at) = match name {
                    FieldName::Named(name) => (Field::Named(name.name), name.span),
                    FieldName::Index { index, span } => (Field::Index(index), span),
                };
                self.field(base, name, at, span)
            }
            ExprKind::OptField { base, name } => self.chain(base, name, None, want, span),
            ExprKind::Call { callee, inferred: None, args }
                if self.in_comptime && self.lower(|lower| lower.is_type_expr(expr)) =>
            {
                self.once_known(expr, want, |this| {
                    let applied = this.applied_type(callee, ast.list(args), span);
                    applied.unwrap_or_else(|| this.type_value(expr))
                })
            }
            ExprKind::Call { callee, inferred, args } => {
                let on = self.open_spreads(ast.list(args));
                if !on.is_empty() {
                    return self.vary(expr, Deciding::Again, on, want.ty(), span);
                }
                self.once_known(expr, want, |this| match ast[callee].kind {
                    ExprKind::OptField { base, name } => {
                        this.chain(base, name, Some((callee, inferred, args)), want, span)
                    }
                    _ => this.call(callee, inferred, args, want, span),
                })
            }
            ExprKind::Builtin { args, .. } => self.once_known(expr, want, |this| this.builtin(expr, args, want, span)),
            ExprKind::Index { base, index } => self.index(expr, base, index, want, span),
            ExprKind::StructLit { ty, fields } => {
                let fields = ast.list(fields);
                let on = self.open_in_literal(ty, fields, want);
                if !on.is_empty() {
                    return self.vary(expr, Deciding::Again, on, want.ty(), span);
                }
                self.struct_literal(expr, ty, fields, want, span)
            }
            ExprKind::Variant(name) => self.variant_named(name, want, span),
            ExprKind::Array(elems) => self.array(ast.list(elems), want, span),
            ExprKind::ArrayRepeat { elem, len } => self.repeat(elem, len, want, span),
            ExprKind::Unary { op, operand } => match op {
                UnOp::Neg | UnOp::BitNot | UnOp::Not => self.unary(op, operand, want, span),
                UnOp::Try => self.try_value(operand, span),
                UnOp::Comptime => self.comptime(expr, operand, want, span),
                UnOp::Deref if !self.in_comptime => self.deref(operand, span),
                UnOp::Deref | UnOp::RawMut | UnOp::RawOwn | UnOp::Optional => self.derived_type(expr, op, operand),
            },
            ExprKind::Ref { mutable, operand, .. } => {
                // `&` of a value is a value, however many there are.
                if self.is_value != Some(expr) && self.lower(|lower| lower.is_type_expr(operand)) {
                    return self.type_value(expr);
                }
                self.is_value = Some(operand);
                let to = self.part_wanted(want, |kind| match kind {
                    TyKind::Ref { to, .. } => Some(to),
                    _ => None,
                });
                let place = self.expr(operand, to.map_or(Want::Nothing, Want::Hint));
                if self.is_error(self.body[place].ty) {
                    return self.node(Kind::Error, self.body[place].ty, span);
                }
                self.borrow_written(place, mutable, span)
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(op, lhs, rhs, want, span),
            ExprKind::Is { lhs, rhs } if self.in_comptime => self.satisfies(lhs, rhs, span),
            ExprKind::Is { .. } => self.fail(span, BodyErrorKind::TypeAtRunTime),
            ExprKind::Cast { expr: value, ty } => {
                let (ty, written) = self.written_ty(ty);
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
                self.stated(node, written)
            }
            ExprKind::Catch { lhs, binding, handler } => self.catch(lhs, binding, handler, want, span),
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
                let on = self.arms_vary(value, ast.list(arms));
                if !on.is_empty() {
                    return self.vary(expr, Deciding::Again, on, want.ty(), span);
                }
                for arm in ast.list(arms) {
                    if let Some(tag) = copied_arm(ast, arm.pat) {
                        self.arm_copies(tag, *arm, value, &mut join, &mut out, want);
                        continue;
                    }
                    let pat = self.matched(arm.pat, value);
                    let bool_ty = self.bool();
                    let guard = arm.guard.map(|guard| self.expr(guard, Want::To(bool_ty)));
                    let body = self.branch(&mut join, arm.body, want);
                    out.push(Arm { pat, guard, body });
                }
                let ty = join.finish(self);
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
                let before = self.body.varying.len();
                let body = self.block(&body, false, Want::To(void));
                let join = self.loops.remove(&expr).and_then(|around| around.values);
                let ty = match join {
                    // What is not decided here may leave it.
                    Some(join) if join.is_empty() && self.may_leave(before, expr) => join.finish_open(self),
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
            ExprKind::Macro { .. } | ExprKind::Error => self.failed_earlier(expr),
            ExprKind::ArrayType { elem, len } => self.array_type(expr, elem, len),
            ExprKind::Spread(_) | ExprKind::Origin(_) => self.not_a_value(expr),
            ExprKind::Result { ok, error } => self.result_type(expr, ok, error),
            ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::TypeType { .. } => self.type_value(expr),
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
            Lit::CStr(text) => {
                let Some(def) = self.db.core_path(&["c", "CStr"]) else {
                    return self.fail(span, BodyErrorKind::MissingCore { name: "c::CStr".to_string() });
                };
                let ty = self.intern(TyKind::Named { def, args: List::EMPTY });
                (Kind::CStr(text), self.reference(false, ty))
            }
        };
        self.node(kind, ty, span)
    }

    /// Whether `expr` is a number that is written, or `-` on one.
    fn written_number(&self, expr: ExprId) -> bool {
        let ast = &self.parsed.ast;
        let is_number = |expr: ExprId| {
            matches!(
                ast[expr].kind,
                ExprKind::Lit(Lit::Int(_) | Lit::Float(_)) | ExprKind::Suffixed { .. }
            )
        };
        match ast[expr].kind {
            ExprKind::Unary { op: UnOp::Neg, operand } => is_number(operand),
            _ => is_number(expr),
        }
    }

    /// `*operand` (spec 9.7.10).
    fn deref(&mut self, operand: ExprId, span: Span) -> Node {
        let operand = self.expr(operand, Want::Nothing);
        self.deref_value(operand, span)
    }

    /// `*operand`
    pub fn deref_value(&mut self, operand: Node, span: Span) -> Node {
        let at = self.body[operand].span;
        let ty = self.known(self.body[operand].ty, at);
        let place = match self.kind(ty) {
            TyKind::Error(_) => return self.node(Kind::Error, ty, span),
            TyKind::Ref { .. } | TyKind::Raw { .. } | TyKind::Own(_) => self.deref_of(operand),
            _ => match self.deref_target(operand) {
                Some(place) => place,
                None => {
                    let ty = self.show(ty);
                    return self.fail(at, BodyErrorKind::NotAPointer { ty });
                }
            },
        };
        self.body[place].span = span;
        if matches!(self.kind(ty), TyKind::Raw { .. }) && !self.in_unsafe {
            self.after.unsafe_places.push((place, Unsafe::Deref));
        }
        place
    }

    /// The type that a literal which names `variant`, or none, fills where `ty`
    /// is expected: a `?T` or `T!E` itself for one of its own variants, and
    /// otherwise its `T`, which then becomes the success value (spec 9.9.3).
    fn filled(&mut self, ty: TyId, variant: Option<Symbol>) -> TyId {
        match variant {
            Some(name) if self.outcome(ty).is_some() && self.variant(ty, name).is_some() => self.shallow(ty),
            _ => self.success_of(ty),
        }
    }

    /// The type of a part of what is expected, which `part` finds in the type of the
    /// whole. An error is expected of its parts too, so that none of them is reported for
    /// what the error hides.
    fn part_wanted(&self, want: Want, part: impl FnOnce(TyKind) -> Option<TyId>) -> Option<TyId> {
        let whole = self.success_of(want.ty()?);
        match self.kind(whole) {
            TyKind::Error(_) => Some(whole),
            kind => part(kind),
        }
    }

    /// The type of the elements of the array or the slice that is expected.
    fn element_wanted(&self, want: Want) -> Option<TyId> {
        self.part_wanted(want, |kind| match kind {
            TyKind::Array(elem, _) | TyKind::Slice(elem) => Some(elem),
            _ => None,
        })
    }

    /// `.name`, a `void` variant of the union that is expected.
    fn variant_named(&mut self, name: Ident, want: Want, span: Span) -> Node {
        let text = self.db.text(name.name).to_string();
        let Some(ty) = want.ty() else {
            return self.fail(span, BodyErrorKind::VariantNeedsType { name: text });
        };
        let mut ty = self.filled(ty, Some(name.name));
        if matches!(self.kind(ty), TyKind::Var { .. }) {
            self.select();
            ty = self.filled(ty, Some(name.name));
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
        let elem = self.element_wanted(want);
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
        let want = match self.element_wanted(want) {
            Some(elem) if matches!(self.kind(elem), TyKind::Var { .. }) => Want::Hint(elem),
            Some(elem) => Want::To(elem),
            None => Want::Nothing,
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
            let kind = GoalKind::Trait { ty: elem_ty, def, args: List::EMPTY };
            let mut goal = Goal::new(kind, self.body[elem].span);
            goal.cause = Some(Cause::Repeated);
            self.goals.push(goal);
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
        if let Some(ty) = ty {
            self.written = None;
            let ty = self.open_ty(ty);
            let written = self.written.take();
            if let Some(want) = want.ty() {
                let want = self.success_of(want);
                if !matches!(self.kind(want), TyKind::Var { .. }) {
                    self.unify(ty, want);
                }
            }
            let node = self.node(Kind::Error, ty, span);
            self.fill(node, ty, fields);
            return written.map_or(node, |written| self.stated(node, written));
        }
        if let Some(ty) = want.ty()
            && matches!(self.kind(ty), TyKind::Var { .. })
        {
            // What was found so far may tell it.
            self.select();
        }
        if let &[FieldInit::Default(at)] = fields
            && let Some(ty) = want.ty().filter(|&ty| !matches!(self.kind(ty), TyKind::Var { .. }))
        {
            // It is the default of whatever is expected, a `?T` or a `T!E` too (spec
            // 9.9.6).
            return self.default_of(ty, at, span);
        }
        let named = self.only_name(fields);
        let ty = want.ty().map(|ty| self.filled(ty, named));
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
        // Its values tell the type (spec 9.9.3).
        let is_named = |field: &FieldInit| !matches!(field, FieldInit::Positional(_));
        let made: Option<Vec<(Field, Node)>> = match fields.iter().any(is_named) {
            true => self.named_values(fields),
            false => self.positional(fields, &[]).map(|nodes| {
                let nodes = nodes.into_iter().enumerate();
                nodes.map(|(index, node)| (Field::Index(index as u32), node)).collect()
            }),
        };
        let Some(made) = made else { return self.failed_earlier(expr) };
        let tys: Vec<(Field, TyId)> = made.iter().map(|&(name, node)| (name, self.body[node].ty)).collect();
        let fields = self.db.types.list_of(&tys);
        let ty = self.intern(TyKind::Record { union: false, fields });
        let nodes = made.into_iter().enumerate();
        let kind = Kind::Struct(nodes.map(|(index, (_, node))| (index as u32, node)).collect());
        self.node(kind, ty, span)
    }

    /// The names and the values of a literal with names, when no type is expected.
    /// `None` when it has an error, which is reported.
    fn named_values(&mut self, fields: &[FieldInit]) -> Option<Vec<(Field, Node)>> {
        let parsed = self.parsed.clone();
        let mut made: Vec<(Field, Node)> = Vec::with_capacity(fields.len());
        let mut is_right = true;
        for field in fields {
            let (name, value) = match *field {
                FieldInit::Named { name, value } => (Some(name), value),
                FieldInit::Positional(value) => (bare_name(&parsed.ast, value), value),
                FieldInit::Default(at) => {
                    self.error(at, BodyErrorKind::RestNeedsType);
                    is_right = false;
                    continue;
                }
            };
            if let ExprKind::Spread(from) = parsed.ast[value].kind {
                self.error(self.span(value), BodyErrorKind::RestNeedsType);
                self.expr(from, Want::Nothing);
                is_right = false;
                continue;
            }
            let node = self.expr(value, Want::Nothing);
            let Some(name) = name else {
                self.error(self.span(value), BodyErrorKind::FieldUnnamed);
                is_right = false;
                continue;
            };
            let field = Field::Named(name.name);
            if made.iter().any(|&(other, _)| other == field) {
                self.error(name.span, BodyErrorKind::FieldTwice { name: self.db.show_field(field) });
                is_right = false;
                continue;
            }
            made.push((field, node));
        }
        is_right.then_some(made)
    }

    /// `node`, whose type is written as `written`.
    fn stated(&mut self, node: Node, written: TyId) -> Node {
        if !self.db.types.has_origins(Arg::Ty(written)) {
            return node;
        }
        let (ty, span) = (self.body[node].ty, self.body[node].span);
        self.node(Kind::Stated { value: node, written }, ty, span)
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
        self.implements(ty, def, List::EMPTY, at);
        self.node(Kind::Call { callee, args: Vec::new() }, ty, span)
    }

    /// `open_spreads` of a literal with the type `ty` written before it. A last `...e` in
    /// one of a struct with named fields is no tuple, but gives the rest of them.
    fn open_in_literal(&mut self, ty: Option<ExprId>, fields: &[FieldInit], want: Want) -> Vec<u32> {
        let mut values = Vec::with_capacity(fields.len());
        for field in fields {
            let FieldInit::Positional(value) = *field else { return Vec::new() };
            values.push(value);
        }
        let is_spread = |&value: &ExprId| matches!(self.parsed.ast[value].kind, ExprKind::Spread(_));
        if !values.iter().any(is_spread) {
            return Vec::new();
        }
        let expected = match ty {
            Some(ty) => Some(self.written_ty(ty).0),
            None => want.ty().map(|ty| self.filled(ty, None)),
        };
        let parts = expected.and_then(|ty| self.parts(ty));
        let is_named = |part: &Part| matches!(part.name, Field::Named(_));
        if parts.is_some_and(|parts| parts.fields.iter().any(is_named)) {
            return Vec::new();
        }
        self.open_spreads(&values)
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

    /// The name of the one field that a literal has, when it has one alone.
    fn only_name(&self, fields: &[FieldInit]) -> Option<Symbol> {
        match *fields {
            [FieldInit::Named { name, .. }] => Some(name.name),
            [FieldInit::Positional(value)] => bare_name(&self.parsed.ast, value).map(|name| name.name),
            _ => None,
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
            _ => {
                let named = fields.iter().find_map(|field| match field {
                    FieldInit::Named { name, .. } => Some(name.span),
                    _ => None,
                });
                self.see_from(named.unwrap_or(span));
                self.parts(ty)
            }
        };
        let Some(parts) = parts else {
            let error = match kind {
                TyKind::Error(_) => ty,
                _ => {
                    let ty = self.show(ty);
                    self.error_ty(span, BodyErrorKind::NotAStruct { ty })
                }
            };
            for field in fields {
                let (FieldInit::Positional(value) | FieldInit::Named { value, .. }) = *field else { continue };
                if !matches!(self.parsed.ast[value].kind, ExprKind::Name(_) | ExprKind::Spread(_)) {
                    self.expr(value, Want::Hint(error));
                }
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
                let error = self.error_ty(at, kind);
                if !matches!(parsed.ast[value].kind, ExprKind::Name(_)) {
                    self.expr(value, Want::Hint(error));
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
        let hint = match want.ty().map(|ty| self.kind(self.success_of(ty))) {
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
        let mut add = None;
        if let (true, Some(start)) = (is_count, start) {
            if let Some(copy) = self.db.core_def("Copy") {
                self.implements(self.body[start].ty, copy, List::EMPTY, self.body[start].span);
            }
            add = self.count_method(start, span);
        }
        let Some(def) = def else {
            return self.fail(span, BodyErrorKind::MissingCore { name: name.to_string() });
        };
        let of = start.or(end).map(|node| Arg::Ty(self.body[node].ty));
        let args = self.db.types.list_of(of.as_slice());
        let ty = self.intern(TyKind::Named { def, args });
        self.node(Kind::Range { start, end, is_count, add, inclusive }, ty, span)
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
                let init = value;
                let mut value = value.map(|value| self.expr(value, want));
                if written.is_none()
                    && let Some(own) = value
                    && let Some(failed) = self.failed_operand(&[own], span)
                {
                    value = Some(failed);
                }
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
                let is_literal = written.is_none()
                    && matches!(ast[pat].kind, ast::PatKind::Bind { .. })
                    && init.is_some_and(|init| is_untyped_literal(ast, init));
                let before = self.bound.len();
                let pat = match value {
                    Some(value) => self.matched_as(pat, value, ty),
                    None => self.pattern(pat, ty),
                };
                for local in self.bound.split_off(before) {
                    let local = &mut self.body.locals[local.index()];
                    local.late = value.is_none();
                    local.from_literal = is_literal;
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
            StmtKind::Comptime { pat, ty, value } => {
                let node = self.comptime_decl(pat, ty, value, span)?;
                Some((Stmt::Expr(node), false))
            }
            StmtKind::Expr { expr, semi } => {
                let void = self.void();
                let want = if semi { Want::Nothing } else { Want::To(void) };
                let node = self.expr(expr, want);
                if semi && let Kind::Varying(index) = self.body[node].kind {
                    self.body.varying[index as usize].is_unused = true;
                }
                self.after.thrown.push(node);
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
                self.after.thrown.push(body);
                self.around.pop();
                Some((Stmt::Defer { on_error, binding: bound, body }, false))
            }
            StmtKind::Asm(asm) => Some((Stmt::Expr(self.asm(stmt, &asm)), false)),
        }
    }

    /// An assembly block: what its list binds (spec 14.8.4, 14.8.5). Its
    /// instructions are for the back end that knows them.
    fn asm(&mut self, stmt: StmtId, asm: &AsmBlock) -> Node {
        if !self.in_unsafe {
            let what = "an assembly block";
            self.error(asm.isa.span, BodyErrorKind::NeedsUnsafe { what });
        }
        let parsed = self.parsed.clone();
        let mut binds = Vec::with_capacity(asm.binds.len());
        for (index, bind) in parsed.ast.list(asm.binds).iter().enumerate() {
            let node = match bind.value {
                AsmValue::In(value) => self.expr(value, Want::Nothing),
                AsmValue::Out(place) => {
                    let at = self.span(place);
                    let place = self.expr(place, Want::Nothing);
                    if !self.body.is_place(place) && !self.is_error(self.body[place].ty) {
                        let kind = self.not_assigned(place, at);
                        self.error(at, kind);
                    }
                    self.make_mutable(place, at);
                    self.after.changed.push((place, true));
                    place
                }
                AsmValue::Changed => continue,
            };
            self.after.registers.push(node);
            binds.push((index as u32, node));
        }
        let void = self.void();
        self.node(Kind::Asm { stmt, binds }, void, asm.span)
    }

    fn assign(&mut self, lhs: ExprId, rhs: ExprId, span: Span) -> Node {
        let at = self.span(lhs);
        let place = self.expr(lhs, Want::Nothing);
        let ty = self.body[place].ty;
        self.only_written(place);
        if self.is_error(ty) {
            self.expr(rhs, Want::Hint(ty));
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

    /// A branch that gives its value to `join`. With no type expected of them all, the
    /// first that has one sets what is expected of the rest (spec 9.6.10).
    pub fn branch(&mut self, join: &mut Join, expr: ExprId, want: Want) -> Node {
        let want = match join.want() {
            Want::Nothing => want,
            own => own,
        };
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
        let iter = self.expr(iter, Want::Nothing);
        let void = self.void();
        let ty = self.known(self.body[iter].ty, at);
        let iterator = self.core_trait("Iterator");
        let next = match iterator {
            Ok(def) if self.is_error(ty) || self.may_implement(ty, def) => {
                self.implements(ty, def, List::EMPTY, at);
                self.trait_method(def, "next", ty, List::EMPTY).map(|next| (def, next))
            }
            Ok(_) => {
                let kind = BodyErrorKind::NotIterable { ty: self.show(ty), hint: self.iterators_of(iter) };
                Err(self.error(at, kind))
            }
            Err(reported) => Err(reported),
        };
        let item_ty = match next {
            Ok((def, _)) => {
                let item = self.assoc(ty, def, List::EMPTY, "Item");
                self.select();
                item
            }
            Err(reported) => self.db.types.error(reported),
        };
        let pat = self.pattern(pat, item_ty);
        self.after.irrefutable.push(pat);
        self.loops.insert(expr, Loop { values: None });
        let body = self.block(body, false, Want::To(void));
        self.loops.remove(&expr);
        match next {
            Ok((_, next)) => self.node(Kind::For { id: expr, iter, next, pat, body }, void, span),
            Err(_) => self.node(Kind::Error, void, span),
        }
    }

    /// The methods of the container `value` that give an iterator, for the
    /// error at a `for` over it (spec 9.11.5).
    fn iterators_of(&mut self, value: Node) -> String {
        let mut found: Vec<&str> = Vec::new();
        // What is behind a reference is not moved out, or changed when it is
        // shared.
        let names: &[&str] = match self.kind_of(value) {
            TyKind::Ref { mutable: false, .. } => &["iter"],
            TyKind::Ref { mutable: true, .. } => &["iter", "iter_mut"],
            _ => &["iter", "iter_mut", "into_iter"],
        };
        for &name in names {
            let symbol = self.db.interner.intern(name);
            let mut place = self.peel(value, self.at);
            for _ in 0..=DEREFS {
                let ty = self.shallow(self.body[place].ty);
                if let Ok(Some(_)) = self.find(ty, symbol, true, self.at) {
                    found.push(name);
                    break;
                }
                let Some(target) = self.target(place) else { break };
                place = self.peel(target, self.at);
            }
        }
        match found.is_empty() {
            true => String::new(),
            false => format!("; `.{}()` gives one", found.join("()` or `.")),
        }
    }

    fn break_loop(&mut self, expr: ExprId, value: Option<ExprId>, span: Span) -> Node {
        let Some(&target) = self.res.jumps.get(&expr) else {
            let failed = self.failed_earlier(expr);
            if let Some(value) = value {
                self.expr(value, Want::Hint(self.body[failed].ty));
            }
            return failed;
        };
        let never = self.never();
        // The loop is taken out while its value is worked out, since `break`
        // may be in the value.
        let join = self.loops.get_mut(&target).and_then(|around| around.values.take());
        let Some(mut join) = join else {
            let is_loop = matches!(self.parsed.ast[target].kind, ExprKind::Loop { .. });
            let want = match value.is_some() && !is_loop {
                true => Want::Hint(self.error_ty(span, BodyErrorKind::BreakValue)),
                false => Want::Nothing,
            };
            let value = value.map(|value| self.expr(value, want));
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

    /// Whether a `break` in what is not decided here, but for the first `before` of
    /// those, leaves the loop `target`.
    fn may_leave(&self, before: usize, target: ExprId) -> bool {
        let ast = &self.parsed.ast;
        self.body.varying[before..].iter().any(|varying| {
            let around = ast[varying.expr].span;
            self.res.jumps.iter().any(|(&jump, &to)| {
                (to == target) && matches!(ast[jump].kind, ExprKind::Break { .. }) && within(ast[jump].span, around)
            })
        })
    }

    fn comptime(&mut self, expr: ExprId, operand: ExprId, want: Want, span: Span) -> Node {
        let parsed = self.parsed.clone();
        match parsed.ast[operand].kind {
            ExprKind::If { .. } | ExprKind::Match { .. } => return self.chosen(expr, operand, want, span),
            ExprKind::For { pat, iter, .. } => return self.comptime_for(expr, operand, (pat, iter), span),
            _ => {}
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
            _ => self.part_wanted(want, |_| None).unwrap_or_else(|| self.fresh()),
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
        let args = self.db.erased_member_args(self.def);
        let ty = self.intern(TyKind::Closure { id, args });
        let index = self.body.closures.len() as u32;
        self.body.closures.push(ClosureBody {
            id,
            expr,
            around: self.in_closure,
            moves,
            params: Vec::new(),
            body: None,
            captures: Vec::new(),
        });
        let node = self.node(Kind::Closure(index), ty, span);
        let is_known = |this: &Self, ty| !matches!(this.kind(ty), TyKind::Var { class: VarClass::Any, .. });
        if tys.iter().all(|&ty| is_known(self, ty)) {
            self.close(index);
        } else {
            self.deferred.push(Deferred {
                closure: index,
                scopes: self.scopes.clone(),
                in_unsafe: self.in_unsafe,
                in_comptime: self.in_comptime,
                names: self.names.clone(),
            });
        }
        node
    }

    /// The parameters and the result of the function that is expected where the
    /// type `ty` is: a function type, or what a bound says of an unknown one.
    fn expected_call(&mut self, ty: TyId) -> Option<(Vec<TyId>, Option<TyId>)> {
        let ty = self.success_of(ty);
        match self.db.types.kind(ty) {
            TyKind::Fn { params, ret, .. } => {
                // Each call has origins of its own for the parameters.
                let mut params = self.db.types.list(params).to_vec();
                for param in &mut params {
                    *param = self.db.types.erase(*param);
                }
                Some((params, Some(self.db.types.erase(ret))))
            }
            TyKind::Any { traits, .. } => (0..traits.len()).find_map(|index| {
                let trait_ref = self.db.types.trait_ref(self.db.types.at(traits, index));
                let trait_ref = self.db.types.called(trait_ref);
                let params = self.call_params(trait_ref.def, trait_ref.args)?;
                let ret = self.db.types.list(trait_ref.fixed).first();
                let ret = match ret {
                    Some(&(_, Arg::Ty(ret))) => Some(self.db.types.erase(ret)),
                    _ => None,
                };
                Some((params, ret))
            }),
            TyKind::Var { id, .. } => {
                let parked = self.parked.get(&id).into_iter().flatten();
                let kinds: Vec<GoalKind> = self.goals.iter().chain(parked).map(|goal| goal.kind).collect();
                let (params, def) = kinds.iter().find_map(|&kind| match kind {
                    GoalKind::Trait { ty: of, def, args } if self.shallow(of) == ty => {
                        Some((self.call_params(def, args)?, def))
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

    /// The types of the parameters that a bound on the call trait `def` says.
    fn call_params(&mut self, def: DefId, args: List<Arg>) -> Option<Vec<TyId>> {
        if !matches!(self.db.core_name(def), Some("Call" | "CallMut" | "CallOnce")) {
            return None;
        }
        let &[Arg::Ty(args)] = self.db.types.list(args) else { return None };
        match self.kind(args) {
            TyKind::Record { union: false, fields } => {
                let params: Vec<TyId> = self.db.types.list(fields).iter().map(|&(_, ty)| ty).collect();
                Some(params.into_iter().map(|ty| self.db.types.erase(ty)).collect())
            }
            _ => None,
        }
    }

    /// Checks the body of the closure `index`.
    pub fn close(&mut self, index: u32) {
        let expr = self.body.closures[index as usize].expr;
        let id = self.body.closures[index as usize].id;
        let parsed = self.parsed.clone();
        let ExprKind::Closure { params, body, ret: written, .. } = parsed.ast[expr].kind else { return };
        let Closure { params: tys, ret, .. } = self.db.closures[id.0 as usize];
        let tys = self.db.types.list(tys).to_vec();
        let in_closure = self.in_closure.replace(index);
        let mut pats = Vec::with_capacity(tys.len());
        for (param, ty) in parsed.ast.list(params).iter().zip(tys) {
            let pat = self.pattern(param.pat, ty);
            self.after.irrefutable.push(pat);
            pats.push(pat);
        }
        let around = std::mem::replace(&mut self.around, vec![Around { ret: Some(ret) }]);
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
        let node = match written {
            Some(written) => {
                let written = self.written_ty(written).1;
                self.stated(node, written)
            }
            None => node,
        };
        self.in_closure = in_closure;
        self.around = around;
        self.body.closures[index as usize].params = pats;
        self.body.closures[index as usize].body = Some(node);
    }
}

/// The type that `want` converts to.
fn to(want: Want) -> Option<TyId> {
    match want {
        Want::To(ty) => Some(ty),
        _ => None,
    }
}
