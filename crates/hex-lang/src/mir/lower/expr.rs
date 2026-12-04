//! The dispatch over expressions, and the simple kinds: literals, names,
//! blocks and `let`.
//!
//! Every expression is lowered by one of three entry points:
//!
//! - `expr_into` writes its value, converted as the checker recorded, to
//!   a place;
//! - `operand` gives its converted value as an operand, reading a place
//!   directly when the expression names one;
//! - `effect` evaluates it only for what it does.

use super::Lowerer;
use crate::{
    mir::{
        operand::{Const, Operand},
        place::{Base, Place},
        stmt::Rvalue,
        types,
    },
    resolve::DefKind,
    sema::{
        coerce::Coercion,
        items::AdtKind,
        thir::Value,
        ty::{Arg, Prim, TyId, TyKind},
    },
    syntax::ast::*,
};

impl Lowerer<'_> {
    /// Writes the value of `expr`, with its recorded coercion, to `dest`.
    pub(super) fn expr_into(&mut self, dest: &Place, expr: ExprId) {
        let saved = self.b.span;
        self.b.span = self.span_of(expr);
        match self.t().coerced.get(&expr).copied() {
            // A `never` value is never produced: the expression leaves.
            Some((Coercion::Never, _)) => self.effect(expr),
            Some((coercion, to)) => {
                let to = self.mono(to);
                let value = self.operand_raw(expr);
                self.b.assign(dest.clone(), Rvalue::Coerce(coercion, value, to));
            }
            None => self.value_into(dest, expr),
        }
        self.b.span = saved;
    }

    /// The value of `expr`, with its recorded coercion.
    pub(super) fn operand(&mut self, expr: ExprId) -> Operand {
        if !self.t().coerced.contains_key(&expr) {
            return self.operand_raw(expr);
        }
        let ty = self.final_ty(expr);
        let temp = self.b.temp(ty);
        self.expr_into(&temp, expr);
        self.read(temp, ty)
    }

    /// The type of `expr` after its recorded coercion.
    pub(super) fn final_ty(&mut self, expr: ExprId) -> TyId {
        match self.t().coerced.get(&expr).copied() {
            Some((Coercion::Never, _)) | None => self.ty(expr),
            Some((_, to)) => self.mono(to),
        }
    }

    /// The value of `expr` before any coercion.
    pub(super) fn operand_raw(&mut self, expr: ExprId) -> Operand {
        let ty = self.ty(expr);
        if self.is_place(expr) {
            let place = self.place(expr);
            return self.read(place, ty);
        }
        if let ExprKind::Lit(lit) = self.parsed.ast[expr].kind
            && let Some(constant) = self.literal(lit, ty)
        {
            return Operand::Const(constant);
        }
        let temp = self.b.temp(ty);
        self.value_into(&temp, expr);
        self.read(temp, ty)
    }

    /// Evaluates `expr` only for what it does, dropping its value.
    pub(super) fn effect(&mut self, expr: ExprId) {
        let ty = self.ty(expr);
        let temp = self.b.temp(ty);
        self.value_into(&temp, expr);
    }

    /// The type of a place of the body being built.
    pub(super) fn place_ty(&mut self, place: &Place) -> TyId {
        types::place_ty(self.db, &self.b.body, place).expect("lowering builds valid places")
    }

    /// Writes the value of `expr`, before any coercion, to `dest`.
    pub(super) fn value_into(&mut self, dest: &Place, expr: ExprId) {
        // A type written as a value, whatever it looks like.
        if let Some(Value::Type(ty)) = self.t().values.get(&expr) {
            let ty = self.mono(*ty);
            self.b
                .assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Type(ty))));
            return;
        }
        let parsed = self.parsed.clone();
        match &parsed.ast[expr].kind {
            ExprKind::Lit(Lit::Null) => {
                let ty = self.ty(expr);
                self.b.assign(dest.clone(), Rvalue::Null(ty));
            }
            ExprKind::Lit(lit) => {
                let ty = self.ty(expr);
                let constant = self.literal(*lit, ty).expect("every literal but `null` is a constant");
                self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(constant)));
            }
            ExprKind::Name(_) | ExprKind::Path { .. } => self.name_into(dest, expr),
            ExprKind::Field { base, .. } if self.t().fields[&expr].union => self.union_field_into(dest, expr, *base),
            ExprKind::Index { index, .. } if matches!(parsed.ast[*index].kind, ExprKind::Range { .. }) => {
                unreachable!("the checker allows a range index only behind `&` or `&mut`")
            }
            ExprKind::Field { .. } | ExprKind::Index { .. } | ExprKind::Unary { op: UnOp::Deref, .. } => {
                let ty = self.ty(expr);
                let place = self.place(expr);
                let value = self.read(place, ty);
                self.b.assign(dest.clone(), Rvalue::Use(value));
            }
            ExprKind::OptField { base, .. } => self.opt_field_into(dest, expr, *base),
            ExprKind::Unwrap(base) => self.unwrap_into(dest, *base),
            ExprKind::Call { callee, args, .. } => self.call_into(dest, expr, *callee, args),
            ExprKind::Builtin { args, .. } => match self.t().specials.get(&expr).copied() {
                Some(special) => self.special_into(dest, expr, special, args),
                None => self.builtin_into(dest, expr, args),
            },
            ExprKind::StructLit { fields, .. } => self.struct_into(dest, expr, fields),
            ExprKind::EnumLit(_) => self.name_into(dest, expr),
            ExprKind::Array(elems) => self.array_into(dest, expr, elems),
            ExprKind::ArrayRepeat { elem, .. } => self.repeat_into(dest, expr, *elem),
            ExprKind::Range { start, end, .. } => self.range_into(dest, expr, *start, *end),
            ExprKind::Unary { op, operand } => self.unary_into(dest, expr, *op, *operand),
            ExprKind::Binary { op, lhs, rhs } => self.binary_into(dest, expr, *op, *lhs, *rhs),
            ExprKind::Cast { expr: value, .. } => self.cast_into(dest, expr, *value),
            ExprKind::Assign { lhs, rhs } => self.assign_into(dest, *lhs, *rhs),
            ExprKind::CompoundAssign { op, lhs, rhs } => self.compound_assign_into(dest, expr, *op, *lhs, *rhs),
            ExprKind::Catch { lhs, binding, handler } => self.catch_into(dest, *lhs, *binding, *handler),
            ExprKind::Paren(inner) => self.expr_into(dest, *inner),
            ExprKind::Block(block) | ExprKind::Unsafe(block) => self.block_into(dest, block),
            ExprKind::If { cond, then, otherwise } => self.if_into(dest, *cond, then, *otherwise),
            ExprKind::Match { scrutinee, arms } => self.match_into(dest, *scrutinee, arms),
            ExprKind::While { cond, body, .. } => self.while_into(dest, expr, *cond, body),
            ExprKind::For { pat, iter, body, .. } => self.for_into(dest, expr, *pat, *iter, body),
            ExprKind::Loop { body, .. } => self.loop_into(dest, expr, body),
            ExprKind::Break { value, .. } => self.break_expr(expr, *value),
            ExprKind::Continue { .. } => self.continue_expr(expr),
            ExprKind::Return(value) => self.return_expr(*value),
            ExprKind::Closure { .. } => self.closure_into(dest, expr),
            ExprKind::Is { .. } => self.is_into(dest, expr),
            ExprKind::SelfType
            | ExprKind::FnType { .. }
            | ExprKind::StructType { .. }
            | ExprKind::UnionType { .. }
            | ExprKind::EnumType { .. }
            | ExprKind::TypeType { .. }
            | ExprKind::Error => unreachable!("the checker rejects types used as values"),
        }
    }

    /// Whether `expr` names a location that can be read, written or
    /// borrowed where it is.
    pub(super) fn is_place(&self, expr: ExprId) -> bool {
        match &self.parsed.ast[expr].kind {
            ExprKind::Name(_) | ExprKind::Path { .. } => {
                matches!(self.t().values.get(&expr), Some(Value::Local(_) | Value::Const(_)))
            }
            ExprKind::Paren(inner) => self.is_place(*inner),
            ExprKind::Field { .. } => self.t().fields.get(&expr).is_some_and(|access| !access.union),
            ExprKind::Index { index, .. } => !matches!(self.parsed.ast[*index].kind, ExprKind::Range { .. }),
            ExprKind::Builtin { .. } => {
                self.t()
                    .specials
                    .get(&expr)
                    .is_some_and(|special| special.which == crate::sema::tables::builtins::Special::Field)
                    && self.t().fields.get(&expr).is_some_and(|access| !access.union)
            }
            ExprKind::Unary { op: UnOp::Deref, .. } => true,
            _ => false,
        }
    }

    // ---------------------------------------------------------------------
    // Literals

    /// A literal of type `ty` as a constant; `None` for `null`, which is
    /// an rvalue of its own.
    pub(super) fn literal(&mut self, lit: Lit, ty: TyId) -> Option<Const> {
        Some(match lit {
            Lit::Int(value) => self.int_constant(value, false, ty),
            Lit::Float(bits) => float_constant(self, bits, false, ty),
            Lit::Str(text) => Const::Str(text),
            Lit::Char(c) => Const::Scalar { ty, bits: u64::from(c) },
            Lit::Bool(b) => Const::Scalar { ty, bits: u64::from(b) },
            Lit::Null => return None,
        })
    }

    /// The integer `value`, negated when `negative`, as a constant of the
    /// integer type `ty`, in that type's width.
    pub(super) fn int_constant(&mut self, value: u64, negative: bool, ty: TyId) -> Const {
        let value = match negative {
            true => value.wrapping_neg(),
            false => value,
        };
        Const::Scalar { ty, bits: truncate(self, value, ty) }
    }

    // ---------------------------------------------------------------------
    // Names

    /// A name, path or `.Variant` used as a value.
    fn name_into(&mut self, dest: &Place, expr: ExprId) {
        let value = self.t().values[&expr].clone();
        let ty = self.ty(expr);
        let operand = match value {
            Value::Local(_) | Value::Const(_) => {
                let place = self.place(expr);
                self.read(place, ty)
            }
            Value::Item(callee) => self.function_value(&callee),
            Value::ConstParam(param) => match self.subst.get(param) {
                Some(Arg::Value(value)) if value.as_static().is_some() => {
                    Operand::Const(Const::Static(value.as_static().expect("checked by the guard")))
                }
                Some(Arg::Value(value)) => {
                    let value = value.as_constant().expect("instance arguments are concrete");
                    Operand::Const(Const::Scalar { ty, bits: truncate(self, value as u64, ty) })
                }
                _ => unreachable!("a value parameter has a value argument"),
            },
            Value::Variant { ty: enum_ty, index } => {
                let enum_ty = self.mono(enum_ty);
                Operand::Const(self.variant_constant(enum_ty, index))
            }
            Value::Type(ty) => Operand::Const(Const::Type(self.mono(ty))),
            Value::Static(id) => Operand::Const(Const::Static(id)),
        };
        self.b.assign(dest.clone(), Rvalue::Use(operand));
    }

    /// The place a name or path names: a local or a constant.
    pub(super) fn name_place(&mut self, expr: ExprId) -> Place {
        match self.t().values[&expr] {
            Value::Local(local) => self.local(local),
            Value::Const(def) => {
                let id = self.const_instance(def);
                Place { base: Base::Const(id), proj: Box::new([]) }
            }
            ref other => unreachable!("{other:?} is not a place"),
        }
    }

    /// Variant `index` of the enum type `ty`, as its backing value.
    pub(super) fn variant_constant(&mut self, ty: TyId, index: u32) -> Const {
        let value = match self.db.types.kind(ty).clone() {
            TyKind::Enum { variants, .. } => variants[index as usize].1,
            TyKind::Named { def, .. } if self.db.def(def).kind == DefKind::Enum => match &self.db.adt(def).kind {
                AdtKind::Enum { variants, .. } => variants[index as usize].1,
                _ => unreachable!("an enum definition has enum variants"),
            },
            _ => unreachable!("variants belong to enums"),
        };
        Const::Scalar { ty, bits: truncate(self, value as u64, ty) }
    }

    // ---------------------------------------------------------------------
    // Blocks and `let`

    /// Runs a block's statements, then writes its value to `dest`.
    pub(super) fn block_into(&mut self, dest: &Place, block: &Block) {
        let parsed = self.parsed.clone();
        for &stmt in &block.stmts {
            self.b.span = parsed.ast[stmt].span;
            match parsed.ast[stmt].kind {
                StmtKind::Let { pat, value, .. } => self.let_stmt(pat, value),
                StmtKind::Expr { expr, .. } => self.effect(expr),
                StmtKind::Item(_) => {}
            }
        }
        match block.tail {
            Some(tail) => self.expr_into(dest, tail),
            // A block without a value gives `void`. When its type is
            // anything else, a statement in it left, and this point is
            // never reached.
            None => {
                let void = self.prim(Prim::Void);
                if self.place_ty(dest) == void {
                    self.b.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Void)));
                }
            }
        }
    }

    /// `let pat = value;`, or `let pat;`, which leaves the bindings to be
    /// assigned later.
    fn let_stmt(&mut self, pat: PatId, value: Option<ExprId>) {
        let Some(value) = value else { return };
        if let Some(local) = self.binding_of(pat) {
            let place = self.local(local);
            self.expr_into(&place, value);
            return;
        }
        let place = self.matched_place(value);
        let ty = self.final_ty(value);
        self.bind(pat, place, ty);
    }

    /// The place holding the value a pattern is matched against: the place
    /// `expr` names, so parts can be borrowed or moved where they are, or
    /// a temporary holding its value.
    pub(super) fn matched_place(&mut self, expr: ExprId) -> Place {
        if self.is_place(expr) && !self.t().coerced.contains_key(&expr) {
            return self.place(expr);
        }
        let ty = self.final_ty(expr);
        let temp = self.b.temp(ty);
        self.expr_into(&temp, expr);
        temp
    }
}

/// `value` cut to the width of the integer type `ty`.
fn truncate(lowerer: &mut Lowerer<'_>, value: u64, ty: TyId) -> u64 {
    let bits = match lowerer.db.types.kind(ty) {
        TyKind::Prim(Prim::I8 | Prim::U8) => 8,
        TyKind::Prim(Prim::I16 | Prim::U16) => 16,
        TyKind::Prim(Prim::I32 | Prim::U32) => 32,
        _ => 64,
    };
    match bits {
        64 => value,
        _ => value & ((1u64 << bits) - 1),
    }
}

/// A float literal given as `f64` bits, negated when `negative`, as a
/// constant of the float type `ty`.
pub(super) fn float_constant(lowerer: &mut Lowerer<'_>, bits: u64, negative: bool, ty: TyId) -> Const {
    let value = match negative {
        true => -f64::from_bits(bits),
        false => f64::from_bits(bits),
    };
    let bits = match lowerer.db.types.kind(ty) {
        TyKind::Prim(Prim::F32) => u64::from((value as f32).to_bits()),
        _ => value.to_bits(),
    };
    Const::Scalar { ty, bits }
}
