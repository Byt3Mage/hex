//! The dispatch over nodes, and the simple kinds: literals, names, blocks
//! and `let`.
//!
//! Every node is lowered by one of three entry points:
//!
//! - `expr_into` writes its value to a place;
//! - `operand` gives its value as an operand, reading a place directly
//!   when the node names one;
//! - `effect` evaluates it only for what it does.

use super::Lowerer;
use crate::{
    mir::{
        body::Lowering,
        builder::{Builder, LeavingTerm, Structured},
        operand::{Const, Operand},
        place::Place,
        stmt::Rvalue,
        types,
    },
    sema::{
        coerce::Coercion,
        items::AdtKind,
        thir::{TExprId, TExprKind, TPatKind, TStmt},
        ty::{Arg, Prim, TyId, TyKind},
    },
    syntax::ast::{Lit, UnOp},
};

impl Lowerer<'_> {
    /// Writes the value of `node` to `dest`.
    pub(super) fn expr_into(&mut self, dest: &Place, node: TExprId) {
        crate::stack::deep(|| {
            let saved = self.b.span;
            self.b.span = self.thir[node].span;
            self.value_into(dest, node);
            self.b.span = saved;
        })
    }

    /// The value of `node`.
    pub(super) fn operand(&mut self, node: TExprId) -> Operand {
        let ty = self.ty(node);
        if self.is_place(node) {
            let place = self.place(node);
            return self.read(place, ty);
        }
        match self.thir[node].kind {
            TExprKind::Lit { lit, negative } => {
                if let Some(constant) = self.literal(lit, negative, ty) {
                    return Operand::Const(constant);
                }
            }
            // A comparison is already an operand of its own.
            TExprKind::Compare { op, lhs, rhs } => return self.comparison(op, lhs, rhs),
            _ => {}
        }
        let temp = self.b.temp(ty);
        self.expr_into(&temp, node);
        self.read(temp, ty)
    }

    /// Evaluates `node` only for what it does, dropping its value.
    pub(super) fn effect(&mut self, node: TExprId) {
        let ty = self.ty(node);
        let temp = self.b.temp(ty);
        self.expr_into(&temp, node);
    }

    /// The type of a place of the body being built. Lowering builds each
    /// place from nodes the checker typed, one projection per node, as the
    /// node's type allows (a field of a struct, the pointee of a reference),
    /// so every place has a type; the verifier checks every place again. A
    /// place without one keeps the body from running, with an internal
    /// error, and has the error type.
    pub(super) fn place_ty(&mut self, place: &Place) -> TyId {
        match types::place_ty(self.db, &self.b.body, place) {
            Some(ty) => ty,
            None => self.malformed("a lowered place has no type"),
        }
    }

    /// The type of an operand of the body being built (see `place_ty`).
    pub(super) fn operand_ty(&mut self, operand: &Operand) -> TyId {
        match types::operand_ty(self.db, &self.b.body, operand) {
            Some(ty) => ty,
            None => self.malformed("a lowered operand has no type"),
        }
    }

    /// Writes `value` to `dest`.
    fn assign_operand(&mut self, dest: &Place, value: Operand) {
        self.b.assign(*dest, Rvalue::Use(value));
    }

    /// Writes `void` to `dest`.
    pub(super) fn assign_void(&mut self, dest: &Place) {
        self.assign_operand(dest, Operand::Const(Const::Void));
    }

    /// Writes the value of `node` to `dest`, by its kind.
    fn value_into(&mut self, dest: &Place, node: TExprId) {
        let thir = self.thir.clone();
        let ty = self.ty(node);
        match thir[node].kind {
            // ---- Values and names
            TExprKind::Lit { lit, negative } => match self.literal(lit, negative, ty) {
                Some(constant) => self.assign_operand(dest, Operand::Const(constant)),
                // `null`, an rvalue of its own.
                None => self.b.assign(*dest, Rvalue::Null(ty)),
            },
            TExprKind::Fn(callee) => match self.function_value(&callee) {
                Some(value) => self.assign_operand(dest, value),
                None => self.abstract_into(dest, Vec::new()),
            },
            TExprKind::ConstParam(param) => match self.const_param(param, ty) {
                Some(value) => self.assign_operand(dest, value),
                None => self.abstract_into(dest, Vec::new()),
            },
            TExprKind::EnumVariant(index) => {
                let constant = self.variant_constant(ty, index);
                self.assign_operand(dest, Operand::Const(constant));
            }
            TExprKind::Type(of) => {
                let of = self.mono(of);
                match self.concrete(of) {
                    true => self.assign_operand(dest, Operand::Const(Const::Type(of))),
                    false => self.abstract_into(dest, Vec::new()),
                }
            }
            TExprKind::Module(def) => self.assign_operand(dest, Operand::Const(Const::Module(def))),
            TExprKind::Decls { from, module } => {
                let from = match from {
                    crate::reflect::Source::Type(of) => crate::reflect::Source::Type(self.mono(of)),
                    from => from,
                };
                match from {
                    crate::reflect::Source::Type(of) if !self.concrete(of) => self.abstract_into(dest, Vec::new()),
                    from => self.assign_operand(dest, Operand::Const(Const::Decls { from, module })),
                }
            }
            TExprKind::Static(id) => self.assign_operand(dest, Operand::Const(Const::Static(id))),
            TExprKind::Comptime(key) => match self.computed(key) {
                Some(value) => self.assign_operand(dest, Operand::Const(Const::Static(value))),
                None => self.abstract_into(dest, Vec::new()),
            },
            TExprKind::Void => self.assign_void(dest),

            // ---- Places
            TExprKind::Local(_)
            | TExprKind::Const(_)
            | TExprKind::AssocConst(_)
            | TExprKind::Field { .. }
            | TExprKind::Deref(_)
            | TExprKind::Index { .. }
            | TExprKind::Present(_)
            | TExprKind::Chained => {
                let place = self.place(node);
                let value = self.read(place, ty);
                self.assign_operand(dest, value);
            }

            // ---- Reading through optionals and unions
            TExprKind::Unwrap(optional) => self.unwrap_into(dest, optional),
            TExprKind::UnionField { base, index } => {
                let union = self.matched_place(base);
                self.payload_into(dest, union, index);
            }
            TExprKind::OptChain { base, then, flatten, take } => self.opt_chain_into(dest, base, then, flatten, take),
            TExprKind::OrElse { lhs, rhs } => self.or_else_into(dest, lhs, rhs),
            TExprKind::IsVariant { value, index } => {
                let union = self.matched_place(value);
                let holds = self.is_variant(union, index);
                self.assign_operand(dest, holds);
            }
            TExprKind::Tag(value) => self.tag_into(dest, value),
            TExprKind::TagName(value) => self.tag_name_into(dest, value),

            // ---- References and slices
            TExprKind::Borrow { place, mutable } => {
                let place = self.place(place);
                self.b.assign(*dest, Rvalue::Ref { mutable, place });
            }
            TExprKind::Slice { base, start, end, mutable } => self.slice_into(dest, base, start, end, mutable),

            // ---- Operations
            TExprKind::Call { callee, args } => self.call_into(dest, &callee, thir.list(args)),
            TExprKind::CallValue { callee, args } => self.value_call_into(dest, callee, thir.list(args)),
            TExprKind::Unary { op: UnOp::Not, operand, .. } => {
                let value = self.operand(operand);
                self.b.assign(*dest, Rvalue::Unary(crate::mir::stmt::UnOp::Not, value));
            }
            TExprKind::Unary { op, callee, operand } => self.unary_into(dest, op, &callee, operand),
            TExprKind::Binary { op, callee, lhs, rhs } => self.binary_into(dest, op, &callee, lhs, rhs),
            TExprKind::Compare { op, lhs, rhs } => {
                let value = self.comparison(op, lhs, rhs);
                self.assign_operand(dest, value);
            }
            TExprKind::Logic { and, lhs, rhs } => self.logic_into(dest, lhs, rhs, and),
            TExprKind::Concat { lhs, rhs } => self.concat_into(dest, lhs, rhs),
            TExprKind::Cast { value, cast } => {
                let value = self.operand(value);
                self.b.assign(*dest, Rvalue::Cast(cast, value, ty));
            }
            // A `never` value is never produced: the expression leaves.
            TExprKind::Coerce { value, coercion: Coercion::Never } => self.effect(value),
            TExprKind::Coerce { value, coercion } => {
                let value = self.operand(value);
                self.b.assign(*dest, Rvalue::Coerce(coercion, value, ty));
            }
            TExprKind::Is { ty: tested, bounds } => self.is_into(dest, tested, bounds),
            TExprKind::Assign { place, value } => {
                let place = self.place(place);
                self.expr_into(&place, value);
                self.assign_void(dest);
            }
            TExprKind::CompoundAssign { op, callee, place, value } => {
                self.compound_assign_into(dest, op, &callee, place, value)
            }

            // ---- Building values
            TExprKind::Struct { fields } => self.struct_into(dest, ty, thir.list(fields)),
            TExprKind::UnionVariant { index, payload } => self.variant_into(dest, ty, index, payload),
            TExprKind::Array(elems) => self.array_into(dest, ty, thir.list(elems)),
            TExprKind::Repeat(value) => self.repeat_into(dest, ty, value),
            TExprKind::Closure(index) => self.closure_into(dest, ty, index),

            // ---- Control
            TExprKind::Block { stmts, tail } => self.block_into(dest, thir.list(stmts), tail),
            TExprKind::If { cond, then, otherwise } => self.if_into(dest, cond, then, otherwise),
            TExprKind::LetCond { .. } => {
                // Outside an `if`, which tests it directly, the test is a
                // `bool`.
                self.either(
                    |this, fail| {
                        this.condition(node, fail);
                        let yes = Builder::bool(this.db, true);
                        this.assign_operand(dest, yes);
                    },
                    |this| {
                        let no = Builder::bool(this.db, false);
                        this.assign_operand(dest, no);
                    },
                );
            }
            TExprKind::Match { scrutinee, arms } => self.match_into(dest, scrutinee, thir.list(arms)),
            TExprKind::Loop { id, body, next } => self.loop_into(dest, id, body, next),
            TExprKind::Break { id, value } => self.break_into(id, value),
            TExprKind::Continue(id) => self.continue_into(id),
            TExprKind::Return(value) => self.return_into(value),
            TExprKind::Try(value) => self.try_into(dest, value),
            TExprKind::Catch { lhs, binding, handler } => self.catch_into(dest, lhs, binding, handler),
            TExprKind::Trap(trap) => self.b.end(LeavingTerm::Trap(trap)),
            // Code that exists only per instance: in a generic body, a
            // region that may do anything to the locals it names.
            TExprKind::Deferred(named) => match self.b.body.source {
                Lowering::Instance(_) => {
                    self.unknown("an instance's tree holds code not yet chosen for it");
                    self.abstract_into(dest, Vec::new());
                }
                Lowering::GenericBody(_) | Lowering::GenericClosure(_) => self.region_into(dest, named),
            },
            TExprKind::Error(reported) => {
                self.reached_error(reported);
                self.abstract_into(dest, Vec::new());
            }
            // Finishing the tree leaves none.
            TExprKind::Waiting => {
                let file = self.db.def(self.owner).file;
                let what = "a struct literal still waiting for its type is lowered";
                let reported = self.db.internal_error(crate::diagnostics::Diagnostic::internal(
                    Some((file, self.b.span)),
                    what,
                ));
                self.reached_error(reported);
                self.abstract_into(dest, Vec::new());
            }
        }
    }

    // ---------------------------------------------------------------------
    // Literals and names

    /// A literal of type `ty`, negated when `negative`, as a constant;
    /// `None` for `null`, which is an rvalue of its own.
    pub(super) fn literal(&mut self, lit: Lit, negative: bool, ty: TyId) -> Option<Const> {
        Some(match lit {
            Lit::Int(value) => self.int_constant(value, negative, ty),
            Lit::Float(bits) => float_constant(self, bits, negative, ty),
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

    /// The value of the value parameter `param` of type `ty` in this
    /// instance: static data, or a scalar. Only an instance knows it.
    fn const_param(&mut self, param: crate::sema::ty::GenericId, ty: TyId) -> Option<Operand> {
        let value = match self.subst.get(param) {
            Some(Arg::Value(value)) => self.db.types.poly(value),
            _ => {
                self.unknown("a value parameter has no value");
                return None;
            }
        };
        if let Some(id) = value.as_static() {
            return Some(Operand::Const(Const::Static(id)));
        }
        let Some(value) = value.as_constant() else {
            self.unknown("a value parameter's value is not a known number");
            return None;
        };
        Some(Operand::Const(Const::Scalar {
            ty,
            bits: truncate(self, value as u64, ty),
        }))
    }

    /// Variant `index` of the enum type `ty`, as its backing value. The
    /// checker names a variant only of an enum, by its position; a variant
    /// that is not one keeps the body from running, and stands as 0.
    pub(super) fn variant_constant(&mut self, ty: TyId, index: u32) -> Const {
        let value = match self.db.types.kind(ty) {
            TyKind::Enum { variants, .. } => self
                .db
                .types
                .list(variants)
                .get(index as usize)
                .map(|&(_, value)| value),
            TyKind::Named { def, .. } => match &self.db.adt(def).kind {
                AdtKind::Enum { variants, .. } => variants.get(index as usize).map(|&(_, value)| value),
                _ => None,
            },
            _ => None,
        };
        let value = match value {
            Some(value) => value,
            None => {
                self.malformed("a variant is named of a type without it");
                0
            }
        };
        Const::Scalar { ty, bits: truncate(self, value as u64, ty) }
    }

    // ---------------------------------------------------------------------
    // Blocks and `let`

    /// Runs a block's statements, then writes its value to `dest`, then
    /// runs the block's `defer`s, last first.
    pub(super) fn block_into(&mut self, dest: &Place, stmts: &[TStmt], tail: Option<TExprId>) {
        let defers = self.defers.len();
        for stmt in stmts {
            match *stmt {
                TStmt::Let { pat, value, otherwise } => self.let_stmt(pat, value, otherwise),
                TStmt::Expr(node) => {
                    self.b.span = self.thir[node].span;
                    self.effect(node);
                }
                TStmt::Defer(node) => self.defers.push(node),
            }
        }
        match tail {
            Some(tail) => self.expr_into(dest, tail),
            // A block without a value gives `void`. When its type is
            // anything else, a statement in it left, and this point is
            // never reached.
            None => {
                let void = self.prim(Prim::Void);
                if self.place_ty(dest) == void {
                    self.assign_void(dest);
                }
            }
        }
        self.run_defers(defers);
        self.defers.truncate(defers);
    }

    /// `let pat = value;`, or `let pat;`, which leaves the bindings to be
    /// assigned later.
    /// With `otherwise`, a value that does not match runs it instead of
    /// binding; it has type `never`, so it does not come back.
    fn let_stmt(&mut self, pat: crate::sema::thir::TPatId, value: Option<TExprId>, otherwise: Option<TExprId>) {
        let Some(value) = value else { return };
        self.b.span = self.thir[pat].span;
        if let Some(otherwise) = otherwise {
            let place = self.matched_place(value);
            self.either(
                |this, fail| {
                    this.test(pat, place, fail);
                    this.bind(pat, place);
                },
                |this| {
                    this.b.span = this.thir[otherwise].span;
                    this.effect(otherwise);
                    // The checker proved `otherwise` leaves.
                    this.b.end(LeavingTerm::Unreachable);
                },
            );
            return;
        }
        if let TPatKind::Bind { local, mode: crate::sema::thir::BindMode::Value } = self.thir[pat].kind {
            let place = self.local(local);
            self.expr_into(&place, value);
            return;
        }
        let place = self.matched_place(value);
        self.bind(pat, place);
    }

    /// The place holding the value a pattern is matched against: the place
    /// `node` names, so parts can be borrowed or moved where they are, or
    /// a temporary holding its value.
    pub(super) fn matched_place(&mut self, node: TExprId) -> Place {
        if self.is_place(node) {
            return self.place(node);
        }
        let ty = self.ty(node);
        let temp = self.b.temp(ty);
        self.expr_into(&temp, node);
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
fn float_constant(lowerer: &mut Lowerer<'_>, bits: u64, negative: bool, ty: TyId) -> Const {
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
