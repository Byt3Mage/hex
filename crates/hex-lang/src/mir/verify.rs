//! The invariants of a MIR body, checked after lowering and after each pass
//! in tests. A failure is a compiler bug, never a user error, so the
//! result is a list of plain messages such as
//! `bb2[1]: assigns `bool` to a place of type `i64``.
//!
//! What is checked:
//!
//! - the local layout (`_0` returns, then the arguments) and that every
//!   block jumps only to blocks that exist;
//! - every place: its base exists and each projection applies to the type
//!   it is used on (`types::project`), and an index is held in an `int`;
//! - no reference or slice is taken into a union's payload;
//! - every rvalue's operands have the types it needs, and its type is the
//!   type of the place it is assigned to;
//! - every operand reads a value of a sized type;
//! - in an instance, a scalar constant is of an integer, float, `bool`,
//!   `char` or enum type, whose value one register holds;
//! - conditions are `bool`, and a `Switch` switches on an integer, a
//!   `bool`, a `char` or an enum;
//! - only a generic body lowered for the move check holds what only an
//!   instance knows (`Rvalue::Abstract`, `Base::AbstractConst`);
//! - in an instance, every local's type is concrete and sized, so it has a
//!   layout;
//! - each coercion is one its two types allow, an upcast reaching every
//!   wanted trait (`vtable::upcast_routes`);
//! - each intrinsic left to run is one that runs (`IntrinsicOp::Runtime`),
//!   with the argument and result types it needs;
//! - each dynamic call's route and slot reach a method of the object's
//!   traits (`vtable::follow`).
//!
//! The result types of `Abstract` and `Callee::Dynamic` calls are not
//! known from the MIR alone; they take the type of their destination.
//!
//! `check` is what every instance body passes before it runs or is
//! compiled (`Db::checked_body`), and again once inlined and optimized
//! (`inline::inlined_body`): the comptime interpreter and the back ends
//! rely on each property above, and say which where they do.

use super::{
    bitcast,
    body::{Body, LocalKind, Lowering},
    instance,
    operand::{Const, Operand},
    place::{Base, Place, Proj},
    stmt::{BinOp, Callee, Rvalue, Stmt, Terminator, UnOp},
    tables::intrinsic_ops::{self, IntrinsicOp},
    types,
    vtable::{self, Slot},
};
use crate::{
    db::Db,
    diagnostics::Reported,
    layout::is_unsized,
    resolve::DefKind,
    sema::{
        coerce::{Coercion, Pointee},
        display::show,
        tables::{casts, intrinsics::Intrinsic},
        ty::{Prim, TyId, TyKind},
    },
};

/// Every broken invariant of `body`; empty when it is well formed.
pub fn verify(db: &mut Db, body: &Body) -> Vec<String> {
    let mut verifier = Verifier::new(db, body);
    verifier.run();
    verifier.errors
}

/// Why a body may not run or be compiled.
#[derive(Debug)]
pub enum Unverified {
    /// It holds a type or value with an error in it, whose error is
    /// reported where it was made; what does not fit around it follows
    /// from that error.
    Erroneous(Reported),
    /// It breaks an invariant: a compiler bug, described.
    Malformed(String),
}

/// Whether `body` may run and be compiled: every invariant holds, and no
/// type in it holds an error.
pub fn check(db: &mut Db, body: &Body) -> Result<(), Unverified> {
    let mut verifier = Verifier::new(db, body);
    verifier.run();
    if let Some(reported) = verifier.erroneous {
        return Err(Unverified::Erroneous(reported));
    }
    match verifier.errors.into_iter().next() {
        Some(problem) => Err(Unverified::Malformed(problem)),
        None => Ok(()),
    }
}

struct Verifier<'a> {
    db: &'a mut Db,
    body: &'a Body,
    /// Where the current check is, for messages: `bb2[1]` or
    /// `bb2 terminator`.
    at: String,
    errors: Vec<String>,
    /// The proof of an error held by a type the body uses, once one is
    /// seen.
    erroneous: Option<Reported>,
}

impl<'a> Verifier<'a> {
    fn new(db: &'a mut Db, body: &'a Body) -> Verifier<'a> {
        Verifier {
            db,
            body,
            at: String::from("body"),
            errors: Vec::new(),
            erroneous: None,
        }
    }

    /// Whether `ty` holds an error, remembering its proof.
    fn erroneous(&mut self, ty: TyId) -> bool {
        match Reported::carried(&self.db.types, ty) {
            Some(reported) => {
                self.erroneous.get_or_insert(reported);
                true
            }
            None => false,
        }
    }

    fn run(&mut self) {
        let instance = matches!(self.body.source, Lowering::Instance(_));
        for index in 0..self.body.locals.len() {
            let ty = self.body.locals[index].ty;
            if self.erroneous(ty) || !instance {
                continue;
            }
            if !self.db.types.is_concrete(ty) || is_unsized(self.db, ty) {
                let shown = show(self.db, ty);
                self.error(format!("_{index} has the type `{shown}`, which has no layout"));
            }
        }
        self.layout();
        for (b, block) in self.body.blocks.iter().enumerate() {
            for (i, stmt) in block.stmts.iter().enumerate() {
                self.at = format!("bb{b}[{i}]");
                self.stmt(stmt);
            }
            self.at = format!("bb{b} terminator");
            self.terminator(&block.term);
        }
    }

    fn error(&mut self, message: String) {
        self.errors.push(format!("{}: {message}", self.at));
    }

    /// The local layout and the block list.
    fn layout(&mut self) {
        let kinds: Vec<LocalKind> = self.body.locals.iter().map(|decl| decl.kind).collect();
        if kinds.first() != Some(&LocalKind::Return) {
            self.error("_0 is not the return place".to_string());
        }
        for index in 1..=self.body.arg_count {
            if !matches!(kinds.get(index), Some(LocalKind::Arg(_))) {
                self.error(format!("_{index} is not an argument"));
            }
        }
        if self.body.blocks.is_empty() {
            self.error("there is no entry block".to_string());
        }
        for (b, block) in self.body.blocks.iter().enumerate() {
            if block.spans.len() != block.stmts.len() {
                self.error(format!(
                    "bb{b} has {} spans for {} statements",
                    block.spans.len(),
                    block.stmts.len()
                ));
            }
        }
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign(place, rvalue) => {
                let dest = self.place(place);
                let value = match rvalue {
                    Rvalue::Intrinsic(which, args) => self.intrinsic(*which, args, dest),
                    _ => self.rvalue(rvalue),
                };
                if let (Some(dest), Some(value)) = (dest, value)
                    && !self.same(dest, value)
                {
                    let (value, dest) = (show(self.db, value), show(self.db, dest));
                    self.error(format!("assigns `{value}` to a place of type `{dest}`"));
                }
            }
            Stmt::Check { cond, .. } => self.expect_bool(cond),
        }
    }

    fn terminator(&mut self, term: &Terminator) {
        for target in term.successors() {
            if target.index() >= self.body.blocks.len() {
                self.error(format!("jumps to bb{}, which does not exist", target.index()));
            }
        }
        match term {
            Terminator::If { cond, .. } => self.expect_bool(cond),
            Terminator::Switch { value, cases, .. } => {
                if let Some(ty) = self.operand(value)
                    && !(self.is_int(ty)
                        || self.is_prim(ty, Prim::Bool)
                        || self.is_prim(ty, Prim::Char)
                        || self.is_enum(ty))
                {
                    let ty = show(self.db, ty);
                    self.error(format!("switches on `{ty}`"));
                }
                for (i, (bits, _)) in cases.iter().enumerate() {
                    if cases[(i + 1)..].iter().any(|(other, _)| other == bits) {
                        self.error(format!("has the case {bits} twice"));
                    }
                }
            }
            Terminator::Goto(_) | Terminator::Return | Terminator::Trap(_) | Terminator::Unreachable => {}
        }
    }

    /// The type of `place`, reporting what makes it invalid.
    fn place(&mut self, place: &Place) -> Option<TyId> {
        if let Base::AbstractConst(_) = place.base {
            self.only_generic("reads a constant only an instance knows");
        }
        let Some(mut ty) = types::base_ty(self.db, self.body, place.base) else {
            self.error(format!("the base {:?} has no type", place.base));
            return None;
        };
        for &proj in self.body.projs(*place) {
            if let Proj::Index(index) = proj {
                let int = self.db.types.prim(Prim::I64);
                match self.body.locals.get(index.index()) {
                    Some(decl) if decl.ty == int => {}
                    _ => self.error(format!("indexes with _{}, which is not an `int` local", index.index())),
                }
            }
            match types::project(self.db, ty, proj) {
                Some(next) => ty = next,
                None => {
                    let shown = show(self.db, ty);
                    self.error(format!("{proj:?} does not apply to `{shown}`"));
                    return None;
                }
            }
        }
        Some(ty)
    }

    fn operand(&mut self, operand: &Operand) -> Option<TyId> {
        match operand {
            // A value is read whole, so it has a size: an unsized place is
            // only borrowed, measured or sliced, each of which names the
            // place itself.
            Operand::Copy(place) | Operand::Move(place) => {
                let ty = self.place(place)?;
                if is_unsized(self.db, ty) {
                    let shown = show(self.db, ty);
                    self.error(format!("reads a value of the unsized type `{shown}`"));
                }
                Some(ty)
            }
            Operand::Const(constant) => {
                // Its bits are one register's: an integer, a float, a
                // `bool`, a `char` or an enum's backing value. A generic
                // body's literal may be of a parameter type, which each
                // instance makes one of those.
                if let (Const::Scalar { ty, .. }, Lowering::Instance(_)) = (constant, &self.body.source)
                    && !self.is_ordered(*ty)
                {
                    let shown = show(self.db, *ty);
                    self.error(format!(
                        "a scalar constant of `{shown}`, which is no primitive scalar or enum"
                    ));
                }
                Some(types::const_ty(self.db, constant))
            }
        }
    }

    /// Requires `operand` to have type `expected`.
    fn expect(&mut self, operand: &Operand, expected: TyId) {
        if let Some(found) = self.operand(operand)
            && !self.same(expected, found)
        {
            let (found, expected) = (show(self.db, found), show(self.db, expected));
            self.error(format!("expects `{expected}`, found `{found}`"));
        }
    }

    fn expect_bool(&mut self, operand: &Operand) {
        let bool_ty = self.db.types.prim(Prim::Bool);
        self.expect(operand, bool_ty);
    }

    /// The type of `rvalue`, or `None` when it takes its destination's
    /// type or is invalid (which is reported).
    fn rvalue(&mut self, rvalue: &Rvalue) -> Option<TyId> {
        match rvalue {
            Rvalue::Use(operand) => self.operand(operand),
            Rvalue::Binary(op, a, b) => self.binary(*op, a, b),
            Rvalue::Overflows(op, a, b) => {
                let a_ty = self.operand(a)?;
                if !(op.can_overflow() && self.is_int(a_ty)) {
                    let shown = show(self.db, a_ty);
                    self.error(format!("tests {op:?} on `{shown}` for overflow"));
                }
                self.binary(*op, a, b)?;
                Some(self.db.types.prim(Prim::Bool))
            }
            Rvalue::Unary(op, operand) => self.unary(*op, operand),
            Rvalue::Cast(cast, operand, to) => {
                let from = self.operand(operand)?;
                let fits = casts::cast(self.db, from, *to).map(|rule| rule.cast) == Some(*cast);
                if !fits {
                    let (from, shown) = (show(self.db, from), show(self.db, *to));
                    self.error(format!("casts `{from}` to `{shown}` with {cast:?}"));
                }
                Some(*to)
            }
            Rvalue::Coerce(coercion, operand, to) => {
                let from = self.operand(operand)?;
                if !self.coerces(*coercion, from, *to) {
                    let (from, shown) = (show(self.db, from), show(self.db, *to));
                    self.error(format!("coerces `{from}` to `{shown}` with {coercion:?}"));
                }
                Some(*to)
            }
            Rvalue::Ref { mutable, place } => {
                self.no_payload(place);
                let to = self.place(place)?;
                Some(self.db.types.intern(TyKind::Ref { mutable: *mutable, to }))
            }
            Rvalue::SubSlice { mutable, place, start, end } => {
                self.no_payload(place);
                let int = self.db.types.prim(Prim::I64);
                self.expect(start, int);
                self.expect(end, int);
                // Lowering slices arrays and slices; a `str` is sliced by a
                // `core` function, which checks character boundaries first.
                let ty = self.place(place)?;
                let to = match types::element(self.db, ty) {
                    Some(elem) => self.db.types.intern(TyKind::Slice(elem)),
                    None => {
                        let shown = show(self.db, ty);
                        self.error(format!("slices `{shown}`"));
                        return None;
                    }
                };
                Some(self.db.types.intern(TyKind::Ref { mutable: *mutable, to }))
            }
            Rvalue::Aggregate(ty, operands) => self.aggregate(*ty, operands),
            Rvalue::Variant { ty, index, payload } => {
                match types::fields(self.db, *ty) {
                    Some((fields, true)) if (*index as usize) < fields.len() => {
                        self.expect(payload, fields[*index as usize]);
                    }
                    _ => {
                        let shown = show(self.db, *ty);
                        self.error(format!("`{shown}` has no union variant {index}"));
                    }
                }
                Some(*ty)
            }
            Rvalue::Repeat(operand, count) => {
                let elem = self.operand(operand)?;
                let count = self.db.types.constant(i128::from(*count));
                Some(self.db.types.intern(TyKind::Array(elem, count)))
            }
            Rvalue::Null(ty) => {
                if !matches!(self.db.types.kind(*ty), TyKind::Optional(_)) {
                    let shown = show(self.db, *ty);
                    self.error(format!("`null` of `{shown}`, which is not optional"));
                }
                Some(*ty)
            }
            Rvalue::IsPresent(place) => {
                let ty = self.place(place)?;
                types::project(self.db, ty, Proj::Present).or_else(|| self.wrong("tests presence of", ty))?;
                Some(self.db.types.prim(Prim::Bool))
            }
            Rvalue::VariantIndex(place) => {
                let ty = self.place(place)?;
                match types::fields(self.db, ty) {
                    Some((_, true)) => Some(self.db.types.prim(Prim::U32)),
                    _ => self.wrong("reads the variant of", ty),
                }
            }
            Rvalue::Len(place) => {
                let ty = self.place(place)?;
                types::element(self.db, ty).or_else(|| self.wrong("takes the length of", ty))?;
                Some(self.db.types.prim(Prim::I64))
            }
            Rvalue::Call(callee, args) => self.call(callee, args),
            Rvalue::Intrinsic(which, args) => self.intrinsic(*which, args, None),
            Rvalue::Abstract(args) => {
                self.only_generic("holds a value only an instance knows");
                for arg in args.iter() {
                    self.operand(arg);
                }
                None
            }
        }
    }

    /// Reports `what` unless the body is a generic one lowered for the
    /// move check, the only body that holds what only an instance knows.
    fn only_generic(&mut self, what: &str) {
        if let Lowering::Instance(_) = self.body.source {
            self.error(format!("{what} in an instance"));
        }
    }

    /// Reports that the rvalue described by `what` does not apply to `ty`.
    fn wrong(&mut self, what: &str, ty: TyId) -> Option<TyId> {
        let shown = show(self.db, ty);
        self.error(format!("{what} `{shown}`"));
        None
    }

    fn no_payload(&mut self, place: &Place) {
        if self.body.in_payload(*place) {
            self.error("borrows into a union's payload".to_string());
        }
    }

    fn binary(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Option<TyId> {
        let (a_ty, b_ty) = (self.operand(a)?, self.operand(b)?);
        let fits = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                (a_ty == b_ty) && (self.is_int(a_ty) || self.is_float(a_ty))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                (a_ty == b_ty) && (self.is_int(a_ty) || self.is_prim(a_ty, Prim::Bool))
            }
            BinOp::Shl | BinOp::Shr => self.is_int(a_ty) && self.is_int(b_ty),
            BinOp::Eq | BinOp::Ne => self.same(a_ty, b_ty) && self.is_comparable(a_ty),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (a_ty == b_ty) && self.is_ordered(a_ty),
        };
        if !fits {
            let (a_shown, b_shown) = (show(self.db, a_ty), show(self.db, b_ty));
            self.error(format!("applies {op:?} to `{a_shown}` and `{b_shown}`"));
        }
        match op.is_comparison() {
            true => Some(self.db.types.prim(Prim::Bool)),
            false => Some(a_ty),
        }
    }

    fn unary(&mut self, op: UnOp, operand: &Operand) -> Option<TyId> {
        let ty = self.operand(operand)?;
        let fits = match op {
            UnOp::Neg => self.is_int(ty) || self.is_float(ty),
            UnOp::BitNot => self.is_int(ty),
            UnOp::Not => self.is_prim(ty, Prim::Bool),
        };
        if !fits {
            let shown = show(self.db, ty);
            self.error(format!("applies {op:?} to `{shown}`"));
        }
        Some(ty)
    }

    fn aggregate(&mut self, ty: TyId, operands: &[Operand]) -> Option<TyId> {
        let expected: Vec<TyId> = match self.db.types.kind(ty) {
            TyKind::Array(elem, len)
                if self.db.types.poly(len).as_constant() == i128::try_from(operands.len()).ok() =>
            {
                vec![elem; operands.len()]
            }
            _ => match types::fields(self.db, ty) {
                Some((fields, false)) if fields.len() == operands.len() => fields,
                _ => {
                    let shown = show(self.db, ty);
                    self.error(format!("builds `{shown}` from {} values", operands.len()));
                    return Some(ty);
                }
            },
        };
        for (operand, &field) in operands.iter().zip(&expected) {
            self.expect(operand, field);
        }
        Some(ty)
    }

    fn call(&mut self, callee: &Callee, args: &[Operand]) -> Option<TyId> {
        let (params, ret) = match callee {
            Callee::Fn(id) => instance::signature(self.db, *id),
            Callee::Value(function) => {
                let function_ty = self.operand(function)?;
                match self.db.types.kind(function_ty) {
                    TyKind::Fn { params, ret } => (self.db.types.list(params).into(), ret),
                    _ => return self.wrong("calls a value of type", function_ty),
                }
            }
            Callee::Dynamic { object, route, slot } => {
                let object_ty = self.operand(object)?;
                let any = match self.db.types.kind(object_ty) {
                    TyKind::Ref { to, .. } if matches!(self.db.types.kind(to), TyKind::Any(_)) => Some(to),
                    _ => None,
                };
                match any {
                    Some(any) => {
                        if !matches!(vtable::follow(self.db, any, route, *slot), Some(Slot::Method { .. })) {
                            let shown = show(self.db, any);
                            self.error(format!(
                                "calls slot {slot} by {route:?}, which is no method of `{shown}`"
                            ));
                        }
                    }
                    None => {
                        self.wrong("calls a method dynamically on", object_ty);
                    }
                }
                for arg in args {
                    self.operand(arg);
                }
                return None;
            }
        };
        if params.len() != args.len() {
            self.error(format!(
                "passes {} arguments for {} parameters",
                args.len(),
                params.len()
            ));
        }
        for (arg, &param) in args.iter().zip(params.iter()) {
            self.expect(arg, param);
        }
        Some(ret)
    }

    /// Whether `coercion` turns a value of type `from` into one of type
    /// `to`.
    fn coerces(&mut self, coercion: Coercion, from: TyId, to: TyId) -> bool {
        if self.erroneous(from) | self.erroneous(to) {
            return true;
        }
        let kinds = (self.db.types.kind(from), self.db.types.kind(to));
        match (coercion, kinds.0, kinds.1) {
            (Coercion::Never, TyKind::Prim(Prim::Never), _) => true,
            (Coercion::WrapOptional, _, TyKind::Optional(inner)) => inner == from,
            (Coercion::ClosureToFn, TyKind::Closure { captures, .. }, TyKind::Fn { .. }) => captures.is_empty(),
            (Coercion::Bounds, TyKind::Type(_), TyKind::Type(_)) => true,
            (
                Coercion::Ref { to_shared, pointee },
                TyKind::Ref { mutable: had, to: a },
                TyKind::Ref { mutable: has, to: b },
            ) => {
                let shares = match to_shared {
                    true => !has,
                    false => had == has,
                };
                let converts = match (pointee, self.db.types.kind(a), self.db.types.kind(b)) {
                    (Pointee::Same, _, _) => a == b,
                    (Pointee::ArrayToSlice, TyKind::Array(x, _), TyKind::Slice(y)) => x == y,
                    (Pointee::ToAny, kind, TyKind::Any(_)) => !matches!(kind, TyKind::Any(_)),
                    (Pointee::Upcast, TyKind::Any(_), TyKind::Any(_)) => vtable::upcast_routes(self.db, a, b).is_some(),
                    // The checker writes a deref as a call, so none is left.
                    _ => false,
                };
                shares && converts
            }
            _ => false,
        }
    }

    /// The type of the intrinsic call `which` on `args`, assigned to a
    /// place of type `dest` when it is known, after checking that the
    /// interpreter and the back ends can run it as they do.
    fn intrinsic(&mut self, which: Intrinsic, args: &[Operand], dest: Option<TyId>) -> Option<TyId> {
        let tys: Vec<Option<TyId>> = args.iter().map(|arg| self.operand(arg)).collect();
        if intrinsic_ops::op(which) != IntrinsicOp::Runtime {
            self.error(format!("keeps the intrinsic {which:?}, which lowers to an operation"));
            return None;
        }
        let (Some(tys), Some(dest)) = (tys.into_iter().collect::<Option<Vec<TyId>>>(), dest) else {
            return dest;
        };
        if tys.iter().any(|&ty| self.erroneous(ty)) || self.erroneous(dest) {
            return Some(dest);
        }
        let kind = |db: &Db, ty: TyId| db.types.kind(ty);
        let referent = |db: &Db, ty: TyId| match db.types.kind(ty) {
            TyKind::Ref { to, .. } => Some(to),
            _ => None,
        };
        let any_ref =
            |db: &Db, ty: TyId| referent(db, ty).is_some_and(|to| matches!(db.types.kind(to), TyKind::Any(_)));
        let slice_ref = |db: &Db, ty: TyId| match referent(db, ty).map(|to| db.types.kind(to)) {
            Some(TyKind::Slice(elem)) => Some(elem),
            _ => None,
        };
        let fits = match (which, tys.as_slice()) {
            (Intrinsic::Alloc, &[value]) => referent(self.db, dest) == Some(value),
            (Intrinsic::Copy, &[dst, src]) => {
                matches!(kind(self.db, dst), TyKind::Ref { mutable: true, .. })
                    && slice_ref(self.db, dst).is_some()
                    && (slice_ref(self.db, dst) == slice_ref(self.db, src))
                    && self.is_prim(dest, Prim::Void)
            }
            (Intrinsic::Reify, &[info]) => {
                (info == crate::reflect::type_info_ty(self.db)) && matches!(kind(self.db, dest), TyKind::Type(_))
            }
            (Intrinsic::AnyTypeId, &[object]) => {
                any_ref(self.db, object) && (dest == crate::reflect::type_id_ty(self.db))
            }
            (Intrinsic::AnyRef | Intrinsic::AnyMut, &[object]) => {
                let wanted = match kind(self.db, dest) {
                    TyKind::Optional(inner) => referent(self.db, inner),
                    _ => None,
                };
                any_ref(self.db, object) && wanted.is_some_and(|to| self.db.types.is_concrete(to))
            }
            (Intrinsic::Same, &[a, b]) => (a == b) && referent(self.db, a).is_some() && self.is_prim(dest, Prim::Bool),
            (Intrinsic::AllocN, &[count]) => self.is_int(count) && slice_ref(self.db, dest).is_some(),
            (Intrinsic::Read, &[reference]) => referent(self.db, reference) == Some(dest),
            (Intrinsic::Bitcast, &[value]) => bitcast::same_layout(self.db, value, dest),
            _ => false,
        };
        if !fits {
            let (shown, dest) = (
                tys.iter().map(|&ty| show(self.db, ty)).collect::<Vec<_>>().join(", "),
                show(self.db, dest),
            );
            self.error(format!("calls the intrinsic {which:?} on ({shown}) for a `{dest}`"));
        }
        Some(dest)
    }

    /// Whether a value of type `found` may be stored where `expected` is
    /// wanted: the same type. A type with an error in it is not compared:
    /// its error is the body's (`erroneous`), and such a body never runs.
    fn same(&mut self, expected: TyId, found: TyId) -> bool {
        (expected == found) || (self.erroneous(expected) | self.erroneous(found))
    }

    fn is_prim(&self, ty: TyId, prim: Prim) -> bool {
        self.db.types.kind(ty) == TyKind::Prim(prim)
    }

    fn is_int(&self, ty: TyId) -> bool {
        matches!(self.db.types.kind(ty), TyKind::Prim(prim) if prim.is_int())
    }

    fn is_float(&self, ty: TyId) -> bool {
        matches!(self.db.types.kind(ty), TyKind::Prim(prim) if prim.is_float())
    }

    fn is_enum(&self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Enum { .. } => true,
            TyKind::Named { def, .. } => self.db.def(def).kind == DefKind::Enum,
            _ => false,
        }
    }

    /// Types `Eq` and `Ne` compare directly: primitive values, enums and
    /// raw pointers. Anything else is compared through its `Eq` impl.
    fn is_comparable(&self, ty: TyId) -> bool {
        match self.db.types.kind(ty) {
            TyKind::Prim(prim) => !matches!(prim, Prim::Void | Prim::Never | Prim::Str),
            // A raw pointer to an unsized type is several words, which
            // lowering compares one by one (`compare::raw_words`).
            TyKind::Raw(to) => !crate::layout::is_unsized(self.db, to),
            TyKind::Type(_) => true,
            _ => self.is_enum(ty),
        }
    }

    /// Types the ordering comparisons apply to directly.
    fn is_ordered(&self, ty: TyId) -> bool {
        self.is_int(ty)
            || self.is_float(ty)
            || self.is_prim(ty, Prim::Char)
            || self.is_prim(ty, Prim::Bool)
            || self.is_enum(ty)
    }
}
