//! The invariants of a MIR body, checked after lowering and after each pass
//! in tests. A failure is a compiler bug, never a user error, so the
//! result is a list of plain messages such as
//! `bb2[1]: assigns `bool` to a place of type `i64``.
//!
//! What is checked:
//!
//! - the local layout (`_0` returns, then the arguments) and that every
//!   block is finished and jumps only to blocks that exist;
//! - every place: its base exists and each projection applies to the type
//!   it is used on (`types::project`), and an index is held in an `int`;
//! - no reference or slice is taken into a union's payload;
//! - every rvalue's operands have the types it needs, and its type is the
//!   type of the place it is assigned to;
//! - conditions are `bool`, and a `Switch` switches on an integer, a
//!   `bool`, a `char` or an enum.
//!
//! The result types of `Intrinsic` and `Callee::Dynamic` calls are not
//! known from the MIR alone; they take the type of their destination.

use super::{
    body::{Body, LocalKind},
    instance,
    operand::Operand,
    place::{Place, Proj},
    stmt::{BinOp, Callee, Rvalue, Stmt, Terminator, UnOp},
    types,
};
use crate::{
    db::Db,
    resolve::DefKind,
    sema::{
        display::show,
        tables::casts,
        ty::{Prim, TyId, TyKind},
    },
};

/// Every broken invariant of `body`; empty when it is well formed.
pub fn verify(db: &mut Db, body: &Body) -> Vec<String> {
    let mut verifier = Verifier {
        db,
        body,
        at: String::from("body"),
        errors: Vec::new(),
    };
    verifier.run();
    verifier.errors
}

struct Verifier<'a> {
    db: &'a mut Db,
    body: &'a Body,
    /// Where the current check is, for messages: `bb2[1]` or
    /// `bb2 terminator`.
    at: String,
    errors: Vec<String>,
}

impl Verifier<'_> {
    fn run(&mut self) {
        self.layout();
        for (b, block) in self.body.blocks.iter().enumerate() {
            for (i, stmt) in block.stmts.iter().enumerate() {
                self.at = format!("bb{b}[{i}]");
                self.stmt(stmt);
            }
            self.at = format!("bb{b} terminator");
            match &block.term {
                Some(term) => self.terminator(term),
                None => self.error("the block is not finished".to_string()),
            }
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
                let value = self.rvalue(rvalue);
                if let (Some(dest), Some(value)) = (dest, value)
                    && dest != value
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
            Operand::Copy(place) | Operand::Move(place) => self.place(place),
            Operand::Const(constant) => Some(types::const_ty(self.db, constant)),
        }
    }

    /// Requires `operand` to have type `expected`.
    fn expect(&mut self, operand: &Operand, expected: TyId) {
        if let Some(found) = self.operand(operand)
            && found != expected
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
                if casts::cast(self.db, from, *to).map(|rule| rule.cast) != Some(*cast) {
                    let (from, shown) = (show(self.db, from), show(self.db, *to));
                    self.error(format!("casts `{from}` to `{shown}` with {cast:?}"));
                }
                Some(*to)
            }
            Rvalue::Coerce(_, operand, to) => {
                self.operand(operand)?;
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
                let ty = self.place(place)?;
                let to = match types::element(self.db, ty) {
                    Some(elem) => self.db.types.intern(TyKind::Slice(elem)),
                    None if self.is_prim(ty, Prim::Str) => ty,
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
                let count = self.db.types.constant(*count as i64);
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
            Rvalue::Intrinsic(_, args) => {
                for arg in args.iter() {
                    self.operand(arg);
                }
                None
            }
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
            BinOp::Eq | BinOp::Ne => (a_ty == b_ty) && self.is_comparable(a_ty),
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
            TyKind::Array(elem, len) if self.db.types.poly(len).as_constant() == Some(operands.len() as i64) => {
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
            Callee::Dynamic { object, .. } => {
                let object_ty = self.operand(object)?;
                let is_any = match self.db.types.kind(object_ty) {
                    TyKind::Ref { to, .. } => matches!(self.db.types.kind(to), TyKind::Any(_)),
                    _ => false,
                };
                if !is_any {
                    self.wrong("calls a method dynamically on", object_ty);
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
            TyKind::Raw(_) | TyKind::Type(_) => true,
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
