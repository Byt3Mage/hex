//! `?t`, `t!e`, `*own t`, `*t`, `*mut t`, and `[t; n]`, where `t`, `e`, or `n` is a value
//! that code computes while it runs at compile time (spec 7.5.9). One whose parts are all
//! known where it is written is a type like any other, which `types::lower` reads.
//!
//! In the same way it may compute the arguments of a type constructor, and those of a
//! function that are otherwise known while a body is checked: `List(t)`, `sizeof(t)`.
//! What the call is of is then found as it runs (`eval::later`).

use hex_syntax::{
    ast::{ExprId, ExprKind, UnOp},
    span::Span,
    visit::{Child, for_each_child, for_each_in_block},
};

use super::{
    BodyErrorKind, Checker, Want,
    comptime::within,
    tree::{FnRef, Kind, Later, Node, Stands},
};
use crate::{
    resolve::{DefId, DefKind, Res},
    types::{
        items::ParamKind,
        subst::Subst,
        ty::{Arg, TyId, TyKind},
        value::Value,
    },
};

impl Checker<'_> {
    /// `op operand` where a value is written, for an operator that makes a type.
    pub fn derived_type(&mut self, expr: ExprId, op: UnOp, operand: ExprId) -> Node {
        let is_written = self.lower(|lower| lower.is_type_expr(operand));
        if !self.in_comptime || (is_written && !self.names_local(operand)) {
            return self.type_value(expr);
        }
        let span = self.span(expr);
        let value = self.expr(operand, Want::Nothing);
        let ty = self.known(self.body[value].ty, self.span(operand));
        let name = match (self.kind(ty), op) {
            (TyKind::Error(_), _) => return self.node(Kind::Error, ty, span),
            (TyKind::Type(_), UnOp::Optional) => "optional_of",
            (TyKind::Type(_), UnOp::RawOwn) => "own_of",
            (TyKind::Type(_), UnOp::RawMut) => "raw_mut_of",
            (TyKind::Type(_), _) => "raw_of",
            // What a pointer points at.
            (_, UnOp::Deref) => return self.deref_value(value, span),
            _ => return self.not_a_value(expr),
        };
        self.make_type(name, vec![value], span)
    }

    /// `ok!error` where a value is written.
    pub fn result_type(&mut self, expr: ExprId, ok: ExprId, error: ExprId) -> Node {
        let span = self.span(expr);
        let mut is_known = true;
        for part in [ok, error] {
            let is_written = self.lower(|lower| lower.is_type_expr(part));
            if !is_written && !self.in_comptime {
                return self.not_a_result(part);
            }
            is_known &= is_written && (!self.in_comptime || !self.names_local(part));
        }
        if is_known {
            return self.type_value(expr);
        }
        let mut parts = Vec::with_capacity(2);
        for part in [ok, error] {
            let value = self.expr(part, Want::Nothing);
            let ty = self.known(self.body[value].ty, self.span(part));
            match self.kind(ty) {
                TyKind::Error(_) => return self.node(Kind::Error, ty, span),
                TyKind::Type(_) => parts.push(value),
                _ => return self.not_a_result(part),
            }
        }
        self.make_type("result_of", parts, span)
    }

    /// `part` is beside the `!` of a result type, and no type.
    fn not_a_result(&mut self, part: ExprId) -> Node {
        let span = self.span(part);
        let name = self.source(span);
        self.fail(span, BodyErrorKind::NotAResult { name })
    }

    /// `[elem; len]` where a value is written.
    pub fn array_type(&mut self, expr: ExprId, elem: ExprId, len: ExprId) -> Node {
        let span = self.span(expr);
        let is_written = self.lower(|lower| lower.is_type_expr(elem));
        if is_written && (!self.in_comptime || !(self.names_local(elem) || self.names_local(len))) {
            return self.type_value(expr);
        }
        let not_a_type = |this: &mut Self| {
            let (elem, len) = (this.source(this.span(elem)), this.source(this.span(len)));
            this.fail(span, BodyErrorKind::ArrayTypeValue { elem, len })
        };
        if !self.in_comptime {
            return not_a_type(self);
        }
        let value = self.expr(elem, Want::Nothing);
        let ty = self.known(self.body[value].ty, self.span(elem));
        match self.kind(ty) {
            TyKind::Error(_) => return self.node(Kind::Error, ty, span),
            TyKind::Type(_) => {}
            _ => return not_a_type(self),
        }
        let usize_ty = self.usize();
        let len = self.expr(len, Want::To(usize_ty));
        self.make_type("array_of", vec![value, len], span)
    }

    /// `base is set` where a value is written.
    pub fn pattern_type(&mut self, expr: ExprId) -> Node {
        match self.in_comptime && self.names_local(expr) {
            true => self.fail(self.span(expr), BodyErrorKind::PatternLocal),
            false => self.type_value(expr),
        }
    }

    /// Whether `expr` names a local of the code around it, which has its value only when the
    /// code runs. What `@typeof` asks about is not evaluated, and what a `comptime` is of
    /// is computed on its own.
    pub fn names_local(&self, expr: ExprId) -> bool {
        self.uses_local(expr, self.span(expr))
    }

    fn uses_local(&self, expr: ExprId, whole: Span) -> bool {
        let ast = &self.parsed.ast;
        match (ast[expr].kind, self.res.names.get(&expr)) {
            (_, Some(&Res::Local(local))) => {
                let is_own = within(self.res.locals[local.index()].name.span, whole);
                return !is_own && matches!(self.stands_for(local), Stands::Local(_)) && !self.is_outside(local);
            }
            (ExprKind::Builtin { .. }, Some(&Res::Def(def))) if self.db.name_of(def) == "typeof" => return false,
            (ExprKind::Unary { op: UnOp::Comptime, .. }, _) => return false,
            _ => {}
        }
        let mut found = false;
        for_each_child(ast, expr, |child| match child {
            Child::Expr(child) => found |= self.uses_local(child, whole),
            Child::Block(block) => for_each_in_block(ast, block, |child| found |= self.uses_local(child, whole)),
        });
        found
    }

    // ---------------------------------------------------------------------
    // Arguments that the code computes

    /// The type that a call of `callee` gives, a type constructor or an alias, when the code
    /// computes some of its arguments. `None` for any other call.
    pub fn applied_type(&mut self, callee: ExprId, args: &[ExprId], span: Span) -> Option<Node> {
        let Some(&Res::Def(def)) = self.res.names.get(&callee) else { return None };
        let is_type = matches!(self.db.def(def).kind, DefKind::Struct | DefKind::Union | DefKind::Const);
        if !is_type || !args.iter().any(|&arg| self.is_later(arg)) {
            return None;
        }
        Some(
            self.apply_type(def, args, span)
                .unwrap_or_else(|| self.failed_here(span)),
        )
    }

    /// `None` when it has an error, or depends on parameters and is found in each instance.
    fn apply_type(&mut self, def: DefId, args: &[ExprId], span: Span) -> Option<Node> {
        let parsed = self.parsed.clone();
        let shapes = self.db.param_shapes(def);
        let is_origin = |shape: &ParamKind| matches!(shape, ParamKind::Origin { .. });
        let (origins, args): (Vec<ExprId>, Vec<ExprId>) = args
            .iter()
            .partition(|&&arg| matches!(parsed.ast[arg].kind, ExprKind::Origin(_)));
        let (mut origins, mut args) = (origins.iter(), args.iter());
        let expected = shapes.iter().filter(|&shape| !is_origin(shape)).count();
        let found = args.clone().count();
        if expected != found {
            let kind = BodyErrorKind::TypeArgCount { name: self.db.name_of(def), expected, found };
            self.error(span, kind);
            return None;
        }
        let mut later = Vec::new();
        let mut all: Vec<Arg> = Vec::with_capacity(shapes.len());
        for shape in shapes.iter() {
            let arg = match *shape {
                // One that is left out is not known.
                ParamKind::Origin { .. } => match origins.next().map(|&arg| parsed.ast[arg].kind) {
                    Some(ExprKind::Origin(origin)) => {
                        let origin = self.lower(|lower| lower.origin(origin));
                        self.given(Arg::Origin(origin))
                    }
                    _ => Arg::Origin(self.db.types.erased),
                },
                ParamKind::Type(_) => self.type_arg(*args.next()?, all.len(), &mut later)?,
                ParamKind::Value(ty) => {
                    let expr = *args.next()?;
                    self.knows_type(def, ty, &later, self.span(expr))?;
                    let own = self.db.types.list_of(&all);
                    let ty = Subst::of(def, own).ty(self.db, self.env, ty);
                    self.number_arg(expr, ty, all.len(), &mut later)?
                }
            };
            all.push(arg);
        }
        let of = FnRef { def, args: self.db.types.list_of(&all) };
        let ty = self.type_ty();
        Some(self.apply(of, later, Vec::new(), ty, span))
    }

    /// Whether the code computes `expr`, an argument that is otherwise known while a body is
    /// checked.
    pub fn is_later(&self, expr: ExprId) -> bool {
        self.in_comptime && self.names_local(expr)
    }

    /// `arg`, which is written for a parameter: with its origins when the code runs at compile
    /// time, which carries them (`types::given`).
    pub fn given(&mut self, arg: Arg) -> Arg {
        match self.in_comptime {
            true => self.db.types.arg_as_value(arg),
            false => self.db.types.erase_arg(arg),
        }
    }

    /// The type `expr` for the parameter number `place`. One that the code computes is added to
    /// `later`, and something stands in for it.
    pub fn type_arg(&mut self, expr: ExprId, place: usize, later: &mut Vec<(u32, Node)>) -> Option<Arg> {
        if !self.is_later(expr) {
            let ty = self.lower(|lower| lower.ty(expr));
            return Some(self.given(Arg::Ty(ty)));
        }
        let node = self.expr(expr, Want::Nothing);
        let span = self.span(expr);
        let ty = self.known(self.body[node].ty, span);
        match self.kind(ty) {
            TyKind::Type(_) => {}
            TyKind::Error(_) => return None,
            _ => {
                let (what, ty) = (self.source(span), self.show(ty));
                self.error(span, BodyErrorKind::NoTypeValue { what, ty });
                return None;
            }
        }
        later.push((place as u32, node));
        Some(Arg::Ty(self.void()))
    }

    /// The value `expr` for the parameter number `place`, of the type `ty`, as `type_arg`.
    pub fn number_arg(&mut self, expr: ExprId, ty: TyId, place: usize, later: &mut Vec<(u32, Node)>) -> Option<Arg> {
        if !self.is_later(expr) {
            return self.value_arg(expr, ty).map(Arg::Value);
        }
        let node = self.expr(expr, Want::To(ty));
        if self.is_error(self.body[node].ty) {
            return None;
        }
        later.push((place as u32, node));
        Some(Arg::Value(self.db.types.intern_value(Value::constant(0))))
    }

    /// Reports it at `at` when the type `ty` in the declaration `def` depends on an argument
    /// in `later`, since each expression has a type before the code runs.
    pub fn knows_type(&mut self, def: DefId, ty: TyId, later: &[(u32, Node)], at: Span) -> Option<()> {
        match self.depends_on(def, ty, later) {
            true => {
                let name = self.db.name_of(def);
                self.error(at, BodyErrorKind::LaterArgType { name });
                None
            }
            false => Some(()),
        }
    }

    /// Whether `ty`, in the declaration `def`, depends on an argument in `later`.
    pub fn depends_on(&self, def: DefId, ty: TyId, later: &[(u32, Node)]) -> bool {
        let mut found = false;
        self.db.types.each_param_in(Arg::Ty(ty), &mut |param| {
            found |= (param.owner == def) && later.iter().any(|&(place, _)| place == param.index);
        });
        found
    }

    /// The call of `of` whose arguments `later` the code computes, with `args` after them.
    pub fn apply(&mut self, of: FnRef, later: Vec<(u32, Node)>, args: Vec<Node>, ty: TyId, span: Span) -> Node {
        let (places, mut all): (Vec<u32>, Vec<Node>) = later.into_iter().unzip();
        all.extend(args);
        let what = Later::Apply { of, places: self.db.types.list_of(&places) };
        self.node(Kind::Later { what, args: all }, ty, span)
    }

    /// A call of the function `name` of `core::mem` that makes a type of `args`.
    fn make_type(&mut self, name: &str, args: Vec<Node>, span: Span) -> Node {
        let Some(def) = self.db.core_path(&["mem", name]) else {
            return self.fail(span, BodyErrorKind::MissingCore { name: format!("mem::{name}") });
        };
        let ty = self.type_ty();
        let own = self.db.types.list_of(&[Arg::Ty(ty)]);
        self.node(Kind::Call { callee: FnRef { def, args: own }, args }, ty, span)
    }
}
