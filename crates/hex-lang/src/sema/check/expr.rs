//! Expressions: the dispatch over every kind of expression, and the simple
//! kinds that need no file of their own: literals, names, blocks and `let`,
//! field access, indexing, and unwrapping.
//!
//! References in front of a value are looked through explicitly: reading a
//! field of `&&P` makes two `Deref` nodes and then the `Field`, so lowering
//! sees every step.

use super::{Checker, Decision, place::MAX_DEREFS};
use crate::{
    diagnostics::Reported,
    resolve::{DefKind, LocalId, Res},
    sema::{
        errors::SemaErrorKind,
        items::AdtKind,
        subst::Subst,
        thir::{BindMode, Callee, TExprId, TExprKind, TLocal, TPatKind, TStmt},
        ty::{Field, GenericId, List, Prim, TyId, TyKind, VarKind},
    },
    syntax::{ast::*, span::Span},
};

impl Checker<'_> {
    /// The node of `expr`. `hint` is the type the context expects, if any:
    /// literals such as `null` and `.{ ... }` take it, and blocks and
    /// branches convert their value to it. The caller converts the result
    /// to what it needs.
    pub(super) fn expr(&mut self, expr: ExprId, hint: Option<TyId>) -> TExprId {
        crate::stack::deep(|| {
            let as_callee = std::mem::take(&mut self.as_callee);
            if self.comptime
                && hint.is_some_and(|hint| {
                    let hint = self.resolved(hint);
                    self.is_type(hint)
                })
                && self.reads_as_type(expr)
            {
                return self.type_as_value(expr);
            }
            let ast = self.ast();
            let node = match &ast.ast[expr].kind {
                ExprKind::Lit(lit) => self.literal(expr, *lit, hint),
                ExprKind::Name(_) => {
                    let node = self.name_value(expr, &[]);
                    self.fn_value(expr, node, as_callee)
                }
                ExprKind::Path { base, name } => {
                    let node = self.path_value(expr, *base, *name, &[]);
                    self.fn_value(expr, node, as_callee)
                }
                ExprKind::Field { base, name } => self.field(expr, *base, *name),
                ExprKind::OptField { base, name } => self.opt_field(expr, *base, *name),
                ExprKind::Call { callee, inferred, args } => self.call(
                    expr,
                    *callee,
                    inferred.map(|list| ast.ast.list(list)),
                    ast.ast.list(*args),
                    hint,
                ),
                ExprKind::Instantiate { base, inferred } => {
                    let explicit = ast.ast.list(*inferred);
                    let node = match ast.ast[*base].kind {
                        ExprKind::Name(_) => self.name_value(*base, explicit),
                        ExprKind::Path { base: of, name } => self.path_value(*base, of, name, explicit),
                        // The parser makes one only after a name or a path.
                        _ => {
                            let span = self.span(expr);
                            let reported = self.internal(span, "explicit arguments follow neither a name nor a path");
                            return self.error_node(span, reported);
                        }
                    };
                    self.fn_value(expr, node, as_callee)
                }
                ExprKind::Builtin { name, args } => self.builtin(expr, *name, ast.ast.list(*args), hint),
                ExprKind::Index { base, index } => self.index(expr, *base, *index),
                ExprKind::Unwrap(base) => self.unwrap(expr, *base),
                ExprKind::StructLit { ty, fields } => self.struct_lit(expr, *ty, ast.ast.list(*fields), hint),
                ExprKind::EnumLit(name) => self.enum_lit(expr, *name, hint),
                ExprKind::Spread(_) => {
                    let span = self.span(expr);
                    let reported = self
                        .refuse_spreads(&[expr])
                        .unwrap_or_else(|| self.internal(span, "a spread is not a spread"));
                    self.error_node(span, reported)
                }
                ExprKind::Array(elems) => self.array(expr, ast.ast.list(*elems), hint),
                ExprKind::ArrayRepeat { elem, len } => self.array_repeat(expr, *elem, *len, hint),
                ExprKind::Range { start, end, is_count, inclusive } => {
                    self.range(expr, *start, *end, *is_count, *inclusive)
                }
                ExprKind::Unary { op, operand } => self.unary(expr, *op, *operand, hint),
                ExprKind::Binary { op, lhs, rhs } => self.binary(expr, *op, *lhs, *rhs),
                ExprKind::Cast { expr: value, ty } => self.cast(expr, *value, *ty),
                ExprKind::Assign { lhs, rhs } => self.assign(expr, *lhs, *rhs),
                ExprKind::CompoundAssign { op, lhs, rhs } => self.compound_assign(expr, *op, *lhs, *rhs),
                ExprKind::Catch { lhs, binding, handler } => self.catch(expr, *lhs, *binding, *handler),
                ExprKind::Paren(inner) => {
                    self.as_callee = as_callee;
                    self.expr(*inner, hint)
                }
                ExprKind::Block(block) => self.block(block, hint),
                ExprKind::Unsafe(block) => {
                    self.unsafe_depth += 1;
                    let node = self.block(block, hint);
                    self.unsafe_depth -= 1;
                    node
                }
                ExprKind::If { cond, then, otherwise } => self.if_expr(expr, *cond, then, *otherwise, hint),
                ExprKind::Match { scrutinee, arms } => self.match_expr(expr, *scrutinee, ast.ast.list(*arms), hint),
                ExprKind::While { cond, body, .. } => self.while_loop(expr, *cond, body),
                ExprKind::For { pat, iter, body, .. } => self.for_loop(expr, *pat, *iter, body),
                ExprKind::Loop { body, .. } => self.loop_expr(expr, body, hint),
                ExprKind::Break { value, .. } => self.break_expr(expr, *value),
                ExprKind::Continue { .. } => self.continue_expr(expr),
                ExprKind::Return(value) => self.return_expr(expr, *value),
                ExprKind::Closure { params, ret, .. } => self.closure(expr, ast.ast.list(*params), *ret, hint),
                ExprKind::Is { lhs, rhs, .. } => self.is_test(expr, *lhs, *rhs),
                ExprKind::SelfType
                | ExprKind::FnType { .. }
                | ExprKind::StructType { .. }
                | ExprKind::UnionType { .. }
                | ExprKind::EnumType { .. }
                | ExprKind::TypeType { .. } => self.type_as_value(expr),
                ExprKind::Error => {
                    let span = self.span(expr);
                    let reported = self.parse_error(expr);
                    self.error_node(span, reported)
                }
            };
            self.at_compile_time(expr, node, hint)
        })
    }

    /// `node`, checked for `expr` in code that runs at run time, or `expr`
    /// computed at compile time when the rules for comptime-only types ask
    /// for it: a call with an argument or a result of comptime-only type
    /// (spec 5.6.5), and a part of a compile-time value of comptime-only
    /// type whose own type is not (5.6.4), such as `f.name` of a
    /// `comptime for` item, or its tag, and a comparison of two such
    /// values. What is left of comptime-only type in run-time
    /// code is refused once the body is lowered (`mir::mono`).
    fn at_compile_time(&mut self, expr: ExprId, node: TExprId, hint: Option<TyId>) -> TExprId {
        if self.comptime || (self.unevaluated > 0) {
            return node;
        }
        let ty = self.resolved(self.out[node].ty);
        let computed = match self.out[node].kind {
            TExprKind::Call { args, .. } => {
                let args = self.out.list(args).to_vec();
                self.comptime_only(ty) || args.into_iter().any(|arg| self.comptime_only(self.out[arg].ty))
            }
            TExprKind::Field { base, .. }
            | TExprKind::UnionField { base, .. }
            | TExprKind::Index { base, .. }
            | TExprKind::Unwrap(base)
            | TExprKind::Present(base)
            | TExprKind::Deref(base)
            | TExprKind::Tag(base)
            | TExprKind::TagName(base)
            | TExprKind::IsVariant { value: base, .. } => {
                !self.comptime_only(ty) && self.comptime_only(self.out[base].ty) && self.compile_time_root(base)
            }
            // Two compile-time values of comptime-only type compared, as
            // two `module`s are.
            TExprKind::Compare { lhs, rhs, .. } => [lhs, rhs]
                .into_iter()
                .all(|side| self.comptime_only(self.out[side].ty) && self.compile_time_root(side)),
            _ => false,
        };
        match computed {
            true => self.comptime_value(expr, expr, hint),
            false => node,
        }
    }

    /// Whether `ty`, as far as inference knows it, is comptime-only.
    fn comptime_only(&mut self, ty: TyId) -> bool {
        let ty = self.resolved(ty);
        crate::sema::items::comptime_only(self.db, ty)
    }

    /// Whether `node` is a compile-time value, or a part of one: a
    /// `comptime for` item, a value computed on its own, a type, a module,
    /// a list of declarations, a comptime parameter, or a constant.
    fn compile_time_root(&self, mut node: TExprId) -> bool {
        loop {
            match self.out[node].kind {
                TExprKind::Field { base, .. }
                | TExprKind::UnionField { base, .. }
                | TExprKind::Index { base, .. }
                | TExprKind::Unwrap(base)
                | TExprKind::Present(base)
                | TExprKind::Deref(base) => node = base,
                TExprKind::Static(_)
                | TExprKind::Comptime(_)
                | TExprKind::Type(_)
                | TExprKind::Module(_)
                | TExprKind::Decls { .. }
                | TExprKind::ConstParam(_)
                | TExprKind::Const(_)
                | TExprKind::AssocConst(_) => return true,
                _ => return false,
            }
        }
    }

    /// A type written where a value is needed: a value of type `type` in
    /// code that runs at compile time, an error anywhere else.
    pub(super) fn type_as_value(&mut self, expr: ExprId) -> TExprId {
        if !self.comptime {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::TypeAsValue { what });
        }
        let ty = self.lower_ty(expr);
        let type_ty = self.intern(TyKind::Type(List::EMPTY));
        self.node_at(expr, TExprKind::Type(ty), type_ty)
    }

    /// Whether `expr` is written as a type, though it could also read as a
    /// value: `[T; 4]` is an array type or an array, `&T` a reference type
    /// or a borrow, `List(int)` a type or a call. Where a `type` is
    /// expected it is read as the type.
    pub(super) fn reads_as_type(&self, expr: ExprId) -> bool {
        crate::stack::deep(|| {
            let ast = &self.parsed.ast;
            let names_type = |name: ExprId| match self.res.names.get(&name) {
                Some(Res::Def(def)) => {
                    matches!(self.db.def(*def).kind, DefKind::Struct | DefKind::Union | DefKind::Enum)
                }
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
        })
    }

    // ---------------------------------------------------------------------
    // Literals

    fn literal(&mut self, expr: ExprId, lit: Lit, hint: Option<TyId>) -> TExprId {
        let ty = match lit {
            Lit::Int(_) => self.infer.fresh(&mut self.db.types, VarKind::Int),
            Lit::Float(_) => self.infer.fresh(&mut self.db.types, VarKind::Float),
            Lit::Str(_) => {
                let str_ty = self.prim(Prim::Str);
                self.intern(TyKind::Ref { mutable: false, to: str_ty })
            }
            Lit::Char(_) => self.prim(Prim::Char),
            Lit::Bool(_) => self.prim(Prim::Bool),
            Lit::Null => match hint {
                Some(hint) if matches!(self.kind(hint), TyKind::Optional(_)) => self.shallow(hint),
                _ => {
                    let inner = self.fresh();
                    self.intern(TyKind::Optional(inner))
                }
            },
        };
        let node = self.node_at(expr, TExprKind::Lit { lit, negative: false }, ty);
        if let Lit::Int(_) | Lit::Float(_) = lit {
            // Its range is checked once its type is known, with the sign a
            // `-` in front gives it.
            self.decisions.push(Decision::Literal { node, lit });
        }
        node
    }

    /// An integer literal of type `ty` with value `value`, made by the
    /// checker itself.
    pub(super) fn int_node(&mut self, value: u64, ty: TyId, span: Span) -> TExprId {
        self.node(TExprKind::Lit { lit: Lit::Int(value), negative: false }, ty, span)
    }

    // ---------------------------------------------------------------------
    // Names

    /// A name used as a value. `explicit` are the arguments of explicit
    /// inference, as in `f<int>(x)`.
    pub(super) fn name_value(&mut self, expr: ExprId, explicit: &[ExprId]) -> TExprId {
        let Some(&res) = self.res.names.get(&expr) else {
            let span = self.span(expr);
            let reported = self.unresolved(expr);
            return self.error_node(span, reported);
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
                        let ty = self.sub(ty);
                        self.node_at(expr, TExprKind::ConstParam(GenericId { owner, index }), ty)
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
    fn local_value(&mut self, expr: ExprId, local: LocalId) -> TExprId {
        if let Some(item) = self.item_of(local) {
            let ty = self.db.statics.get(item).ty;
            return self.node_at(expr, TExprKind::Static(item), ty);
        }
        let declared = self.parsed.ast[self.res.locals[local.index()].pat].span;
        let inside = self
            .region
            .is_some_and(|region| (region.start <= declared.start) && (declared.end <= region.end));
        if self.standalone && (self.unevaluated == 0) && !inside {
            let what = self.text(expr);
            return self.fail(expr, SemaErrorKind::RunTimeInComptime { what });
        }
        let id = self.declare(local);
        let ty = self.out[id].ty;
        self.node_at(expr, TExprKind::Local(id), ty)
    }

    /// An item used as a value: a function or a constant.
    pub(super) fn def_value(&mut self, expr: ExprId, def: crate::resolve::DefId, explicit: &[ExprId]) -> TExprId {
        let kind = self.db.def(def).kind;
        match kind {
            DefKind::Fn => self.item_value(expr, def, None, explicit),
            // A constant with parameters is used only applied to arguments,
            // which `call` sees first.
            DefKind::Const if !self.db.generics(def).params.is_empty() => {
                let name = self.text(expr);
                let expected = self.db.generics(def).params.len();
                self.fail(expr, SemaErrorKind::ParamConstWithoutArgs { name, expected })
            }
            DefKind::Const => match self.db.const_type(def) {
                Some(ty) if !self.comptime && self.is_type(ty) => {
                    let what = self.text(expr);
                    self.fail(expr, SemaErrorKind::TypeAtRunTime { what })
                }
                Some(ty) => self.node_at(expr, TExprKind::Const(def), ty),
                None => {
                    let name = self.text(expr);
                    self.fail(expr, SemaErrorKind::CyclicConstant { name })
                }
            },
            DefKind::Module => self.module_value(expr, def),
            _ => self.type_as_value(expr),
        }
    }

    /// A path naming the module `def`, as a value of type `module` (spec
    /// 5.6.6). Like any value of comptime-only type, it is computed at
    /// compile time where run-time code passes it to a call, and refused
    /// where run-time code would hold it.
    pub(super) fn module_value(&mut self, expr: ExprId, def: crate::resolve::DefId) -> TExprId {
        let ty = self.prim(Prim::Module);
        self.node_at(expr, TExprKind::Module(def), ty)
    }

    /// A function used as a value, with its type.
    pub(super) fn fn_node(&mut self, expr: ExprId, callee: Callee, ty: TyId) -> TExprId {
        self.node_at(expr, TExprKind::Fn(callee), ty)
    }

    /// `node`, what `expr` names, unless it is a function with comptime
    /// parameters used as a value rather than called: a function value is
    /// called at run time, where nothing gives a comptime parameter its
    /// argument, which only a call's parentheses give (spec 7.1.1).
    fn fn_value(&mut self, expr: ExprId, node: TExprId, as_callee: bool) -> TExprId {
        if as_callee {
            return node;
        }
        let def = match &self.out[node].kind {
            TExprKind::Fn(Callee::Fn { def, .. } | Callee::Intrinsic { def: Some(def), .. }) => *def,
            TExprKind::Fn(Callee::Trait { method, .. }) => *method,
            _ => return node,
        };
        if crate::sema::items::comptime_positions(self.db, def).is_empty() {
            return node;
        }
        let name = crate::sema::display::def_name(self.db, def);
        self.fail(expr, SemaErrorKind::ComptimeFnValue { name })
    }

    // ---------------------------------------------------------------------
    // Blocks and `let`

    /// `defer e`: `e` is checked where it is written, as a statement whose
    /// value is dropped (a block must give `void`), with no loop of the
    /// function around it, so that nothing in it can jump out.
    fn defer_stmt(&mut self, expr: ExprId) -> TStmt {
        let ast = self.ast();
        let outer_loops = std::mem::take(&mut self.loops);
        let outer = std::mem::replace(&mut self.in_defer, true);
        let node = match ast.ast[expr].kind {
            ExprKind::Block(_) => {
                let void = self.prim(Prim::Void);
                self.check_expr(expr, void)
            }
            _ => self.expr(expr, None),
        };
        self.in_defer = outer;
        self.loops = outer_loops;
        TStmt::Defer(node)
    }

    /// A block: its last expression's value, or `void` without one, or
    /// `never` when a statement never finishes. With a hint, the last
    /// expression is converted to it and the block has the hinted type.
    /// Without a last expression, a statement with an error, such as a
    /// `return` with no function to leave, might have been meant to leave
    /// the block, so the block has the error's type instead of `void`.
    pub(super) fn block(&mut self, block: &Block, hint: Option<TyId>) -> TExprId {
        let ast = self.ast();
        let mut diverges = false;
        let mut erroneous = None;
        let at = self.begin::<TStmt>();
        for &stmt in ast.ast.list(block.stmts) {
            let stmt = match ast.ast[stmt].kind {
                StmtKind::Let { mutable, pat, ty, value, otherwise } => {
                    self.let_stmt(mutable, pat, ty, value, otherwise)
                }
                StmtKind::Expr { expr, semi } => {
                    let node = match semi {
                        true => self.expr(expr, None),
                        false => {
                            // A block-like statement without `;` gives nothing.
                            let void = self.prim(Prim::Void);
                            let node = self.expr(expr, Some(void));
                            self.coerce_to(node, void)
                        }
                    };
                    let ty = self.ty_of(node);
                    diverges |= self.kind(ty) == TyKind::Prim(Prim::Never);
                    erroneous = erroneous.or_else(|| self.erroneous(ty));
                    TStmt::Expr(node)
                }
                StmtKind::Defer(expr) => self.defer_stmt(expr),
                StmtKind::Item(_) => continue,
            };
            self.push(stmt);
        }
        let (tail, ty) = match (block.tail, hint) {
            (Some(tail), Some(expected)) => (Some(self.check_expr(tail, expected)), expected),
            (Some(tail), None) => {
                let node = self.expr(tail, None);
                (Some(node), self.ty_of(node))
            }
            (None, _) if diverges => (None, self.prim(Prim::Never)),
            (None, _) if let Some(reported) = erroneous => (None, self.error_ty(reported)),
            (None, Some(expected)) => {
                let void = self.prim(Prim::Void);
                let end = Span {
                    start: block.span.end.saturating_sub(1),
                    end: block.span.end,
                };
                self.unify(end, expected, void);
                (None, expected)
            }
            (None, None) => (None, self.prim(Prim::Void)),
        };
        let stmts = self.finish_list(at);
        self.node(TExprKind::Block { stmts, tail }, ty, block.span)
    }

    /// `let pat: ty = value else { otherwise };`, every part but the pattern
    /// optional. Without `otherwise` the pattern must be irrefutable; with
    /// it, the pattern may be refutable and `otherwise` must have type
    /// `never`. The resolver keeps the pattern's bindings out of
    /// `otherwise`.
    fn let_stmt(
        &mut self,
        mutable: bool,
        pat: PatId,
        ty: Option<ExprId>,
        value: Option<ExprId>,
        otherwise: Option<ExprId>,
    ) -> TStmt {
        let declared = ty.map(|ty| self.lower_ty(ty));
        let (value, ty) = match (declared, value) {
            (Some(declared), Some(value)) => (Some(self.check_expr(value, declared)), declared),
            (None, Some(value)) => {
                let node = self.expr(value, None);
                (Some(node), self.ty_of(node))
            }
            (Some(declared), None) => (None, declared),
            (None, None) => (None, self.fresh()),
        };
        let first = self.out.locals.len();
        let pat = self.binding_pattern(pat, ty, mutable);
        let otherwise = otherwise.map(|otherwise| self.let_else(otherwise));
        if value.is_none() {
            for index in first..self.out.locals.len() {
                let decl = &mut self.out.locals[index];
                decl.once = decl.source.is_some() && !decl.mutable;
            }
        }
        if otherwise.is_none() {
            self.decisions.push(Decision::Irrefutable { pat, in_let: true });
        }
        TStmt::Let { pat, value, otherwise }
    }

    /// The `else` block of a `let ... else`, which must leave: its type is
    /// `never`.
    fn let_else(&mut self, otherwise: ExprId) -> TExprId {
        let node = self.expr(otherwise, None);
        let ty = self.ty_of(node);
        // An error in the block was reported already.
        if !matches!(self.kind(ty), TyKind::Prim(Prim::Never) | TyKind::Error(_)) {
            let found = self.show(ty);
            let span = self.out[node].span;
            let _ = self.error(span, SemaErrorKind::LetElseFallsThrough { found });
        }
        node
    }

    /// Binds `value` to a local of the checker's own, giving the statement
    /// that does and the local. Desugared code reads such a local where the
    /// source evaluates an expression once but uses its value twice.
    pub(super) fn bind_temp(&mut self, value: TExprId) -> (TStmt, TLocal) {
        let (ty, span) = (self.out[value].ty, self.out[value].span);
        let local = self.temp(ty);
        let pat = self.pat_node(TPatKind::Bind { local, mode: BindMode::Value }, ty, span);
        (TStmt::Let { pat, value: Some(value), otherwise: None }, local)
    }

    /// A read of the local `local`, at `span`.
    pub(super) fn local_node(&mut self, local: TLocal, span: Span) -> TExprId {
        let ty = self.out[local].ty;
        self.node(TExprKind::Local(local), ty, span)
    }

    /// A block of `stmts` ending in `tail`, with `tail`'s type.
    pub(super) fn block_node(&mut self, stmts: &[TStmt], tail: TExprId) -> TExprId {
        let (ty, span) = (self.out[tail].ty, self.out[tail].span);
        let stmts = self.list(stmts);
        self.node(TExprKind::Block { stmts, tail: Some(tail) }, ty, span)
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

    /// `node` with `count` references in front of it looked through, one
    /// `Deref` node each.
    pub(super) fn derefs(&mut self, mut node: TExprId, count: u32) -> TExprId {
        for _ in 0..count {
            let (ty, span) = (self.out[node].ty, self.out[node].span);
            let to = match self.kind(ty) {
                TyKind::Ref { to, .. } | TyKind::Raw(to) => to,
                _ => {
                    let reported = self.internal(span, "a reference is looked through on a type that is none");
                    self.error_ty(reported)
                }
            };
            node = self.node(TExprKind::Deref(node), to, span);
        }
        node
    }

    /// `base.name`. A struct field reads as its own type. A union field
    /// reads as an optional: the payload when that field is the union's
    /// active one, and `null` otherwise.
    fn field(&mut self, expr: ExprId, base: ExprId, name: FieldName) -> TExprId {
        let base = self.expr(base, None);
        let base_ty = self.ty_of(base);
        let (ty, derefs) = self.strip_refs(base_ty);
        match self.field_of(expr, ty, name) {
            Ok((index, field_ty, union)) => {
                let base = self.derefs(base, derefs);
                self.field_node(expr, base, index, field_ty, union, derefs)
            }
            Err(reported) => {
                let span = self.span(expr);
                self.error_node(span, reported)
            }
        }
    }

    /// Field `index` of `base`, whose references are already looked
    /// through `derefs` of them: the field itself, or for a union, the
    /// optional its payload reads as.
    pub(super) fn field_node(
        &mut self,
        expr: ExprId,
        base: TExprId,
        index: u32,
        field_ty: TyId,
        union: bool,
        derefs: u32,
    ) -> TExprId {
        match union {
            true => {
                self.check_payload_read(expr, field_ty, derefs);
                let ty = self.intern(TyKind::Optional(field_ty));
                self.node_at(expr, TExprKind::UnionField { base, index }, ty)
            }
            false => self.node_at(expr, TExprKind::Field { base, index }, field_ty),
        }
    }

    /// `base?.name`: the field of the optional's value, as an optional. A
    /// union field is already read as an optional, so it is not wrapped a
    /// second time: `null` means either that `base` is `null` or that the
    /// field is not the active one.
    fn opt_field(&mut self, expr: ExprId, base: ExprId, name: FieldName) -> TExprId {
        let base_node = self.expr(base, None);
        let base_ty = self.ty_of(base_node);
        let inner = match self.optional_inner(base, base_ty) {
            Ok(value) => value,
            Err(reported) => {
                let span = self.span(expr);
                return self.error_node(span, reported);
            }
        };
        let (ty, derefs) = self.strip_refs(inner);
        match self.field_of(expr, ty, name) {
            Ok((index, field_ty, union)) => {
                let span = self.span(base);
                let chained = self.node(TExprKind::Chained, inner, span);
                let reached = self.derefs(chained, derefs);
                let then = self.field_node(expr, reached, index, field_ty, union, derefs);
                let ty = self.intern(TyKind::Optional(field_ty));
                self.node_at(
                    expr,
                    TExprKind::OptChain { base: base_node, then, flatten: union, take: false },
                    ty,
                )
            }
            Err(reported) => {
                let span = self.span(expr);
                self.error_node(span, reported)
            }
        }
    }

    /// Reading a union field is a by-value match on that variant: it
    /// copies a `Copy` payload, and moves the union when the payload is
    /// `Move`. Nothing can be moved out through a reference, so a `Move`
    /// payload reached through one is an error, as it is when a pattern
    /// binds one. Whether a by-value move is allowed where it happens is
    /// checked later, with every other move. Inside `@typeof`, nothing is
    /// read, so nothing moves.
    pub(super) fn check_payload_read(&mut self, expr: ExprId, payload: TyId, derefs: u32) {
        if (derefs == 0) || (self.unevaluated > 0) {
            return;
        }
        let resolved = self.resolved(payload);
        if crate::sema::traits::copy(self.db, resolved) == Some(false) {
            self.fail(expr, SemaErrorKind::MovePayloadThroughRef);
        }
    }

    /// The `T` of an optional `?T` that `expr` has, reporting anything
    /// else.
    pub(super) fn optional_inner(&mut self, expr: ExprId, ty: TyId) -> Result<TyId, Reported> {
        match self.known_kind(ty) {
            TyKind::Optional(inner) => Ok(inner),
            TyKind::Error(reported) => Err(reported),
            TyKind::Var(_, VarKind::Any) => Err(self.reject(expr, SemaErrorKind::TypeAnnotationsNeeded)),
            _ => {
                let inner = self.fresh();
                let optional = self.intern(TyKind::Optional(inner));
                Err(self.mismatch(self.span(expr), optional, ty))
            }
        }
    }

    /// The position and type of the field `name` of `ty`, which has no
    /// references in front, and whether `ty` is a union. Reports a missing
    /// or private field. The error is the proof that why it has no such
    /// field is reported.
    pub(super) fn field_of(&mut self, expr: ExprId, ty: TyId, name: FieldName) -> Result<(u32, TyId, bool), Reported> {
        let (fields, owner, union) = match self.known_kind(ty) {
            TyKind::Named { def, args } => {
                let (fields, union) = match self.db.adt(def).kind.clone() {
                    AdtKind::Struct(fields) => (fields, false),
                    AdtKind::Union(fields) => (fields, true),
                    AdtKind::Enum { .. } => (Vec::new(), false),
                };
                let subst = Subst::of_params(&self.db.types, def, args);
                let fields: Vec<(Field, TyId)> = fields.iter().map(|&(f, t)| (f, subst.ty(self.db, t))).collect();
                (fields, Some(def), union)
            }
            TyKind::Record { union, fields } => (self.db.types.list(fields).to_vec(), None, union),
            TyKind::Error(reported) => return Err(reported),
            TyKind::Var(_, VarKind::Any) => return Err(self.reject(expr, SemaErrorKind::TypeAnnotationsNeeded)),
            _ => (Vec::new(), None, false),
        };
        let found = fields.iter().position(|(field, _)| match (field, name) {
            (Field::Named(symbol), FieldName::Named(ident)) => *symbol == ident.name,
            (Field::Index(i), FieldName::Index { index, .. }) => *i == index,
            _ => false,
        });
        let Some(index) = found else {
            // A name the parser found missing was already reported. An
            // empty name given to `@field` is reported below.
            if let FieldName::Named(ident) = name
                && self.db.name(ident.name).is_empty()
            {
                let parsed = self.parsed.clone();
                if let Some(reported) = self.db.reported_in(&parsed.diagnostics) {
                    return Err(reported);
                }
            }
            let name = match name {
                FieldName::Named(ident) => self.db.name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            let ty = self.show(ty);
            return Err(self.reject(expr, SemaErrorKind::NoField { name, ty }));
        };
        if let Some(def) = owner
            && !self.field_visible(def, index)
        {
            let name = match name {
                FieldName::Named(ident) => self.db.name(ident.name).to_string(),
                FieldName::Index { index, .. } => index.to_string(),
            };
            let _ = self.reject(expr, SemaErrorKind::Private { name });
        }
        Ok((index as u32, fields[index].1, union))
    }

    /// Whether field `index` of the struct or union `def` is visible here.
    pub(super) fn field_visible(&mut self, def: crate::resolve::DefId, index: usize) -> bool {
        let here = self.db.def(self.owner).module;
        crate::sema::items::field_visible(self.db, def, index, here)
    }

    /// `base[index]`, or behind `&` or `&mut`, `base[range]`: a slice. A
    /// counted range's start is read once, and an inclusive range's end
    /// is one past it.
    fn index(&mut self, expr: ExprId, base: ExprId, index: ExprId) -> TExprId {
        // Read before the base is checked, which may borrow other things.
        let borrowed = self
            .borrowed
            .filter(|(borrowed, _)| *borrowed == expr)
            .map(|(_, mutable)| mutable);
        let mut base_node = self.expr(base, None);
        // A type with no `Index` of its own is indexed through its `Deref`
        // target, as a `List(T)` is through `[T]`, as many times as needed.
        let mut derefs_left = MAX_DEREFS;
        let ast = self.ast();
        let range = match ast.ast[index].kind {
            ExprKind::Range { start, end, is_count, inclusive } => Some((start, end, is_count, inclusive)),
            _ => None,
        };
        let ty = loop {
            let base_ty = self.ty_of(base_node);
            let (ty, derefs) = self.strip_refs(base_ty);
            if let TyKind::Array(..) | TyKind::Slice(_) = self.known_kind(ty) {
                base_node = self.derefs(base_node, derefs);
                break ty;
            }
            // A range of a tuple is a tuple of its elements (spec 9.7.9);
            // one of a tuple whose type depends on generic parameters is
            // checked for each instance.
            if let Some((start, end, is_count, inclusive)) = range {
                if let Some(elems) = self.tuple_elems(ty) {
                    let base_node = self.derefs(base_node, derefs);
                    return self.tuple_slice(expr, base_node, &elems, (start, end), is_count, inclusive);
                }
                if self.inst.is_none()
                    && matches!(
                        self.known_kind(ty),
                        TyKind::Param(_) | TyKind::Assoc { .. } | TyKind::Call { .. }
                    )
                {
                    // Spread, it makes its list one checked for each
                    // instance, which reads no type of it; anywhere else
                    // its type would be needed now.
                    if self.spread_operand != Some(expr) {
                        let what = self.text(expr);
                        return self.fail(expr, SemaErrorKind::TupleSliceGeneric { what });
                    }
                    let void = self.prim(Prim::Void);
                    return self.deferred(expr, void);
                }
            }
            let open = matches!(self.kind(ty), TyKind::Var(..) | TyKind::Error(_));
            if !open
                && (derefs_left > 0)
                && !self.has_index(ty)
                && let Some(target) = self.deref_target(ty, false)
            {
                derefs_left -= 1;
                let place = self.derefs(base_node, derefs);
                base_node = self.deref_place(place, ty, target);
                continue;
            }
            break ty;
        };
        let elem = match self.known_kind(ty) {
            TyKind::Array(elem, _) | TyKind::Slice(elem) => elem,
            TyKind::Error(reported) => {
                self.expr(index, None);
                let span = self.span(expr);
                return self.error_node(span, reported);
            }
            TyKind::Var(_, VarKind::Any) => {
                self.expr(index, None);
                return self.fail(base, SemaErrorKind::TypeAnnotationsNeeded);
            }
            _ => {
                let (_, derefs) = self.strip_refs(self.ty_of(base_node));
                let base_node = self.derefs(base_node, derefs);
                return self.index_trait(expr, base_node, ty, index);
            }
        };
        // Lengths and indices are `int`; a range of them takes a slice.
        let int = self.prim(Prim::I64);
        if let ExprKind::Range { start, end, is_count, inclusive } = ast.ast[index].kind {
            let start = start.map(|start| self.check_expr(start, int));
            let end = end.map(|end| self.check_expr(end, int));
            let Some(mutable) = borrowed else {
                return self.fail(expr, SemaErrorKind::SliceNotBorrowed);
            };
            return self.slice(expr, base_node, elem, (start, end), is_count, inclusive, mutable);
        }
        let index = self.check_expr(index, int);
        let kind = TExprKind::Index { base: base_node, index };
        self.node_at(expr, kind, elem)
    }

    /// `&base[start..end]` or `&mut ...`, a reference to a slice of
    /// `elem`s. `start..+n` ends at `start + n`, reading `start` once, and
    /// an inclusive range one past its end.
    #[allow(clippy::too_many_arguments)]
    fn slice(
        &mut self,
        expr: ExprId,
        base: TExprId,
        elem: TyId,
        (start, end): (Option<TExprId>, Option<TExprId>),
        is_count: bool,
        inclusive: bool,
        mutable: bool,
    ) -> TExprId {
        let int = self.prim(Prim::I64);
        let span = self.span(expr);
        let mut stmts = Vec::new();
        let (start, end) = match (is_count, start, end) {
            (true, Some(start), Some(count)) => {
                let (stmt, local) = self.bind_temp(start);
                stmts.push(stmt);
                let first = self.local_node(local, span);
                let again = self.local_node(local, span);
                let sum = self.int_add(again, count, span);
                (Some(first), Some(sum))
            }
            _ => (start, end),
        };
        // A missing end is never inclusive, since `a..=` does not parse.
        let end = match (inclusive, end) {
            (true, Some(end)) => {
                let one = self.int_node(1, int, span);
                Some(self.int_add(end, one, span))
            }
            (_, end) => end,
        };
        let slice_ty = self.intern(TyKind::Slice(elem));
        let ty = self.intern(TyKind::Ref { mutable, to: slice_ty });
        let slice = self.node(TExprKind::Slice { base, start, end, mutable }, ty, span);
        let node = match stmts.is_empty() {
            true => slice,
            false => self.block_node(&stmts, slice),
        };
        self.sliced = Some(node);
        node
    }

    /// `a + b` on `int`, trapping on overflow.
    pub(super) fn int_add(&mut self, a: TExprId, b: TExprId, span: Span) -> TExprId {
        let int = self.prim(Prim::I64);
        let kind = TExprKind::Binary {
            op: BinOp::Add,
            callee: Callee::Primitive,
            lhs: a,
            rhs: b,
        };
        self.node(kind, int, span)
    }

    fn unwrap(&mut self, expr: ExprId, base: ExprId) -> TExprId {
        let node = self.expr(base, None);
        let base_ty = self.ty_of(node);
        match self.known_kind(base_ty) {
            TyKind::Optional(inner) => self.node_at(expr, TExprKind::Unwrap(node), inner),
            TyKind::Error(reported) => {
                let span = self.span(expr);
                self.error_node(span, reported)
            }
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
            TyKind::Enum { variants, .. } => Some(self.db.types.list(variants).iter().map(|(n, _)| *n).collect()),
            _ => None,
        }
    }
}
