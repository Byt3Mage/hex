use std::ops::{Index, IndexMut};

use crate::syntax::{span::Span, symbol::Symbol};

use super::{
    def::DefId,
    intern::{Idx, define_idx},
    mir::{BinOp, CastKind, ConstVal, Instance, Intrinsic, UnOp},
    ty::{ConstId, Predicate, TyId},
};

define_idx!(ExprId);
define_idx!(StmtId);
define_idx!(PatId);
define_idx!(VarId);

/// Typed, desugared form of one function or comptime body. Only built for
/// bodies that typechecked without errors.
#[derive(Clone, Debug)]
pub struct Body {
    pub owner: DefId,
    /// Parameter variables in declaration order, including `self`.
    pub params: Vec<VarId>,
    pub ret_ty: TyId,
    /// The body's block expression; set once it has been built.
    pub root: Option<ExprId>,
    pub exprs: Vec<Expr>,
    pub stmts: Vec<Stmt>,
    pub pats: Vec<Pat>,
    pub vars: Vec<Var>,
    pub span: Span,
}

macro_rules! thir_arena {
    ($id:ident, $node:ty, $field:ident, $alloc:ident) => {
        impl Index<$id> for Body {
            type Output = $node;

            fn index(&self, id: $id) -> &$node {
                &self.$field[id.index()]
            }
        }

        impl IndexMut<$id> for Body {
            fn index_mut(&mut self, id: $id) -> &mut $node {
                &mut self.$field[id.index()]
            }
        }

        impl Body {
            pub fn $alloc(&mut self, node: $node) -> $id {
                let id = $id::from_usize(self.$field.len());
                self.$field.push(node);
                id
            }
        }
    };
}

thir_arena!(ExprId, Expr, exprs, alloc_expr);
thir_arena!(StmtId, Stmt, stmts, alloc_stmt);
thir_arena!(PatId, Pat, pats, alloc_pat);
thir_arena!(VarId, Var, vars, alloc_var);

impl Body {
    pub fn new(owner: DefId, ret_ty: TyId, span: Span) -> Self {
        Self {
            owner,
            params: Vec::new(),
            ret_ty,
            root: None,
            exprs: Vec::new(),
            stmts: Vec::new(),
            pats: Vec::new(),
            vars: Vec::new(),
            span,
        }
    }

    /// True for expressions that denote a memory location. Lowering evaluates
    /// these as places; everything else produces a value.
    pub fn is_place(&self, expr: ExprId) -> bool {
        matches!(
            self[expr].kind,
            ExprKind::Var(_) | ExprKind::Deref(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
        )
    }
}

/// A local variable introduced by a parameter or pattern binding.
#[derive(Clone, Debug)]
pub struct Var {
    pub name: Symbol,
    pub mutable: bool,
    pub ty: TyId,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: TyId,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UseMode {
    Copy,
    Move,
}

/// Implicit conversions inserted at coercion sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoerceKind {
    /// `*T` to `&mut T` or `&T`, and `&mut T` to `&T`.
    PtrToRef,
    /// `&[T; N]` to `&[T]`, and the `&mut` and owned forms.
    ArrayToSlice,
    /// `T` to `?T`.
    ToOptional,
    /// `never` to any type; the operand diverges.
    NeverToAny,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    /// A function instance. `def` may be a trait method, in which case the
    /// first argument is `Self` and the impl is resolved at instantiation.
    Fn(Instance),
    /// A value of function type.
    Indirect(ExprId),
    Intrinsic(Intrinsic),
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: PatId,
    /// Arms with a guard bind only by copy, so a failing guard leaves the
    /// scrutinee intact.
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    // -- values ----------------------------------------------------------
    /// A literal or comptime-known value. In generic bodies this may be a
    /// `ConstVal::Deferred` const parameter.
    Const(ConstVal),
    /// Evaluated at instantiation; the operand is pure comptime code that
    /// depends on generic parameters and refers to no runtime variables.
    Comptime(ExprId),
    Predicate(Predicate),

    // -- places ----------------------------------------------------------
    Var(VarId),
    /// Through a reference (generation-checked) or owned pointer.
    Deref(ExprId),
    /// Struct field by declaration index.
    Field {
        base: ExprId,
        index: u32,
    },
    /// Bounds-checked array or slice element.
    Index {
        base: ExprId,
        index: ExprId,
    },

    // -- place access ----------------------------------------------------
    /// Reads a place in value position.
    Use {
        place: ExprId,
        mode: UseMode,
    },
    /// `&place` or `&mut place`.
    Ref {
        mutable: bool,
        place: ExprId,
    },
    /// Copies union field `field` of `base` into a `?T`. The payload type must
    /// be `Copy`; move-only payloads are read with `match`.
    UnionRead {
        base: ExprId,
        field: u32,
    },

    // -- operations ------------------------------------------------------
    /// Built-in operation on primitive operands.
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Built-in operation on a primitive operand.
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    /// Short-circuit `and`.
    And {
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Short-circuit `or`.
    Or {
        lhs: ExprId,
        rhs: ExprId,
    },
    /// Explicit `as`.
    Cast {
        kind: CastKind,
        operand: ExprId,
    },
    Coerce {
        kind: CoerceKind,
        operand: ExprId,
    },
    Call {
        callee: Callee,
        args: Vec<ExprId>,
    },

    // -- aggregates ------------------------------------------------------
    /// Named or structural struct; `fields` in declaration order.
    StructLit {
        fields: Vec<ExprId>,
    },
    /// Union value with `field` active.
    UnionLit {
        field: u32,
        value: ExprId,
    },
    Array(Vec<ExprId>),
    ArrayRepeat {
        value: ExprId,
        count: ConstId,
    },
    /// `scrutinee?.…`: null when `scrutinee` is null; otherwise binds the
    /// payload to `payload` and evaluates `body`. With `wrap`, the result is
    /// `body` wrapped in an optional; without, `body` is already optional and
    /// is the result.
    OptionalMap {
        scrutinee: ExprId,
        payload: VarId,
        body: ExprId,
        wrap: bool,
    },

    // -- control flow ----------------------------------------------------
    /// A scope; variables bound in `stmts` are dropped at its end.
    Block {
        stmts: Vec<StmtId>,
        tail: Option<ExprId>,
    },
    If {
        cond: ExprId,
        then: ExprId,
        else_: Option<ExprId>,
    },
    /// `cond` is comptime. Each branch was checked under its own assumption;
    /// instantiation keeps exactly one.
    ComptimeIf {
        cond: ExprId,
        then: ExprId,
        else_: Option<ExprId>,
    },
    /// `scrutinee` is a place expression; arms test it in order.
    Match {
        scrutinee: ExprId,
        arms: Vec<Arm>,
    },
    /// Repeats `body` until a `Break` targets this expression.
    Loop {
        body: ExprId,
    },
    /// `target` is the `Loop` expression being exited.
    Break {
        target: ExprId,
        value: Option<ExprId>,
    },
    Continue {
        target: ExprId,
    },
    Return(Option<ExprId>),
    Assign {
        place: ExprId,
        value: ExprId,
    },
    /// Built-in compound assignment on a primitive place.
    CompoundAssign {
        op: BinOp,
        place: ExprId,
        value: ExprId,
    },
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let { pat: PatId, init: Option<ExprId> },
    Expr(ExprId),
}

// ---------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub ty: TyId,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldPat {
    pub index: u32,
    pub pat: PatId,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Wild,
    /// Binds the matched value by copy or move.
    Binding {
        var: VarId,
        mode: UseMode,
    },
    /// Literals, named constants, and enum variants by discriminant.
    Const(ConstVal),
    Range {
        lo: ConstVal,
        hi: ConstVal,
        inclusive: bool,
    },
    /// Fields not listed match anything.
    Struct {
        fields: Vec<FieldPat>,
    },
    Union {
        field: u32,
        pat: PatId,
    },
    /// Non-null optional whose payload matches `pat`.
    OptionalSome(PatId),
    Or(Vec<PatId>),
    /// Matches through a reference, inserted for match ergonomics.
    Deref(PatId),
}

#[cfg(test)]
mod tests {
    use crate::{sema::ty::TyCtxt, syntax::symbol::Interner};

    use super::*;

    /// Builds `fn f(x: int) -> int { let y = x + 1; y }`.
    fn sample() -> Body {
        let tcx = TyCtxt::new();
        let int = tcx.common.i64;
        let mut interner = Interner::new();
        let mut body = Body::new(DefId::from_usize(0), int, Span::default());

        let x = body.alloc_var(Var {
            name: interner.intern("x"),
            mutable: false,
            ty: int,
            span: Span::default(),
        });
        let y = body.alloc_var(Var {
            name: interner.intern("y"),
            mutable: false,
            ty: int,
            span: Span::default(),
        });
        body.params.push(x);

        let expr = |body: &mut Body, kind| body.alloc_expr(Expr { kind, ty: int, span: Span::default() });
        let x_place = expr(&mut body, ExprKind::Var(x));
        let x_value = expr(&mut body, ExprKind::Use { place: x_place, mode: UseMode::Copy });
        let one = expr(&mut body, ExprKind::Const(ConstVal::Int(1)));
        let sum = expr(&mut body, ExprKind::Binary { op: BinOp::Add, lhs: x_value, rhs: one });
        let y_pat = body.alloc_pat(Pat {
            kind: PatKind::Binding { var: y, mode: UseMode::Copy },
            ty: int,
            span: Span::default(),
        });
        let let_y = body.alloc_stmt(Stmt {
            kind: StmtKind::Let { pat: y_pat, init: Some(sum) },
            span: Span::default(),
        });
        let y_place = expr(&mut body, ExprKind::Var(y));
        let y_value = expr(&mut body, ExprKind::Use { place: y_place, mode: UseMode::Copy });
        let block = expr(&mut body, ExprKind::Block { stmts: vec![let_y], tail: Some(y_value) });
        body.root = Some(block);
        body
    }

    #[test]
    fn places_are_distinguished_from_values() {
        let body = sample();
        let places: Vec<bool> = (0..body.exprs.len())
            .map(|index| body.is_place(ExprId::from_usize(index)))
            .collect();
        assert_eq!(places, vec![true, false, false, false, true, false, false]);
    }

    #[test]
    fn arenas_round_trip() {
        let body = sample();
        let root = body.root.expect("root is set");
        match &body[root].kind {
            ExprKind::Block { stmts, tail: Some(tail) } => {
                assert_eq!(stmts.len(), 1);
                assert!(matches!(body[*tail].kind, ExprKind::Use { .. }));
                match &body[stmts[0]].kind {
                    StmtKind::Let { pat, init: Some(init) } => {
                        assert!(matches!(body[*pat].kind, PatKind::Binding { .. }));
                        assert!(matches!(body[*init].kind, ExprKind::Binary { op: BinOp::Add, .. }));
                    }
                    other => panic!("expected let, got {other:?}"),
                }
            }
            other => panic!("expected block, got {other:?}"),
        }
        assert_eq!(body.params.len(), 1);
        assert_eq!(body.vars.len(), 2);
    }
}
